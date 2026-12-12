import StacKATLean.PushPop.TraceNFA

namespace StacKATLean.PushPop

open TraceGraph

private structure Fragment (α : Type) where
  Q : Type
  finite : Fintype Q
  discrete : DecidableEq Q
  graph : TraceGraph α Q
  entry : Q
  exit : Q

attribute [local instance] Fragment.finite Fragment.discrete

variable {α Q R : Type} [DecidableEq α]

/-- At each vertex, a language containing every possible accepting suffix.
The two conditions let us propagate membership backwards along a path. -/
private structure Consistent (G : TraceGraph α Q) (S : Q → Language α) : Prop where
  silent : ∀ {p q w}, (p, q) ∈ G.epsilon → w ∈ S q → w ∈ S p
  letter : ∀ {p a q w}, (p, a, q) ∈ G.labeled → w ∈ S q → a :: w ∈ S p

omit [DecidableEq α] in
private theorem Consistent.path {G : TraceGraph α Q} {S : Q → Language α}
    (ok : Consistent G S) {p q : Q} {w v : List α} (run : G.Path p w q)
    (last : v ∈ S q) : w ++ v ∈ S p := by
  induction run with
  | nil => exact last
  | silent edge _ ih => exact ok.silent edge (ih last)
  | letter edge _ ih => exact ok.letter edge (ih last)

omit [DecidableEq α] in
private theorem Consistent.mul {G : TraceGraph α Q} {S : Q → Language α}
    (ok : Consistent G S) (L : Language α) : Consistent G (fun q => S q * L) where
  silent edge mem := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp mem
    exact Language.append_mem_mul (ok.silent edge hu) hv
  letter edge mem := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp mem
    exact Language.append_mem_mul (ok.letter edge hu) hv

private def remap [DecidableEq R] (G : TraceGraph α Q) (f : Q → R) : TraceGraph α R where
  epsilon := G.epsilon.image fun e => (f e.1, f e.2)
  labeled := G.labeled.image fun e => (f e.1, e.2.1, f e.2.2)

private def glue [DecidableEq Q] (G H : TraceGraph α Q) (wires : Finset (Q × Q)) :
    TraceGraph α Q := ⟨(G.epsilon ∪ H.epsilon) ∪ wires, G.labeled ∪ H.labeled⟩

private theorem Consistent.remap [DecidableEq R] {G : TraceGraph α Q}
    {S : Q → Language α} {T : R → Language α} {f : Q → R}
    (ok : Consistent G S) (same : ∀ q, T (f q) = S q) : Consistent (remap G f) T where
  silent {x y w} edge mem := by
    obtain ⟨⟨p, q⟩, old, eq⟩ := Finset.mem_image.mp edge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f p, f q) = (x, y) from eq)
    rw [same] at mem ⊢
    exact ok.silent old mem
  letter {x b y w} edge mem := by
    obtain ⟨⟨p, a, q⟩, old, eq⟩ := Finset.mem_image.mp edge
    have ⟨hx, tailEq⟩ := Prod.mk.inj (show (f p, a, f q) = (x, b, y) from eq)
    have ⟨hb, hy⟩ := Prod.mk.inj tailEq
    subst x
    subst b
    subst y
    rw [same] at mem ⊢
    exact ok.letter old mem

private theorem Consistent.glue [DecidableEq Q] {G H : TraceGraph α Q}
    {S : Q → Language α} {wires : Finset (Q × Q)}
    (left : Consistent G S) (right : Consistent H S)
    (wire : ∀ {p q w}, (p,q) ∈ wires → w ∈ S q → w ∈ S p) :
    Consistent (glue G H wires) S where
  silent edge mem := by
    rcases Finset.mem_union.mp edge with old | new
    · exact (Finset.mem_union.mp old).elim (fun h => left.silent h mem) (fun h => right.silent h mem)
    · exact wire new mem
  letter edge mem :=
    (Finset.mem_union.mp edge).elim (fun h => left.letter h mem) (fun h => right.letter h mem)

private theorem leftPath [DecidableEq R] {G : TraceGraph α Q} {H : TraceGraph α R}
    {wires : Finset (R × R)} (f : Q → R) {p q w} (path : G.Path p w q) :
    (glue (remap G f) H wires).Path (f p) w (f q) :=
  path.map f (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))
    (fun h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))

private theorem rightPath [DecidableEq R] {G : TraceGraph α Q} {H : TraceGraph α R}
    {wires : Finset (R × R)} (f : Q → R) {p q w} (path : G.Path p w q) :
    (glue H (remap G f) wires).Path (f p) w (f q) :=
  path.map f (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
    (fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))

private theorem wirePath [DecidableEq Q] {G H : TraceGraph α Q} {wires : Finset (Q × Q)}
    {p q} (edge : (p,q) ∈ wires) : (glue G H wires).Path p [] q :=
  TraceGraph.skip (Finset.mem_union_right _ edge)

private structure Certified (L : Language α) where
  machine : Fragment α
  sound : ∃ S : machine.Q → Language α, Consistent machine.graph S ∧
    S machine.entry = L ∧ [] ∈ S machine.exit
  complete : ∀ w ∈ L, machine.graph.Path machine.entry w machine.exit

private def atomLanguage : Option (Option α) → Language α
  | none => 0
  | some none => 1
  | some (some a) => {[a]}

private def atomGraph : Option (Option α) → TraceGraph α Bool
  | none => ⟨∅, ∅⟩
  | some none => ⟨{(false, true)}, ∅⟩
  | some (some a) => ⟨∅, {(false, a, true)}⟩

private def atom (a : Option (Option α)) : Certified (atomLanguage a) := by
  refine ⟨⟨Bool, inferInstance, inferInstance, atomGraph a, false, true⟩, ?_, ?_⟩
  · let S : Bool → Language α := fun q => if q then 1 else atomLanguage a
    refine ⟨S, ⟨?_, ?_⟩, rfl, Language.nil_mem_one⟩
    · intro p q w edge mem
      cases a with
      | none => exact (Finset.not_mem_empty _ edge).elim
      | some a =>
        cases a with
        | some a => exact (Finset.not_mem_empty _ edge).elim
        | none =>
          change (p,q) ∈ ({(false,true)} : Finset (Bool × Bool)) at edge
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp edge)
          exact mem
    · intro p b q w edge mem
      cases a with
      | none => exact (Finset.not_mem_empty _ edge).elim
      | some a =>
        cases a with
        | none => exact (Finset.not_mem_empty _ edge).elim
        | some a =>
          change (p,b,q) ∈ ({(false,a,true)} : Finset (Bool × α × Bool)) at edge
          obtain ⟨rfl, eq⟩ := Prod.mk.inj (Finset.mem_singleton.mp edge)
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          obtain rfl := Language.mem_one _ |>.mp mem
          rfl
  · intro w mem
    cases a with
    | none => exact (Language.not_mem_zero _ mem).elim
    | some a =>
      cases a with
      | none =>
        obtain rfl := (Language.mem_one _).mp mem
        exact TraceGraph.skip (Finset.mem_singleton_self _)
      | some a =>
        change w = [a] at mem
        subst w
        exact TraceGraph.once (Finset.mem_singleton_self _)

private def sequence {L M : Language α} (l : Certified L) (r : Certified M) :
    Certified (L * M) := by
  let A := l.machine
  let B := r.machine
  let wires : Finset ((A.Q ⊕ B.Q) × (A.Q ⊕ B.Q)) := {(.inl A.exit, .inr B.entry)}
  refine ⟨⟨A.Q ⊕ B.Q, inferInstance, inferInstance,
    glue (remap A.graph Sum.inl) (remap B.graph Sum.inr) wires,
    .inl A.entry, .inr B.exit⟩, ?_, ?_⟩
  · obtain ⟨S, hs, sEntry, sExit⟩ := l.sound
    obtain ⟨T, ht, tEntry, tExit⟩ := r.sound
    let P : A.Q ⊕ B.Q → Language α := Sum.elim (fun q => S q * M) T
    refine ⟨P, (hs.mul M).remap (fun _ => rfl) |>.glue (ht.remap (fun _ => rfl)) ?_, ?_, tExit⟩
    · intro p q w edge mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp edge)
      have hm : w ∈ M := tEntry ▸ mem
      exact Language.mem_mul.mpr ⟨[], sExit, w, hm, rfl⟩
    · change S A.entry * M = L * M
      rw [sEntry]
  · intro w mem
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp mem
    exact (leftPath Sum.inl (l.complete u hu)).append
      ((wirePath (Finset.mem_singleton_self _)).append (rightPath Sum.inr (r.complete v hv)))

private def alternative {L M : Language α} (l : Certified L) (r : Certified M) :
    Certified (L + M) := by
  let A := l.machine
  let B := r.machine
  let left : A.Q → Bool ⊕ (A.Q ⊕ B.Q) := fun q => .inr (.inl q)
  let right : B.Q → Bool ⊕ (A.Q ⊕ B.Q) := fun q => .inr (.inr q)
  let wires : Finset ((Bool ⊕ (A.Q ⊕ B.Q)) × (Bool ⊕ (A.Q ⊕ B.Q))) :=
    {(.inl false, left A.entry), (.inl false, right B.entry),
     (left A.exit, .inl true), (right B.exit, .inl true)}
  refine ⟨⟨_, inferInstance, inferInstance, glue (remap A.graph left) (remap B.graph right) wires,
    .inl false, .inl true⟩, ?_, ?_⟩
  · obtain ⟨S, hs, sEntry, sExit⟩ := l.sound
    obtain ⟨T, ht, tEntry, tExit⟩ := r.sound
    let P : Bool ⊕ (A.Q ⊕ B.Q) → Language α :=
      Sum.elim (fun b => if b then 1 else L + M) (Sum.elim S T)
    refine ⟨P, (hs.remap (T := P) (f := left) (fun _ => rfl)).glue
      (ht.remap (f := right) (fun _ => rfl)) ?_,
      rfl, Language.nil_mem_one⟩
    intro p q w edge mem
    have choices : (p,q) = (.inl false, left A.entry) ∨ (p,q) = (.inl false, right B.entry) ∨
        (p,q) = (left A.exit, .inl true) ∨ (p,q) = (right B.exit, .inl true) := by
      simpa only [wires, Finset.mem_insert, Finset.mem_singleton] using edge
    rcases choices with h | h | h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl (sEntry ▸ mem)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr (tEntry ▸ mem)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain rfl := (Language.mem_one _).mp mem
      exact sExit
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain rfl := (Language.mem_one _).mp mem
      exact tExit
  · intro w mem
    rcases mem with h | h
    · have body := leftPath (H := remap B.graph right) (wires := wires) left (l.complete w h)
      have before := wirePath (G := remap A.graph left) (H := remap B.graph right)
        (show (.inl false, left A.entry) ∈ wires by simp [wires])
      have after := wirePath (G := remap A.graph left) (H := remap B.graph right)
        (show (left A.exit, .inl true) ∈ wires by simp [wires])
      simpa only [List.nil_append, List.append_nil] using before.append (body.append after)
    · have body := rightPath (H := remap A.graph left) (wires := wires) right (r.complete w h)
      have before := wirePath (G := remap A.graph left) (H := remap B.graph right)
        (show (.inl false, right B.entry) ∈ wires by simp [wires])
      have after := wirePath (G := remap A.graph left) (H := remap B.graph right)
        (show (right B.exit, .inl true) ∈ wires by simp [wires])
      simpa only [List.nil_append, List.append_nil] using before.append (body.append after)

private def iteration {L : Language α} (l : Certified L) : Certified (KStar.kstar L) := by
  let A := l.machine
  let root : Unit ⊕ A.Q := .inl ()
  let wires : Finset ((Unit ⊕ A.Q) × (Unit ⊕ A.Q)) :=
    {(root, .inr A.entry), (.inr A.exit, root)}
  let empty : TraceGraph α (Unit ⊕ A.Q) := ⟨∅, ∅⟩
  refine ⟨⟨_, inferInstance, inferInstance, glue (remap A.graph Sum.inr) empty wires,
    root, root⟩, ?_, ?_⟩
  · obtain ⟨S, hs, sEntry, sExit⟩ := l.sound
    let P : Unit ⊕ A.Q → Language α :=
      Sum.elim (fun _ => KStar.kstar L) (fun q => S q * KStar.kstar L)
    refine ⟨P, ((hs.mul _).remap (fun _ => rfl)).glue
      ⟨fun h => (Finset.not_mem_empty _ h).elim, fun h => (Finset.not_mem_empty _ h).elim⟩ ?_,
      rfl, Language.nil_mem_kstar L⟩
    intro p q w edge mem
    have choices : (p,q) = (root, .inr A.entry) ∨ (p,q) = (.inr A.exit, root) := by
      simpa only [wires, Finset.mem_insert, Finset.mem_singleton] using edge
    rcases choices with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change w ∈ S A.entry * KStar.kstar L at mem
      rw [sEntry] at mem
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp mem
      obtain ⟨words, rfl, all⟩ := Language.mem_kstar.mp hv
      exact ⟨u :: words, rfl, List.forall_mem_cons.mpr ⟨hu, all⟩⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Language.mem_mul.mpr ⟨[], sExit, w, mem, rfl⟩
  · intro w mem
    obtain ⟨words, rfl, all⟩ := Language.mem_kstar.mp mem
    clear mem
    induction words with
    | nil => exact .nil _
    | cons w rest ih =>
      have body := leftPath (H := empty) (wires := wires) Sum.inr (l.complete w (all w List.mem_cons_self))
      have loop := (wirePath (by simp [wires]) : (glue _ empty wires).Path root [] (.inr A.entry)).append
        (body.append (wirePath (by simp [wires]) : (glue _ empty wires).Path (.inr A.exit) [] root))
      simpa using loop.append (ih (fun u hu => all u (List.mem_cons_of_mem _ hu)))

private def compileRegex (r : RegularExpression α) : Certified r.matches' :=
  match r with
  | .zero => atom none
  | .epsilon => atom (some none)
  | .char a => atom (some (some a))
  | .plus p q => alternative (compileRegex p) (compileRegex q)
  | .comp p q => sequence (compileRegex p) (compileRegex q)
  | .star p => iteration (compileRegex p)

/-- The finite state type of the Thompson automaton for the program. -/
def NFAState {Symbol : Type} [DecidableEq Symbol] (p : Program Symbol) : Type :=
  (compileRegex (toRegex p)).machine.Q

instance {Symbol : Type} [DecidableEq Symbol] (p : Program Symbol) : Fintype (NFAState p) :=
  (compileRegex (toRegex p)).machine.finite

instance {Symbol : Type} [DecidableEq Symbol] (p : Program Symbol) : DecidableEq (NFAState p) :=
  (compileRegex (toRegex p)).machine.discrete

def compileNFA {Symbol : Type} [DecidableEq Symbol] (p : Program Symbol) :
    TraceNFA (TraceOp Symbol) (NFAState p) :=
  let f := (compileRegex (toRegex p)).machine
  ⟨f.graph, {f.entry}, {f.exit}⟩

theorem compileNFA_correct {Symbol : Type} [DecidableEq Symbol] (p : Program Symbol) :
    (compileNFA p).language = traceLanguage p := by
  let c := compileRegex (toRegex p)
  apply Language.ext
  intro w
  rw [TraceNFA.mem_language]
  change (∃ i ∈ ({c.machine.entry} : Finset c.machine.Q),
    ∃ j ∈ ({c.machine.exit} : Finset c.machine.Q), c.machine.graph.Path i w j) ↔ _
  simp only [Finset.mem_singleton, exists_eq_left]
  constructor
  · intro run
    obtain ⟨S, ok, entry, last⟩ := c.sound
    have mem := ok.path run last
    rwa [List.append_nil, entry] at mem
  · exact c.complete w

theorem compileNFA_accepts_iff {Symbol : Type} [DecidableEq Symbol]
    (p : Program Symbol) (w : Word Symbol) :
    w ∈ (compileNFA p).language ↔ w ∈ traceLanguage p := by
  rw [compileNFA_correct]

end StacKATLean.PushPop
