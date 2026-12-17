import NetKATLean.Full.Trace
import KATLean.Native.DerivativeLabels
import KATLean.Native.Model
import KATLean.Native.Search

namespace DyNetKAT.NetKAT.Full
open KATLean KATLean.Native

variable {schema : PacketSchema}

local instance : DecidableEq schema.Packet := schema.packetEq
local instance : DecidableEq schema.Field := schema.fieldEq
local instance (f : schema.Field) : DecidableEq (schema.Value f) := schema.valueEq f
local instance : Fintype schema.Packet :=
  letI := schema.fieldFinite
  letI := schema.valueFinite
  inferInstanceAs (Fintype ((f : schema.Field) → schema.Value f))

/-- The control automaton consumes instructions. The packet machine hides
tests and writes and exposes only the packet saved by a duplication. -/
inductive Instruction (schema : PacketSchema)
  | test (a : Predicate schema)
  | completeTest (x : schema.Packet)
  | write (fieldValue : Sigma schema.Value)
  | dup

deriving instance DecidableEq for Instruction

abbrev Control (schema : PacketSchema) := Expr Empty (Instruction schema)
abbrev Config (schema : PacketSchema) := Control schema × schema.Packet

def control : Program schema → Control schema
  | .drop => .zero
  | .id => .one
  | .test a => .action (.test a)
  | .completeTest x => .action (.completeTest x)
  | .assign1 f v => .action (.write ⟨f, v⟩)
  | .dup => .action .dup
  | .union p q => .plus (control p) (control q)
  | .seq p q => .seq (control p) (control q)
  | .star p => .star (control p)

def atom : Atom Empty := Empty.elim

private theorem atom_unique (a : Atom Empty) : a = atom := by
  funext x
  exact x.elim

def executeInstruction : Instruction schema → schema.Packet →
    Option (Option schema.Packet × schema.Packet)
  | .test a, x => if a.eval x then some (none, x) else none
  | .completeTest a, x => if x = a then some (none, x) else none
  | .write ⟨f, v⟩, x => some (none, schema.model.update f v x)
  | .dup, x => some (some x, x)

/-- Label-indexed NFA successors, including silent transitions. -/
def edges (state : Config schema) (label : Option schema.Packet) : Finset (Config schema) :=
  ((derivativeLabels state.1).filterMap fun (guard, instruction, residual) =>
    if guard.eval atom then
      match executeInstruction instruction state.2 with
      | some (emitted, next) => if emitted = label then some (residual, next) else none
      | none => none
    else none).toFinset

private theorem mem_edges (state next : Config schema) (label : Option schema.Packet) :
    next ∈ edges state label ↔
      ∃ op, next.1 ∈ derivative state.1 atom op ∧
        executeInstruction op state.2 = some (label, next.2) := by
  rcases state with ⟨e, x⟩
  rcases next with ⟨r, y⟩
  simp only [edges, List.mem_toFinset, List.mem_filterMap, ← derivativeLabels_correct,
    labelTest_eval]
  constructor
  · rintro ⟨⟨g, op, r'⟩, member, step⟩
    split at step
    next yes =>
      split at step
      next k next run =>
        split at step
        next eq =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj step)
          subst k
          exact ⟨op, ⟨g, member, yes⟩, run⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨op, ⟨g, member, yes⟩, run⟩
    exact ⟨(g, op, r), member, by simp [yes, run]⟩

/-- An accepting run in the NFA. Silent steps do not consume snapshots. -/
inductive Recognizes : Config schema → List schema.Packet → schema.Packet → Prop
  | done {e x} : (nullable e).eval atom = true → Recognizes (e, x) [] x
  | silent {c next s y} : next ∈ edges c none → Recognizes next s y → Recognizes c s y
  | emit {c next a s y} : next ∈ edges c (some a) → Recognizes next s y →
      Recognizes c (a :: s) y

private def word (ops : List (Instruction schema)) : Word Empty (Instruction schema) :=
  ops.map fun op => (op, atom)

private inductive Executes : List (Instruction schema) → schema.Packet →
    List schema.Packet → schema.Packet → Prop
  | nil (x) : Executes [] x [] x
  | cons {op ops x mid label s y} :
      executeInstruction op x = some (label, mid) → Executes ops mid s y →
      Executes (op :: ops) x (label.toList ++ s) y

private theorem recognizes_iff_executes (c : Config schema) (y : schema.Packet)
    (s : List schema.Packet) :
    Recognizes c s y ↔ ∃ ops, Accept c.1 atom (word ops) ∧ Executes ops c.2 s y := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨[], (nullable_correct _ _).mp h, .nil _⟩
    | silent h _ ih =>
        obtain ⟨op, step, run⟩ := (mem_edges ..).mp h
        obtain ⟨ops, ok, rest⟩ := ih
        exact ⟨op :: ops, (derivative_correct ..).mpr ⟨_, step, ok⟩, .cons run rest⟩
    | emit h _ ih =>
        obtain ⟨op, step, run⟩ := (mem_edges ..).mp h
        obtain ⟨ops, ok, rest⟩ := ih
        exact ⟨op :: ops, (derivative_correct ..).mpr ⟨_, step, ok⟩, .cons run rest⟩
  · obtain ⟨e,x⟩ := c
    rintro ⟨ops, accepted, run⟩
    dsimp only at accepted run
    induction run generalizing e with
    | nil => exact .done ((nullable_correct _ _).mpr accepted)
    | @cons op ops x mid label s y step _ ih =>
        obtain ⟨r, member, rest⟩ := (derivative_correct e atom op atom (word ops)).mp accepted
        have edge := (mem_edges (e, x) (r, mid) label).mpr ⟨op, member, step⟩
        cases label with
        | none => exact .silent edge (ih r rest)
        | some a => exact .emit edge (ih r rest)

private def instructionRel (op : Instruction schema) : Rel (History schema.Packet) :=
  ⟨fun h k => ∃ label, executeInstruction op h.head = some (label, k.head) ∧
    k.tail = label.toList ++ h.tail⟩

private theorem control_interp (p : Program schema) :
    (control p).interp Rel.tests instructionRel (fun e => e.elim) = denote p := by
  induction p with
  | drop | id => rfl
  | test a =>
      apply Rel.ext_holds
      intro h k
      cases h; cases k
      simp [control, Expr.interp, denote, instructionRel, executeInstruction, Rel.test,
        satHistory_iff_eval, History.mk.injEq]
      aesop (add safe forward Eq.symm)
  | completeTest x =>
      apply Rel.ext_holds
      intro h k
      cases h; cases k
      simp [control, Expr.interp, denote, instructionRel, executeInstruction, Rel.test,
        holdsComplete_iff_eq, History.mk.injEq]
      aesop (add safe forward Eq.symm)
  | assign1 f v =>
      apply Rel.ext_holds
      intro h k
      cases h; cases k
      simp [control, Expr.interp, denote, instructionRel, executeInstruction, Rel.action,
        History.mk.injEq, eq_comm]
  | dup =>
      apply Rel.ext_holds
      intro h k
      cases h; cases k
      simp [control, Expr.interp, denote, instructionRel, executeInstruction, Rel.action,
        History.prepend, History.toList, History.mk.injEq, eq_comm]
  | union p q hp hq => simp [control, Expr.interp, denote, hp, hq]
  | seq p q hp hq => simp [control, Expr.interp, denote, hp, hq]
  | star p hp => simp [control, Expr.interp, denote, hp]

private theorem realizes_iff (ops : List (Instruction schema)) (h k : History schema.Packet) :
    Realizes instructionRel (fun e : Empty => e.elim) atom (word ops) h k ↔
      ∃ s, Executes ops h.head s k.head ∧ k = traceOutput h.tail s k.head := by
  induction ops generalizing h k with
  | nil =>
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨[], .nil _, by cases h; rfl⟩
    · rintro ⟨s, run, eq⟩
      cases h
      cases k
      cases run
      exact ⟨(atom_unique _).symm, by simpa [traceOutput] using eq.symm⟩
  | cons op ops ih =>
    change (_ ∧ ∃ mid, (instructionRel op).holds h mid ∧
      Realizes instructionRel _ atom (word ops) mid k) ↔ _
    constructor
    · rintro ⟨_, mid, ⟨label, step, tail⟩, rest⟩
      obtain ⟨s, run, eq⟩ := (ih mid k).mp rest
      refine ⟨label.toList ++ s, .cons step run, ?_⟩
      rw [eq]
      cases label <;> simp [traceOutput, tail, List.reverse_append, List.append_assoc]
    · rintro ⟨_, run, eq⟩
      cases run with
      | @cons _ _ _ mid label s _ step rest =>
        let middle : History schema.Packet := ⟨mid, label.toList ++ h.tail⟩
        refine ⟨(atom_unique _).symm, middle, ⟨label, step, rfl⟩, (ih middle k).mpr ⟨s, rest, ?_⟩⟩
        rw [eq]
        cases label <;> simp [middle, traceOutput, List.reverse_append, List.append_assoc]

private theorem any_word (w : Word Empty (Instruction schema)) :
    ∃ ops, w = word ops := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
    obtain ⟨ops, rfl⟩ := ih
    exact ⟨head.1 :: ops, by cases head; simp [word, atom_unique]⟩

/-- NFA acceptance observes exactly the snapshots and final packet of a
full NetKAT execution. -/
theorem recognizes_control (p : Program schema) (x y : schema.Packet) (s : List schema.Packet) :
    Recognizes (control p, x) s y ↔ Emits p x s y := by
  rw [← denote_singleton_iff_emits, ← control_interp,
    interp_iff_accept, recognizes_iff_executes]
  constructor
  · rintro ⟨ops, ok, run⟩
    exact ⟨atom, word ops, ok, (realizes_iff ..).mpr ⟨s, run, rfl⟩⟩
  · rintro ⟨a, w, ok, run⟩
    rw [atom_unique a] at ok run
    obtain ⟨ops, rfl⟩ := any_word w
    obtain ⟨t, executed, eq⟩ := (realizes_iff ..).mp run
    have tails := congrArg History.tail eq
    have same : s = t := by simpa [traceOutput] using congrArg List.reverse tails
    exact ⟨ops, ok, same.symm ▸ executed⟩

abbrev States (schema : PacketSchema) := Finset (Config schema)

def carrier (e : Control schema) : States schema :=
  support e ×ˢ Finset.univ

theorem mem_carrier (e c : Control schema) (x : schema.Packet) :
    (c,x) ∈ carrier e ↔ c ∈ support e := by
  simp [carrier]

theorem start_supported (e : Control schema) (x : schema.Packet) :
    (e,x) ∈ carrier e := by simp [carrier, support]

private theorem edges_supported {e : Control schema} {c : Config schema}
    (hc : c ∈ carrier e) (l : Option schema.Packet) : edges c l ⊆ carrier e := by
  intro t ht
  obtain ⟨op, h, _⟩ := (mem_edges c t l).mp ht
  exact Finset.mem_product.mpr
    ⟨support_closed e (Finset.mem_product.mp hc).1 atom op h, Finset.mem_univ _⟩

def move (S : States schema) (label : Option schema.Packet) : States schema :=
  S.biUnion (edges · label)

theorem move_supported {e : Control schema} {S : States schema}
    (h : S ⊆ carrier e) (l : Option schema.Packet) : move S l ⊆ carrier e := by
  intro t ht
  obtain ⟨c, hc, edge⟩ := Finset.mem_biUnion.mp ht
  exact edges_supported (h hc) _ edge

private def expandSilent (S : States schema) : States schema := S ∪ move S none

def silentFuel (e : Control schema) : Nat := (carrier e).card + 1

def closeSilent (e : Control schema) (S : States schema) : States schema :=
  saturate expandSilent (silentFuel e) S

theorem closeSilent_supported {e : Control schema} {S : States schema}
    (h : S ⊆ carrier e) : closeSilent e S ⊆ carrier e :=
  saturate_invariant expandSilent (· ⊆ carrier e)
    (fun _ hs => Finset.union_subset hs (move_supported hs none)) _ _ h

private def Silent (c t : Config schema) : Prop := t ∈ edges c none

private theorem mem_closeSilent {e : Control schema} {S : States schema}
    (h : S ⊆ carrier e) (t : Config schema) :
    t ∈ closeSilent e S ↔ ∃ c ∈ S, Relation.ReflTransGen Silent c t := by
  constructor
  · apply saturate_invariant expandSilent
      (fun R => ∀ t ∈ R, ∃ c ∈ S, Relation.ReflTransGen Silent c t) ?_ _ _
      (fun t ht => ⟨t, ht, .refl⟩) t
    intro R inv target ht
    rcases Finset.mem_union.mp ht with old | new
    · exact inv target old
    · obtain ⟨mid, hm, edge⟩ := Finset.mem_biUnion.mp new
      obtain ⟨c, hc, path⟩ := inv mid hm
      exact ⟨c, hc, path.tail edge⟩
  · rintro ⟨c, hc, path⟩
    have closed : expandSilent (closeSilent e S) = closeSilent e S :=
      saturate_closed expandSilent (carrier e) (fun _ => Finset.subset_union_left)
        (fun _ hs => Finset.union_subset hs (move_supported hs none)) _ _ h (by unfold silentFuel; omega)
    induction path with
    | refl => exact subset_saturate expandSilent (fun _ => Finset.subset_union_left) _ _ hc
    | tail _ step ih =>
        rw [← closed]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, ih, step⟩)

private def AfterSilent (c : Config schema) (s : List schema.Packet) (y : schema.Packet) : Prop :=
  match s with
  | [] => (nullable c.1).eval atom = true ∧ c.2 = y
  | a :: rest => ∃ t ∈ edges c (some a), Recognizes t rest y

private theorem recognizes_silent (c : Config schema) (s : List schema.Packet)
    (y : schema.Packet) :
    Recognizes c s y ↔ ∃ t, Relation.ReflTransGen Silent c t ∧ AfterSilent t s y := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨_, .refl, h, rfl⟩
    | silent edge _ ih =>
        obtain ⟨t, path, rest⟩ := ih
        exact ⟨t, path.head edge, rest⟩
    | emit edge rest _ => exact ⟨_, .refl, _, edge, rest⟩
  · rintro ⟨t, path, last⟩
    have accepted : Recognizes t s y := by
      rcases t with ⟨e,x⟩
      cases s with
      | nil =>
          obtain ⟨ok, rfl⟩ := last
          exact .done ok
      | cons a rest =>
          obtain ⟨u, edge, seen⟩ := last
          exact .emit edge seen
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact accepted
    | head edge _ ih => exact .silent edge ih

def StateLanguage (S : States schema) (s : List schema.Packet) (y : schema.Packet) : Prop :=
  ∃ c ∈ S, Recognizes c s y

def outputs (e : Control schema) (S : States schema)
    (close : Control schema → States schema → States schema := closeSilent) : Finset schema.Packet :=
  ((close e S).filter fun c => (nullable c.1).eval atom = true).image Prod.snd

def advance (e : Control schema) (S : States schema) (a : schema.Packet)
    (close : Control schema → States schema → States schema := closeSilent) : States schema :=
  move (close e S) (some a)

theorem mem_outputs {e : Control schema} {S : States schema}
    (h : S ⊆ carrier e) (y : schema.Packet) :
    y ∈ outputs e S ↔ StateLanguage S [] y := by
  simp only [outputs, Finset.mem_image, Finset.mem_filter, mem_closeSilent h,
    StateLanguage, recognizes_silent, AfterSilent]
  aesop

theorem advance_language {e : Control schema} {S : States schema}
    (h : S ⊆ carrier e) (a : schema.Packet) (s : List schema.Packet) (y : schema.Packet) :
    StateLanguage (advance e S a) s y ↔ StateLanguage S (a :: s) y := by
  simp only [StateLanguage, advance, move, Finset.mem_biUnion, mem_closeSilent h]
  constructor
  · rintro ⟨target, ⟨mid, ⟨start, hs, path⟩, step⟩, accepted⟩
    exact ⟨start, hs, (recognizes_silent ..).mpr ⟨mid, path, target, step, accepted⟩⟩
  · rintro ⟨start, hs, accepted⟩
    obtain ⟨mid, path, target, step, rest⟩ := (recognizes_silent ..).mp accepted
    exact ⟨target, ⟨mid, ⟨start, hs, path⟩, step⟩, rest⟩

/-- Active instruction labels leaving a control state. -/
def controlEdges (e : Control schema) : List (Instruction schema × Control schema) :=
  ((derivativeLabels e).filter fun edge => edge.1.eval atom).map Prod.snd

theorem mem_edges_control (c t : Config schema) (label : Option schema.Packet) :
    t ∈ edges c label ↔
      ∃ op, (op, t.1) ∈ controlEdges c.1 ∧
        executeInstruction op c.2 = some (label, t.2) := by
  rw [mem_edges]
  have labels (op : Instruction schema) :
      (op, t.1) ∈ controlEdges c.1 ↔ t.1 ∈ derivative c.1 atom op := by
    rw [← derivativeLabels_correct, labelTest_eval]
    simp [controlEdges, List.mem_map, List.mem_filter, and_comm]
  simp only [labels]


-- Dup emits the packet it leaves on the residual configuration.
def dupSuccessors (S : States schema) : States schema :=
  S.biUnion fun (c, x) =>
    ((controlEdges c).filterMap fun (op, next) =>
      match op with
      | .dup => some (next, x)
      | _ => none).toFinset

theorem move_eq_dupFilter (S : States schema) (a : schema.Packet) :
    move S (some a) = (dupSuccessors S).filter (fun c => c.2 = a) := by
  ext ⟨r,y⟩
  simp only [move, Finset.mem_biUnion, mem_edges_control, dupSuccessors, Finset.mem_filter,
    List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨c,x⟩, hs, op, ho, he⟩
    have hd : op = .dup ∧ x = a ∧ x = y := by
      cases op with
      | test p => cases h : p.eval x <;> simp_all [executeInstruction]
      | completeTest p => by_cases h : x = p <;> simp_all [executeInstruction]
      | write v => simp [executeInstruction] at he
      | dup => simpa [executeInstruction] using he
    rcases hd with ⟨rfl,rfl,rfl⟩
    exact ⟨⟨(c,x),hs,(.dup,r),ho,rfl⟩,rfl⟩
  · rintro ⟨⟨⟨c,x⟩,hs,⟨op,next⟩,ho,he⟩,hy⟩
    cases op <;> simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨(c,x),hs,.dup,ho,by simp [executeInstruction,hy]⟩

private abbrev Pair (schema : PacketSchema) := States schema × States schema

private def initial (p q : Control schema) (x : schema.Packet) : Pair schema :=
  ({(p,x)}, {(q,x)})

private def pairCarrier (p q : Control schema) : Finset (Pair schema) :=
  (carrier p).powerset ×ˢ (carrier q).powerset

private def pairNext (p q : Control schema) (pair : Pair schema) (a : schema.Packet)
    (close : Control schema → States schema → States schema := closeSilent) : Pair schema :=
  (advance p pair.1 a close, advance q pair.2 a close)

private def allSnapshots (left right : States schema) : Finset (Pair schema) :=
  Finset.univ.image fun a => (move left (some a), move right (some a))

private def snapshotPairs (packetCount : Nat) (left right : States schema) : Finset (Pair schema) :=
  let l := dupSuccessors left
  let r := dupSuccessors right
  let labels := (l ∪ r).image Prod.snd
  let next := labels.image fun a => (l.filter (·.2 = a), r.filter (·.2 = a))
  if labels.card < packetCount then insert (∅,∅) next else next

private theorem snapshotPairs_eq (left right : States schema) :
    snapshotPairs (Fintype.card schema.Packet) left right = allSnapshots left right := by
  let l := dupSuccessors left
  let r := dupSuccessors right
  let labels := (l ∪ r).image Prod.snd
  let next := fun a => (l.filter (·.2 = a), r.filter (·.2 = a))
  have missing (a : schema.Packet) (ha : a ∉ labels) : next a = (∅,∅) := by
    apply Prod.ext <;> apply Finset.eq_empty_iff_forall_not_mem.mpr <;> intro x hx
    · obtain ⟨h,eq⟩ := Finset.mem_filter.mp hx
      exact ha (Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ h,eq⟩)
    · obtain ⟨h,eq⟩ := Finset.mem_filter.mp hx
      exact ha (Finset.mem_image.mpr ⟨x,Finset.mem_union_right _ h,eq⟩)
  unfold snapshotPairs allSnapshots
  simp only [move_eq_dupFilter]
  change (if labels.card < Fintype.card schema.Packet then insert (∅,∅) (labels.image next)
    else labels.image next) = Finset.univ.image next
  split
  · rename_i small
    ext pair
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨a,_,rfl⟩)
      · have h : ∃ a, a ∉ labels := by
          apply Classical.byContradiction
          intro h
          have all (a : schema.Packet) : a ∈ labels :=
            Classical.byContradiction fun ha => h ⟨a,ha⟩
          have eq : labels = Finset.univ := Finset.eq_univ_iff_forall.mpr all
          rw [eq] at small
          exact (Nat.lt_irrefl _) small
        obtain ⟨a,ha⟩ := h
        exact ⟨a, missing a ha⟩
      · exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      by_cases h : a ∈ labels
      · exact .inr ⟨a,h,rfl⟩
      · exact .inl (missing a h)
  · rename_i full
    have eq : labels = Finset.univ :=
      labels.eq_univ_of_card (Nat.le_antisymm (Finset.card_le_univ _) (Nat.le_of_not_gt full))
    rw [eq]

private def pairExpand (p q : Control schema) (seen : Finset (Pair schema))
    (close : Control schema → States schema → States schema := closeSilent)
    (snapshots : States schema → States schema → Finset (Pair schema) := allSnapshots) : Finset (Pair schema) :=
  seen ∪ seen.biUnion fun pair =>
    let left := close p pair.1
    let right := close q pair.2
    snapshots left right

private def pairStarts (p q : Control schema) : Finset (Pair schema) :=
  Finset.univ.image (initial p q)

private theorem starts_supported (p q : Control schema) :
    pairStarts p q ⊆ pairCarrier p q := by
  intro pair h
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (start_supported p x)),
     Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (start_supported q x))⟩

private theorem expand_supported {p q : Control schema} {seen : Finset (Pair schema)}
    (h : seen ⊆ pairCarrier p q) : pairExpand p q seen ⊆ pairCarrier p q := by
  intro pair hp
  rcases Finset.mem_union.mp hp with old | new
  · exact h old
  · obtain ⟨parent, member, step⟩ := Finset.mem_biUnion.mp new
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp step
    obtain ⟨left, right⟩ := Finset.mem_product.mp (h member)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (move_supported (closeSilent_supported (Finset.mem_powerset.mp left)) _),
       Finset.mem_powerset.mpr (move_supported (closeSilent_supported (Finset.mem_powerset.mp right)) _)⟩

-- The frontier contains only pairs whose successors have yet to be added.
def frontierSaturate {α : Type} [DecidableEq α] (step : α → Finset α) :
    Nat → Finset α → Finset α → Finset α
  | 0, seen, _ => seen
  | fuel+1, seen, frontier =>
      let fresh := frontier.biUnion step \ seen
      if fresh = ∅ then seen
      else frontierSaturate step fuel (seen ∪ fresh) fresh

theorem frontierSaturate_eq {α : Type} [DecidableEq α] (step : α → Finset α)
    (fuel : Nat) (seen frontier : Finset α) (sub : frontier ⊆ seen)
    (done : ∀ a ∈ seen, a ∉ frontier → step a ⊆ seen) :
    frontierSaturate step fuel seen frontier =
      saturate (fun S => S ∪ S.biUnion step) fuel seen := by
  induction fuel generalizing seen frontier with
  | zero => rfl
  | succ fuel ih =>
    let fresh := frontier.biUnion step \ seen
    let next := seen ∪ fresh
    have expand : seen ∪ seen.biUnion step = next := by
      ext x
      simp only [next, fresh, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro (hx | ⟨a,ha,hx⟩)
        · exact .inl hx
        · by_cases hf : a ∈ frontier
          · by_cases hs : x ∈ seen
            · exact .inl hs
            · exact .inr ⟨⟨a,hf,hx⟩,hs⟩
          · exact .inl (done a ha hf hx)
      · rintro (hx | ⟨⟨a,ha,hx⟩,_⟩)
        · exact .inl hx
        · exact .inr ⟨a,sub ha,hx⟩
    have same : fresh = ∅ ↔ next = seen := by
      constructor
      · intro h; simp [next,h]
      · intro h
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro a ha
        exact (Finset.mem_sdiff.mp ha).2 (h ▸ Finset.mem_union_right seen ha)
    change (if fresh = ∅ then seen else frontierSaturate step fuel next fresh) =
      (if seen ∪ seen.biUnion step = seen then seen else
        saturate (fun S => S ∪ S.biUnion step) fuel (seen ∪ seen.biUnion step))
    rw [expand]
    by_cases hFresh : fresh = ∅
    · rw [if_pos hFresh, if_pos (same.mp hFresh)]
    · rw [if_neg hFresh, if_neg (fun e => hFresh (same.mpr e))]
      apply ih _ _ Finset.subset_union_right
      intro a ha h
      have old : a ∈ seen := (Finset.mem_union.mp ha).resolve_right h
      intro x hx
      by_cases hf : a ∈ frontier
      · by_cases hs : x ∈ seen
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨
            Finset.mem_biUnion.mpr ⟨a,hf,hx⟩, hs⟩)
      · exact Finset.mem_union_left _ (done a old hf hx)

private def pairStep (p q : Control schema) (pair : Pair schema)
    (close : Control schema → States schema → States schema)
    (snapshots : States schema → States schema → Finset (Pair schema)) : Finset (Pair schema) :=
  snapshots (close p pair.1) (close q pair.2)

private def explored (p q : Control schema)
    (close : Control schema → States schema → States schema := closeSilent)
    (snapshots : States schema → States schema → Finset (Pair schema) := allSnapshots)
    (frontier : Bool := false) : Finset (Pair schema) :=
  let starts := pairStarts p q
  let fuel := 2 ^ ((carrier p).card + (carrier q).card) + 1
  if frontier then frontierSaturate (fun pair => pairStep p q pair close snapshots) fuel starts starts
  else saturate (fun seen => pairExpand p q seen close snapshots) fuel starts

private theorem explored_frontier (p q : Control schema)
    (close : Control schema → States schema → States schema)
    (snapshots : States schema → States schema → Finset (Pair schema)) :
    explored p q close snapshots true = explored p q close snapshots false := by
  unfold explored
  simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false]
  exact frontierSaturate_eq _ _ _ _ Finset.Subset.rfl (by intro a ha hn; exact (hn ha).elim)

private theorem explored_supported (p q : Control schema) : explored p q ⊆ pairCarrier p q :=
  saturate_invariant (pairExpand p q) (· ⊆ pairCarrier p q)
    (fun _ => expand_supported) _ _ (starts_supported p q)

private theorem explored_closed (p q : Control schema) :
    pairExpand p q (explored p q) = explored p q := by
  apply saturate_closed _ (pairCarrier p q) (fun _ => Finset.subset_union_left)
    (fun _ => expand_supported) _ _ (starts_supported p q)
  simp only [pairCarrier, Finset.card_product, Finset.card_powerset, pow_add]
  omega

private theorem initial_explored (p q : Control schema) (x : schema.Packet) :
    initial p q x ∈ explored p q :=
  subset_saturate (pairExpand p q) (fun _ => Finset.subset_union_left) _ _
    (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)

private theorem next_explored {p q : Control schema} {pair : Pair schema}
    (h : pair ∈ explored p q) (a : schema.Packet) : pairNext p q pair a ∈ explored p q := by
  rw [← explored_closed p q]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨pair, h, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)

private def controlCheck (p q : Control schema)
    (close : Control schema → States schema → States schema := closeSilent)
    (snapshots : States schema → States schema → Finset (Pair schema) := allSnapshots)
    (frontier : Bool := false) : Bool :=
  decide (∀ pair ∈ explored p q close snapshots frontier, outputs p pair.1 close = outputs q pair.2 close)

private theorem controlCheck_correct (p q : Control schema) :
    controlCheck p q = true ↔ ∀ x s y, Recognizes (p,x) s y ↔ Recognizes (q,x) s y := by
  rw [controlCheck, decide_eq_true_eq]
  constructor
  · intro agrees x s y
    have run (s : List schema.Packet) (pair : Pair schema) (member : pair ∈ explored p q) :
        StateLanguage pair.1 s y ↔ StateLanguage pair.2 s y := by
      induction s generalizing pair with
      | nil =>
          obtain ⟨left,right⟩ := Finset.mem_product.mp (explored_supported p q member)
          rw [← mem_outputs (Finset.mem_powerset.mp left),
            ← mem_outputs (Finset.mem_powerset.mp right), agrees pair member]
      | cons a s ih =>
          obtain ⟨left,right⟩ := Finset.mem_product.mp (explored_supported p q member)
          rw [← advance_language (Finset.mem_powerset.mp left),
            ← advance_language (Finset.mem_powerset.mp right)]
          exact ih _ (next_explored member a)
    simpa [StateLanguage, initial] using run s _ (initial_explored p q x)
  · intro agrees pair member
    have invariant : ∀ seenPair ∈ explored p q,
        ∀ s y, StateLanguage seenPair.1 s y ↔ StateLanguage seenPair.2 s y := by
      apply saturate_invariant (pairExpand p q)
        (fun seen => seen ⊆ pairCarrier p q ∧
          ∀ pair ∈ seen, ∀ s y, StateLanguage pair.1 s y ↔ StateLanguage pair.2 s y)
        ?_ _ _ ?_ |>.2
      · intro seen ⟨supported, inv⟩
        refine ⟨expand_supported supported, ?_⟩
        intro pair h s y
        rcases Finset.mem_union.mp h with old | new
        · exact inv _ old s y
        · obtain ⟨parent, hp, step⟩ := Finset.mem_biUnion.mp new
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp step
          obtain ⟨left,right⟩ := Finset.mem_product.mp (supported hp)
          exact (advance_language (Finset.mem_powerset.mp left) a s y).trans
            ((inv parent hp (a :: s) y).trans
              (advance_language (Finset.mem_powerset.mp right) a s y).symm)
      · refine ⟨starts_supported p q, ?_⟩
        intro pair h s y
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
        simpa [StateLanguage, initial] using agrees x s y
    obtain ⟨left,right⟩ := Finset.mem_product.mp (explored_supported p q member)
    ext y
    rw [mem_outputs (Finset.mem_powerset.mp left), mem_outputs (Finset.mem_powerset.mp right)]
    exact invariant pair member [] y

/-- Reference equivalence checker. Saturation bounds count automaton states
and sets of states. They do not bound packet-history length. -/
def check (p q : Program schema) : Bool :=
  controlCheck (control p) (control q)

theorem check_correct (p q : Program schema) : check p q = true ↔ denote p = denote q := by
  rw [check, controlCheck_correct, denote_eq_iff_emits]
  simp only [recognizes_control]

/-- Run the finite equivalence search with a supplied silent closure. -/
def checkUsingClosure (close : Control schema → States schema → States schema)
    (p q : Program schema) : Bool :=
  controlCheck (control p) (control q) close (snapshotPairs (Fintype.card schema.Packet)) true

theorem checkUsingClosure_eq (close : Control schema → States schema → States schema)
    (h : ∀ e S, close e S =
      saturate (fun T => T ∪ T.biUnion (edges · none)) (silentFuel e) S)
    (p q : Program schema) : checkUsingClosure close p q = check p q := by
  have eq : close = closeSilent := funext fun e => funext (h e)
  subst close
  have eq : snapshotPairs (Fintype.card schema.Packet) = allSnapshots :=
    funext fun l => funext (snapshotPairs_eq l)
  simp only [checkUsingClosure, check, eq, controlCheck, explored_frontier]


end DyNetKAT.NetKAT.Full
