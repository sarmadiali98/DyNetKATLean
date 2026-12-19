import NetKATLean.Full.Automaton
import NetKATLean.Full.SilentSquare
import NetKATLean.Full.Embedding
import NetKATLean.Core.SPP

namespace DyNetKAT.NetKAT.Full

open KATLean KATLean.Native

variable {d n : Nat}
local instance {schema : PacketSchema} : DecidableEq schema.Packet := schema.packetEq
abbrev SPPProgram (d n : Nat) := Program (FieldDD.schema d n)

private def packets (n : Nat) : (d : Nat) → List (FieldDD.Pkt d n)
  | 0 => [Fin.elim0]
  | d+1 => (List.finRange n).flatMap fun i =>
      (packets n d).map (Fin.cons i)

private theorem mem_packets (x : FieldDD.Pkt d n) : x ∈ packets n d := by
  induction d with
  | zero =>
    have eq : x = Fin.elim0 := funext fun i => i.elim0
    simp [packets, eq]
  | succ d ih =>
    exact List.mem_flatMap.mpr ⟨x 0, List.mem_finRange _,
      List.mem_map.mpr ⟨Fin.tail x, ih _, Fin.cons_self_tail x⟩⟩

-- Build a packet-set diagram directly from its members, sharing a single
-- default input row. Each continuation contains the tails for one output key.
private def packetSet : (d : Nat) → (xs : List (FieldDD.Pkt d n)) →
    SPP.M n (SPP.SetCert (· ∈ xs))
  | 0, xs => pure ⟨.leaf (!xs.isEmpty), by
      funext x y
      apply propext
      change (!xs.isEmpty) = true ↔ y ∈ xs
      cases xs with
      | nil => simp
      | cons a rest =>
          have eq : y = a := funext fun i => i.elim0
          simp [eq]⟩
  | d+1, xs => do
      let tails := fun j => (xs.filter fun x => x 0 == j).map Fin.tail
      let row ← SPP.sparse (fun j _ y => y ∈ tails j)
        (fun j => packetSet d (tails j)) (SPP.outputSupport (xs.map (· 0)))
      let node ← SPP.buildSparse (fun _ j _ y => j ∈ xs.map (· 0) ∧ y ∈ tails j)
        row.val false (SPP.zero d) []
        (by intro i hi j x y; simp [row.property])
        (fun _ => pure ⟨row.val, by intro j x y; simpa using row.property j x y⟩)
      return ⟨node.val, by
        funext x y
        apply propext
        rw [SPP.eval, node.property]
        simp only [tails, List.mem_map, List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨_, z, ⟨hz, head⟩, tail⟩
          have eq : z = y := by
            rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail y, head, tail]
          simpa [eq] using hz
        · intro hy
          exact ⟨⟨y, hy, rfl⟩, y, ⟨hy, rfl⟩, rfl⟩⟩

-- Read only stored output keys at one input. Packet-set diagrams have
-- input-independent semantics, so a single input suffices to decode them.
private def readOutputs : (d : Nat) → SPP.D n d → FieldDD.Pkt d n →
    Finset (FieldDD.Pkt d n)
  | 0, .leaf b, _ => if b then {Fin.elim0} else ∅
  | d+1, t, input =>
      let row := SPP.view t (input 0)
      (SPP.keys row).toFinset.biUnion fun j =>
        (readOutputs d (SPP.get j row) (Fin.tail input)).image (Fin.cons j)

private theorem mem_readOutputs (t : SPP.D n d) (input y : FieldDD.Pkt d n) :
    y ∈ readOutputs d t input ↔ SPP.eval d t input y := by
  induction d with
  | zero =>
      cases t with
      | leaf b =>
          have eq : y = Fin.elim0 := funext fun i => i.elim0
          cases b <;> simp [readOutputs, SPP.eval, eq]
  | succ d ih =>
      simp only [readOutputs, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image,
        ih, SPP.eval]
      constructor
      · rintro ⟨j, _, z, hz, rfl⟩
        simpa using hz
      · intro h
        exact ⟨y 0, SPP.present h, Fin.tail y, h, Fin.cons_self_tail y⟩

private def silentPolicy : Instruction (FieldDD.schema d n) → SPP.Policy d n
  | .test a => .test a
  | .completeTest x => .completeTest x
  | .write ⟨f, v⟩ => .assign1 f v
  | .dup => .drop

private theorem silentPolicy_correct (op : Instruction (FieldDD.schema d n))
    (x y : FieldDD.Pkt d n) :
    Semantics (silentPolicy op) x y ↔ executeInstruction op x = some (none, y) := by
  cases op with
  | test a =>
      change a.eval x = true ∧ x = y ↔ _
      cases h : a.eval x <;> simp [executeInstruction, h]
  | completeTest a =>
      simp only [silentPolicy, Semantics, holdsComplete_iff_eq, executeInstruction]
      by_cases h : x = a <;> simp [h]
  | write a =>
      obtain ⟨f,v⟩ := a
      simp [silentPolicy, Semantics, executeInstruction, eq_comm]
  | dup => simp [silentPolicy, Semantics, executeInstruction]

private abbrev Store (d n : Nat) :=
  List (Control (FieldDD.schema d n) × SPP.D n d)

private def decode (anchor : FieldDD.Pkt d n) (xs : Store d n) :
    States (FieldDD.schema d n) :=
  xs.toFinset.biUnion fun (c,t) => (readOutputs d t anchor).image (c, ·)

private theorem mem_decode (anchor : FieldDD.Pkt d n) (xs : Store d n)
    (c : Control (FieldDD.schema d n)) (y : FieldDD.Pkt d n) :
    (c,y) ∈ decode anchor xs ↔ ∃ t, (c,t) ∈ xs ∧ SPP.eval d t anchor y := by
  simp [decode, Finset.mem_biUnion, Finset.mem_image, Prod.exists, and_left_comm, and_assoc]
  exact exists_congr fun t => and_congr Iff.rfl (mem_readOutputs ..)

private def continuationsList : Control (FieldDD.schema d n) → List (Control (FieldDD.schema d n))
  | .zero | .one | .test _ => []
  | .action _ => [.one]
  | .plus p q => continuationsList p ++ continuationsList q
  | .seq p q => (continuationsList p).map (fun r => .seq r q) ++ continuationsList q
  | .star p => (continuationsList p).map (fun r => .seq r (.star p))

private theorem mem_continuationsList (e c : Control (FieldDD.schema d n)) :
    c ∈ continuationsList e ↔ c ∈ continuations e := by
  induction e generalizing c <;> simp [continuationsList, continuations, *, Finset.mem_image]

private def encode (e : Control (FieldDD.schema d n)) (S : States (FieldDD.schema d n)) :
    Store d n :=
  (e :: continuationsList e).dedup.map fun c =>
    (c, (packetSet d ((packets n d).filter fun x => decide ((c,x) ∈ S)) {}).1.val)

private theorem decode_encode (anchor : FieldDD.Pkt d n) (e : Control (FieldDD.schema d n))
    (S : States (FieldDD.schema d n)) (hS : S ⊆ carrier e) :
    decode anchor (encode e S) = S := by
  ext ⟨c,y⟩
  rw [mem_decode]
  simp only [encode, List.mem_map, List.mem_dedup, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨_, _, rfl, rfl⟩, h⟩
    simpa [((packetSet d _) {}).1.property, mem_packets] using h
  · intro h
    have hc := (Finset.mem_product.mp (hS h)).1
    exact ⟨_, ⟨c, by simpa [mem_continuationsList, support] using hc, rfl, rfl⟩,
      by simpa [((packetSet d _) {}).1.property, mem_packets] using h⟩

private abbrev Compiler (d n : Nat) :=
  (op : Instruction (FieldDD.schema d n)) → SPP.Cert (Semantics (silentPolicy op))

private def compileInstruction : Compiler d n :=
  fun op => (SPP.compile (silentPolicy op) {}).1

private def instructionTable (p q : Control (FieldDD.schema d n)) :
    List ((op : Instruction (FieldDD.schema d n)) × SPP.Cert (Semantics (silentPolicy op))) :=
  let controls := p :: q :: (continuationsList p ++ continuationsList q)
  let ops := (controls.flatMap fun c => (controlEdges c).map Prod.fst).dedup
  ops.filterMap fun op =>
    match op with
    | .dup => none
    | op => some ⟨op, compileInstruction op⟩

private def lookupInstruction :
    List ((op : Instruction (FieldDD.schema d n)) × SPP.Cert (Semantics (silentPolicy op))) →
    Compiler d n
  | [], op => compileInstruction op
  | ⟨key, value⟩ :: rest, op =>
      if h : key = op then h ▸ value else lookupInstruction rest op

private def image (compile : Compiler d n) (t : SPP.D n d)
    (op : Instruction (FieldDD.schema d n)) :
    SPP.M n (SPP.Cert (SPP.op true (SPP.eval d t) (Semantics (silentPolicy op)))) := do
  let relation := compile op
  let result ← SPP.times d t relation.val
  return ⟨result.val, by rw [result.property, relation.property]⟩

private def unionDiagram (a b : SPP.D n d) : SPP.D n d :=
  if a = b then a else if b = SPP.zero d then a else
  if a = SPP.zero d then b else (SPP.plus d a b {}).1.val

private theorem eval_unionDiagram (a b : SPP.D n d) (x y : FieldDD.Pkt d n) :
    SPP.eval d (unionDiagram a b) x y ↔ SPP.eval d a x y ∨ SPP.eval d b x y := by
  unfold unionDiagram
  split
  · rename_i h; rw [h]; simp
  split
  · rename_i h; simp [h]
  split
  · rename_i h; simp [h]
  · rw [(SPP.plus d a b {}).1.property]; rfl

private def insertDiagram (c : Control (FieldDD.schema d n)) (t : SPP.D n d) :
    Store d n → Store d n
  | [] => [(c,t)]
  | (key, old) :: rest =>
      if key = c then (key, unionDiagram old t) :: rest
      else (key, old) :: insertDiagram c t rest

private theorem mem_decode_cons (anchor y : FieldDD.Pkt d n)
    (c k : Control (FieldDD.schema d n)) (t : SPP.D n d) (xs : Store d n) :
    (c,y) ∈ decode anchor ((k,t) :: xs) ↔
      (c = k ∧ SPP.eval d t anchor y) ∨ (c,y) ∈ decode anchor xs := by
  rw [mem_decode, mem_decode]
  constructor
  · rintro ⟨v,h,hv⟩
    rcases List.mem_cons.mp h with eq | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .inl ⟨rfl,hv⟩
    · exact .inr ⟨v,h,hv⟩
  · rintro (⟨rfl,ht⟩ | ⟨v,h,hv⟩)
    · exact ⟨t,List.mem_cons_self,ht⟩
    · exact ⟨v,List.mem_cons_of_mem _ h,hv⟩

private theorem eval_insertDiagram (anchor y : FieldDD.Pkt d n) (c key : Control (FieldDD.schema d n))
    (t : SPP.D n d) (xs : Store d n) :
    (key,y) ∈ decode anchor (insertDiagram c t xs) ↔
      (key,y) ∈ decode anchor xs ∨ (key = c ∧ SPP.eval d t anchor y) := by
  induction xs with
  | nil => simp [insertDiagram, mem_decode]
  | cons entry rest ih =>
    obtain ⟨k, old⟩ := entry
    by_cases h : k = c
    · subst k
      rw [insertDiagram, if_pos (show c = c from rfl), mem_decode_cons, mem_decode_cons,
        eval_unionDiagram]
      tauto
    · rw [insertDiagram, if_neg h, mem_decode_cons, mem_decode_cons, ih]
      tauto

private def mergeSuccessors (xs next : Store d n) : Store d n :=
  next.foldl (fun acc (c,t) => insertDiagram c t acc) xs

private theorem eval_mergeSuccessors (anchor y : FieldDD.Pkt d n) (xs next : Store d n)
    (c : Control (FieldDD.schema d n)) :
    (c,y) ∈ decode anchor (mergeSuccessors xs next) ↔
      (c,y) ∈ decode anchor xs ∨ (c,y) ∈ decode anchor next := by
  induction next generalizing xs with
  | nil => simp [mergeSuccessors, mem_decode]
  | cons entry rest ih =>
    obtain ⟨k, t⟩ := entry
    change (c,y) ∈ decode anchor (mergeSuccessors (insertDiagram k t xs) rest) ↔ _
    rw [ih, eval_insertDiagram]
    rw [mem_decode_cons, or_assoc]

private def successors (compile : Compiler d n) (xs : Store d n) : Store d n :=
  xs.flatMap fun (c,t) =>
    if t = SPP.zero d then [] else
      (controlEdges c).filterMap fun (op,next) =>
        match op with
        | .dup => none
        | _ => some (next, (image compile t op {}).1.val)

private theorem eval_image (compile : Compiler d n) (anchor : FieldDD.Pkt d n) (t : SPP.D n d)
    (op : Instruction (FieldDD.schema d n)) (y : FieldDD.Pkt d n) :
    SPP.eval d (image compile t op {}).1.val anchor y ↔
      ∃ x, SPP.eval d t anchor x ∧ executeInstruction op x = some (none,y) := by
  rw [(image compile t op {}).1.property]
  exact exists_congr fun x => and_congr Iff.rfl (silentPolicy_correct op x y)

private theorem decode_step (compile : Compiler d n) (anchor : FieldDD.Pkt d n) (xs : Store d n) :
    decode anchor (mergeSuccessors xs (successors compile xs)) =
      decode anchor xs ∪ (decode anchor xs).biUnion (edges · none) := by
  ext ⟨c,y⟩
  rw [eval_mergeSuccessors, Finset.mem_union, mem_decode (xs := successors compile xs)]
  apply or_congr_right
  constructor
  · rintro ⟨t, h, ht⟩
    obtain ⟨⟨src,diagram⟩, hs, h⟩ := List.mem_flatMap.mp h
    by_cases hzero : diagram = SPP.zero d
    · simp [hzero] at h
    simp only [hzero, ↓reduceIte] at h
    obtain ⟨⟨op,next⟩, ho, h⟩ := List.mem_filterMap.mp h
    have eq : (next, (image compile diagram op {}).1.val) = (c,t) := by
      cases op <;> simp_all
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨x,hx,step⟩ := (eval_image compile ..).mp ht
    exact Finset.mem_biUnion.mpr ⟨(src,x), (mem_decode ..).mpr ⟨diagram,hs,hx⟩,
      (mem_edges_control ..).mpr ⟨op,ho,step⟩⟩
  · intro h
    obtain ⟨⟨src,x⟩, hs, he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨op,ho,step⟩ := (mem_edges_control ..).mp he
    obtain ⟨diagram,hd,hx⟩ := (mem_decode ..).mp hs
    have nonzero : diagram ≠ SPP.zero d := fun eq => SPP.eval_zero anchor x (eq ▸ hx)
    refine ⟨_, List.mem_flatMap.mpr ⟨(src,diagram),hd,?_⟩, (eval_image compile ..).mpr ⟨x,hx,step⟩⟩
    simp only [nonzero, ↓reduceIte]
    apply List.mem_filterMap.mpr
    refine ⟨(op,c),ho,?_⟩
    cases op <;> simp_all [executeInstruction]

private def runClosure (compile : Compiler d n) : Nat → Store d n → Store d n
  | 0, xs => xs
  | fuel+1, xs =>
    let next := mergeSuccessors xs (successors compile xs)
    if next == xs then xs else runClosure compile fuel next

private theorem decode_runClosure (compile : Compiler d n) (anchor : FieldDD.Pkt d n) (fuel : Nat) (xs : Store d n) :
    decode anchor (runClosure compile fuel xs) =
      saturate (fun S => S ∪ S.biUnion (edges · none)) fuel (decode anchor xs) := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [runClosure, saturate]
    generalize hn : mergeSuccessors xs (successors compile xs) = next
    have step := decode_step compile anchor xs
    rw [hn] at step
    rw [← step]
    split
    · rename_i h
      rw [beq_iff_eq] at h
      simp [h]
    · rw [ih]
      split
      · rename_i eq
        rw [eq]
        induction fuel with
        | zero => rfl
        | succ fuel _ => simp [saturate, ← step, eq]
      · rfl

/-- Keep each control state's packet set in an SPP throughout silent closure.
Decode only when returning the closed frontier to the observable search. -/
def symbolicCheck (p q : SPPProgram d n) : Bool :=
  if h : 0 < n then
    let anchor : FieldDD.Pkt d n := fun _ => ⟨0,h⟩
    let compile := lookupInstruction (instructionTable (control p) (control q))
    checkUsingClosure (fun e S =>
      if S ⊆ carrier e then decode anchor (runClosure compile (silentFuel e) (encode e S))
      else closeSilent e S) p q
  else check p q

theorem symbolicCheck_eq_check (p q : SPPProgram d n) : symbolicCheck p q = check p q := by
  unfold symbolicCheck
  split
  · apply checkUsingClosure_eq
    intro e S
    split
    · rw [decode_runClosure, decode_encode _ _ _ (by assumption)]
    · rfl
  · rfl

theorem symbolicCheck_correct (p q : SPPProgram d n) :
    symbolicCheck p q = true ↔ denote p = denote q := by
  rw [symbolicCheck_eq_check, check_correct]

/-- Comparing embedded dup-free policies has the same verdict as the SPP
checker on packet relations. -/
theorem symbolicCheck_embed (p q : SPP.Policy d n) :
    symbolicCheck (embed p) (embed q) = SPP.check p q := by
  apply Bool.eq_iff_iff.mpr
  rw [symbolicCheck_correct, SPP.check_correct]
  constructor
  · intro equal x y
    have point := Iff.of_eq (congrArg (fun r : KATLean.Rel _ => r.holds ⟨x,[]⟩ ⟨y,[]⟩) equal)
    simpa only [denote_embed_iff, historySemantics_iff_packetSemantics, true_and] using point
  · intro same
    apply KATLean.Rel.ext_holds
    rintro ⟨x,tail⟩ ⟨y,out⟩
    simp only [denote_embed_iff, historySemantics_iff_packetSemantics]
    exact and_congr_right' (same x y)

private def compileSilentRow (compile : Compiler d n)
    (edges : List (Instruction (FieldDD.schema d n) × Control (FieldDD.schema d n))) :
    Store d n :=
  edges.filterMap fun (op,next) =>
    match op with
    | .dup => none
    | _ => some (next, (compile op).val)

private def silentGraph (compile : Compiler d n) (c : Control (FieldDD.schema d n)) : Store d n :=
  compileSilentRow compile (controlEdges c)

private theorem silentGraph_correct (compile : Compiler d n) (c : Control (FieldDD.schema d n))
    (x : FieldDD.Pkt d n) :
    RegionSearch.decode x (silentGraph compile c) = edges (c,x) none := by
  ext ⟨next,y⟩
  rw [RegionSearch.mem_decode, mem_edges_control]
  constructor
  · rintro ⟨t,hm,ev⟩
    obtain ⟨⟨op,r⟩,hr,he⟩ := List.mem_filterMap.mp hm
    have eq : (r,(compile op).val) = (next,t) := by cases op <;> simp at he ⊢ <;> exact he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [(compile op).property] at ev
    exact ⟨op,hr,(silentPolicy_correct op x y).mp ev⟩
  · rintro ⟨op,hr,he⟩
    refine ⟨(compile op).val, List.mem_filterMap.mpr ⟨(op,next),hr,?_⟩,?_⟩
    · cases op <;> simp_all [executeInstruction]
    · rw [(compile op).property]
      exact (silentPolicy_correct op x y).mpr he

def groupRelations (xs : Store d n) : Store d n := mergeSuccessors [] xs

theorem decode_groupRelations (anchor : FieldDD.Pkt d n) (xs : Store d n) :
    RegionSearch.decode anchor (groupRelations xs) = RegionSearch.decode anchor xs := by
  ext ⟨c,y⟩
  have h (ts : Store d n) :
      (c,y) ∈ RegionSearch.decode anchor ts ↔ (c,y) ∈ decode anchor ts :=
    (RegionSearch.mem_decode anchor ts c y).trans (mem_decode anchor ts c y).symm
  rw [h, h, groupRelations, eval_mergeSuccessors]
  simp [mem_decode]

private def silentControls (e : Control (FieldDD.schema d n)) := (e :: continuationsList e).dedup

private theorem mem_silentControls (e c : Control (FieldDD.schema d n)) :
    c ∈ silentControls e ↔ c ∈ support e := by
  simp [silentControls, support, mem_continuationsList]

private def baseMatrix (controls : List (Control (FieldDD.schema d n)))
    (graph : Control (FieldDD.schema d n) → Store d n) : SilentSquare.Matrix (Control (FieldDD.schema d n)) d n :=
  controls.map fun c => (c, groupRelations ((c, SPP.unitD d) :: graph c))

private theorem base_row (controls : List (Control (FieldDD.schema d n)))
    (graph : Control (FieldDD.schema d n) → Store d n) (c : Control (FieldDD.schema d n))
    (h : c ∈ controls) :
    SilentSquare.row (baseMatrix controls graph) c =
      groupRelations ((c, SPP.unitD d) :: graph c) := by
  induction controls with
  | nil => simp at h
  | cons head rest ih =>
    by_cases he : head = c
    · subst head; simp [SilentSquare.row, baseMatrix]
    · have hr : c ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      simpa [SilentSquare.row, baseMatrix, List.find?_cons, he] using ih hr

private def squaringRounds (e : Control (FieldDD.schema d n)) :=
  ((support e).card * n ^ d + 1).log2 + 1

private def applyClosed (controls : List (Control (FieldDD.schema d n)))
    (closure : SilentSquare.Matrix (Control (FieldDD.schema d n)) d n)
    (cs : Finset (Control (FieldDD.schema d n))) : Store d n :=
  let seeds := (controls.filter fun c => decide (c ∈ cs)).map (·, SPP.unitD (n := n) d)
  groupRelations (RegionSearch.step (SilentSquare.row closure) seeds)

private def collectControlEdges (controls : List (Control (FieldDD.schema d n))) :
    RegionSearch.Cache (controlEdges (schema := FieldDD.schema d n)) :=
  controls.map fun c => ⟨c, ⟨controlEdges c, rfl⟩⟩

private def prefersSquaringFrom
    (rows : RegionSearch.Cache (controlEdges (schema := FieldDD.schema d n))) : Bool :=
  let adjacency := rows.map fun ⟨c, row⟩ =>
    (c, row.val.filterMap fun (op, next) =>
      match op with
      | .dup => none
      | _ => some next)
  let outgoing := fun c => ((adjacency.find? fun row => decide (row.1 = c)).map Prod.snd).getD []
  if adjacency.any (fun (c, next) => decide (c ∈ next)) then
    adjacency.all fun (c, next) =>
      next.all fun mid => (outgoing mid).all fun target => decide (target = c ∨ target ∈ next)
  else false

/-- Prefer squaring when the silent graph has an explicit self-loop and Boolean squaring
introduces no new control pairs. The identity edges are implicit in this
test. Packet predicates can remove edges, so the test uses a conservative
structural support. -/
def prefersSilentSquaring (e : Control (FieldDD.schema d n)) : Bool :=
  prefersSquaringFrom (collectControlEdges (silentControls e))

private def squareRelationsUsing (e : Control (FieldDD.schema d n))
    (graph : Control (FieldDD.schema d n) → Store d n)
    (cs : Finset (Control (FieldDD.schema d n))) : Store d n :=
  applyClosed (silentControls e)
    (SilentSquare.power groupRelations (squaringRounds e) (baseMatrix (silentControls e) graph)) cs

private def lookupVisited (xs : Store d n) (key : Control (FieldDD.schema d n)) : SPP.D n d :=
  ((xs.find? fun entry => decide (entry.1 = key)).map Prod.snd).getD (SPP.zero d)

private theorem eval_lookupVisited (anchor : FieldDD.Pkt d n) (xs : Store d n)
    (unique : (xs.map Prod.fst).Nodup) (key : Control (FieldDD.schema d n)) (y : FieldDD.Pkt d n) :
    SPP.eval d (lookupVisited xs key) anchor y ↔ (key,y) ∈ RegionSearch.decode anchor xs := by
  rw [RegionSearch.mem_decode]
  induction xs with
  | nil => simp [lookupVisited, SPP.eval_zero]
  | cons entry rest ih =>
    obtain ⟨c,t⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at unique
    by_cases eq : c = key
    · subst c
      simp only [lookupVisited, List.find?_cons, decide_true, if_true, Option.map_some, Option.getD_some]
      constructor
      · intro ht
        exact ⟨t,List.mem_cons_self,ht⟩
      · rintro ⟨u,hu,ev⟩
        rcases List.mem_cons.mp hu with same | other
        · exact (Prod.mk.inj same).2 ▸ ev
        · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,other,rfl⟩))
    · simpa [lookupVisited, List.find?_cons, eq, Ne.symm eq] using ih unique.2

private theorem insertDiagram_keys (c : Control (FieldDD.schema d n)) (t : SPP.D n d)
    (xs : Store d n) :
    (insertDiagram c t xs).map Prod.fst =
      if c ∈ xs.map Prod.fst then xs.map Prod.fst else xs.map Prod.fst ++ [c] := by
  induction xs with
  | nil => simp [insertDiagram]
  | cons entry rest ih =>
    obtain ⟨k,u⟩ := entry
    by_cases eq : k = c
    · simp [insertDiagram, eq]
    · by_cases h : c ∈ rest.map Prod.fst <;>
        simp [insertDiagram, eq, Ne.symm eq, ih, h]

private theorem mergeSuccessors_unique (xs ys : Store d n) (h : (xs.map Prod.fst).Nodup) :
    ((mergeSuccessors xs ys).map Prod.fst).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons entry rest ih =>
    apply ih
    rw [insertDiagram_keys]
    split
    · exact h
    · rename_i absent
      simp [List.nodup_append, h, absent]

private theorem decode_mergeSuccessors (anchor : FieldDD.Pkt d n) (xs ys : Store d n) :
    RegionSearch.decode anchor (mergeSuccessors xs ys) =
      RegionSearch.decode anchor xs ∪ RegionSearch.decode anchor ys := by
  ext ⟨c,y⟩
  simp only [RegionSearch.mem_decode, Finset.mem_union]
  rw [← mem_decode, ← mem_decode, ← mem_decode, eval_mergeSuccessors]

private def applyFrontier (controls : List (Control (FieldDD.schema d n))) (fuel : Nat)
    (graph : Control (FieldDD.schema d n) → Store d n)
    (cs : Finset (Control (FieldDD.schema d n))) : Store d n :=
  let seeds := (controls.filter fun c => decide (c ∈ cs)).map (·, SPP.unitD (n := n) d)
  RegionSearch.exploreGroupedWith graph groupRelations lookupVisited mergeSuccessors fuel
    (groupRelations seeds) seeds

private def frontierRelationsUsing (e : Control (FieldDD.schema d n))
    (graph : Control (FieldDD.schema d n) → Store d n)
    (cs : Finset (Control (FieldDD.schema d n))) : Store d n :=
  applyFrontier (silentControls e) ((support e).card * n ^ d + 1) graph cs

/-- Packet relation from each ingress to each residual's silent outputs. -/
def silentRelations (e : Control (FieldDD.schema d n))
    (cs : Finset (Control (FieldDD.schema d n))) : Store d n :=
  if prefersSilentSquaring e then squareRelationsUsing e (silentGraph compileInstruction) cs
  else frontierRelationsUsing e (silentGraph compileInstruction) cs

/-- Share control edges across instruction collection, row compilation, and
closure selection. Share the compiled graph across initial control sets. -/
def prepareSilentRelations (e : Control (FieldDD.schema d n)) :
    {f : Finset (Control (FieldDD.schema d n)) → Store d n // f = silentRelations e} :=
  let controls := silentControls e
  let edges := collectControlEdges controls
  let ops := (edges.flatMap fun entry => entry.2.val.map Prod.fst).dedup
  let base := fun (op : Instruction (FieldDD.schema d n)) => (compileInstruction op).val
  let compiled : RegionSearch.Cache base :=
    ops.filterMap fun op => match op with
      | .dup => none
      | op => some ⟨op,⟨base op,rfl⟩⟩
  let compile : Compiler d n := fun op =>
    let hit := (RegionSearch.fetch base op compiled).1
    ⟨hit.val,by rw [hit.property]; exact (compileInstruction op).property⟩
  have compile_eq : compile = compileInstruction :=
    funext fun op => Subtype.ext (RegionSearch.fetch base op compiled).1.property
  let graph := silentGraph (compileInstruction (d := d) (n := n))
  let table : RegionSearch.Cache graph :=
    edges.map fun ⟨c, precomputed⟩ =>
      ⟨c, ⟨compileSilentRow compile precomputed.val, by
        rw [compile_eq, precomputed.property]
        rfl⟩⟩
  let row := fun c => (RegionSearch.fetch graph c table).1.val
  have row_eq : row = graph := funext fun c => (RegionSearch.fetch graph c table).1.property
  if h : prefersSquaringFrom edges then
    let closure := SilentSquare.power groupRelations (squaringRounds e)
      (baseMatrix controls row)
    ⟨applyClosed controls closure, by
      change prefersSilentSquaring e = true at h
      unfold closure
      rw [row_eq]
      funext cs
      simp only [silentRelations, h, if_true]
      rfl⟩
  else
    let fuel := (support e).card * n ^ d + 1
    ⟨applyFrontier controls fuel row, by
      change ¬ prefersSilentSquaring e = true at h
      rw [row_eq]
      funext cs
      unfold silentRelations
      rw [if_neg h]
      rfl⟩

private theorem apply_base (e : Control (FieldDD.schema d n))
    (s : States (FieldDD.schema d n)) (hs : s ⊆ carrier e) :
    SilentSquare.applyMatrix (baseMatrix (silentControls e) (silentGraph compileInstruction)) s =
      s ∪ move s none := by
  ext ⟨c,y⟩
  unfold SilentSquare.applyMatrix
  rw [Finset.mem_biUnion, Finset.mem_union]
  have edge (r : Control (FieldDD.schema d n)) (x : FieldDD.Pkt d n) (h : (r,x) ∈ s) :
      (c,y) ∈ RegionSearch.decode x (SilentSquare.row
        (baseMatrix (silentControls e) (silentGraph compileInstruction)) r) ↔
        (c,y) = (r,x) ∨ (c,y) ∈ edges (r,x) none := by
    have hc := (mem_silentControls e r).mpr ((mem_carrier e r x).mp (hs h))
    rw [base_row _ _ _ hc, decode_groupRelations]
    have split := RegionSearch.decode_append x [(r,SPP.unitD d)] (silentGraph compileInstruction r)
    rw [show RegionSearch.decode x ((r,SPP.unitD d) :: silentGraph compileInstruction r) =
      RegionSearch.decode x [(r,SPP.unitD d)] ∪
        RegionSearch.decode x (silentGraph compileInstruction r) from split,
      Finset.mem_union, silentGraph_correct, RegionSearch.mem_decode]
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨t,⟨hr,rfl⟩,ev⟩ | ev)
      · exact .inl ⟨hr,((SPP.unit_correct x y).mp ev).symm⟩
      · exact .inr ev
    · rintro (eq | ev)
      · obtain ⟨hr,hy⟩ := eq
        exact .inl ⟨SPP.unitD d,⟨hr,rfl⟩,(SPP.unit_correct x y).mpr hy.symm⟩
      · exact .inr ev
  constructor
  · rintro ⟨⟨r,x⟩,hr,ht⟩
    rcases (edge r x hr).mp ht with eq | ht
    · exact .inl (by rw [eq]; exact hr)
    · exact .inr (Finset.mem_biUnion.mpr ⟨(r,x),hr,ht⟩)
  · rintro (h | h)
    · exact ⟨(c,y),h,(edge c y h).mpr (.inl rfl)⟩
    · obtain ⟨⟨r,x⟩,hr,ht⟩ := Finset.mem_biUnion.mp h
      exact ⟨(r,x),hr,(edge r x hr).mpr (.inr ht)⟩

private theorem saturate_iterate {α : Type} [DecidableEq α]
    (f : Finset α → Finset α) (k : Nat) (s : Finset α) :
    saturate f k s = f^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [saturate, Function.iterate_succ_apply]
    split
    · rename_i fixed
      rw [fixed, Function.iterate_fixed fixed]
    · exact ih _

private theorem square_closure (e : Control (FieldDD.schema d n))
    (s : States (FieldDD.schema d n)) (hs : s ⊆ carrier e) :
    SilentSquare.applyMatrix
      (SilentSquare.power groupRelations (squaringRounds e)
        (baseMatrix (silentControls e) (silentGraph compileInstruction))) s =
      closeSilent e s := by
  let f : States (FieldDD.schema d n) → States (FieldDD.schema d n) := fun S => S ∪ move S none
  let a := SilentSquare.applyMatrix (baseMatrix (silentControls e) (silentGraph compileInstruction))
  have preserve (S : States (FieldDD.schema d n)) (h : S ⊆ carrier e) : f S ⊆ carrier e :=
    Finset.union_subset h (move_supported h none)
  have iterate (k : Nat) (S : States (FieldDD.schema d n)) (h : S ⊆ carrier e) :
      a^[k] S = f^[k] S := by
    induction k generalizing S with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show a S = f S from apply_base e S h]
      exact ih _ (preserve S h)
  rw [SilentSquare.apply_power groupRelations rfl decode_groupRelations]
  change a^[2 ^ squaringRounds e] s = _
  rw [iterate _ _ hs]
  have fixed : f (closeSilent e s) = closeSilent e s := by
    apply saturate_closed f (carrier e) (fun _ => Finset.subset_union_left) preserve _ _ hs
    unfold silentFuel
    omega
  have size : (support e).card * n ^ d + 1 = silentFuel e := by
    unfold silentFuel carrier
    rw [Finset.card_product]
    congr 2
    change n ^ d = Fintype.card (Fin d → Fin n)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have bound : silentFuel e ≤ 2 ^ squaringRounds e := by
    unfold squaringRounds
    rw [size]
    exact Nat.le_of_lt ((Nat.log2_lt (by simp [silentFuel])).mp (Nat.lt_succ_self _))
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le bound
  rw [eq, Nat.add_comm, Function.iterate_add_apply, ← saturate_iterate f (silentFuel e) s]
  change f^[extra] (closeSilent e s) = closeSilent e s
  exact Function.iterate_fixed fixed extra

private theorem decode_silentSeeds (e : Control (FieldDD.schema d n))
    (cs : Finset (Control (FieldDD.schema d n))) (hcs : cs ⊆ support e) (x : FieldDD.Pkt d n) : RegionSearch.decode x
      (((silentControls e).filter fun c => decide (c ∈ cs)).map (·, SPP.unitD d)) =
      cs.image (·, x) := by
  ext ⟨r,z⟩
  rw [RegionSearch.mem_decode, Finset.mem_image]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, mem_silentControls]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, hs⟩, rfl, rfl⟩, eq⟩
    exact ⟨_,hs,rfl,(SPP.unit_correct x z).mp eq⟩
  · rintro ⟨_, hs, rfl, eq⟩
    exact ⟨_, ⟨_, ⟨hcs hs,hs⟩,rfl,rfl⟩,(SPP.unit_correct x z).mpr eq⟩

theorem silentRelations_correct (e : Control (FieldDD.schema d n))
    (cs : Finset (Control (FieldDD.schema d n))) (hcs : cs ⊆ support e)
    (x y : FieldDD.Pkt d n) (c : Control (FieldDD.schema d n)) :
    (∃ t, (c,t) ∈ silentRelations e cs ∧ SPP.eval d t x y) ↔
      (c,y) ∈ closeSilent e (cs.image (·, x)) := by
  rw [← RegionSearch.mem_decode]
  unfold silentRelations
  split
  · unfold squareRelationsUsing applyClosed
    rw [decode_groupRelations, SilentSquare.decode_apply, decode_silentSeeds e cs hcs,
      square_closure]
    intro config member
    obtain ⟨k,h,rfl⟩ := Finset.mem_image.mp member
    exact (mem_carrier e k x).mpr (hcs h)
  · simp only [frontierRelationsUsing, applyFrontier]
    have uniqueSeeds (seeds : Store d n) : ((groupRelations seeds).map Prod.fst).Nodup :=
      mergeSuccessors_unique [] seeds (by simp)
    rw [RegionSearch.decode_exploreGroupedWith _ x _ (decode_groupRelations x)
      _ _ (fun xs => (xs.map Prod.fst).Nodup) (eval_lookupVisited x)
      mergeSuccessors_unique (decode_mergeSuccessors x) _ _ _
      (uniqueSeeds _)]
    rw [decode_groupRelations]
    rw [frontierSaturate_eq _ _ _ _ Finset.Subset.rfl (fun _ hm hn => (hn hm).elim)]
    simp only [silentGraph_correct, decode_silentSeeds e cs hcs]
    have size : (support e).card * n ^ d + 1 = silentFuel e := by
      unfold silentFuel carrier
      rw [Finset.card_product]
      congr 2
      change n ^ d = Fintype.card (Fin d → Fin n)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [size]
    rfl

end DyNetKAT.NetKAT.Full
