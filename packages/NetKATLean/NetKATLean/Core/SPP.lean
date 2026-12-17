import NetKATLean.Core.FieldDD
import NetKATLean.Core.Decision

namespace DyNetKAT.NetKAT.SPP
open FieldDD (Pkt schema)
variable {n k d : Nat}

-- A single traversal avoids rebuilding the bounded universal quantifier
-- at every cache comparison on a large field.
local instance (priority := high) fastAll (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∀ i, P i) :=
  decidable_of_iff ((List.finRange n).all (fun i => decide (P i)) = true) (by simp)

mutual
inductive D (n : Nat) : Nat → Type
  | leaf (b : Bool) : D n 0
  -- A pass represents an entire unchanged suffix. Skip preserves one
  -- field without storing or enumerating a table of identity branches.
  | pass {k} : D n (k+1)
  | skip {k} (fingerprint : UInt64) (target : Fin (k+1)) (next : D n target.val) : D n (k+1)
  | node {k} (fingerprint : UInt64) (child : Fin n → Row n k) : D n (k+1)
  | sparseNode {k} (fingerprint : UInt64) (fallback : Row n k)
      (diagonal : Bool) (tail : D n k) (exceptions : List (Fin n))
      (find : ∀ i, Decidable (i ∈ exceptions))
      (child : (i : Fin n) → i ∈ exceptions → Row n k) : D n (k+1)

inductive Row (n : Nat) : Nat → Type
  | nil {k} : Row n k
  | cons {k} (j : Fin n) (t : D n k) (l : Row n k) : Row n k
end

def req (e : DecidableEq (D n k)) : DecidableEq (Row n k)
  | .nil,.nil => isTrue rfl
  | .nil,.cons .. => isFalse (by simp)
  | .cons ..,.nil => isFalse (by simp)
  | .cons i a l,.cons j b r =>
    letI := e
    if h : i = j ∧ a = b then
      letI : Decidable (l = r) := withPtrEqDecEq l r fun _ => req e l r
      decidable_of_iff (l = r) (by simp [h.1,h.2])
    else isFalse (by intro eq; cases eq; exact h ⟨rfl,rfl⟩)

def fingerprint : D n k → UInt64
  | .leaf b => hash b
  | .node h _ => h
  | .sparseNode h .. => h
  | .skip h _ _ => h
  | .pass => 1
instance : Hashable (D n k) := ⟨fingerprint⟩

def deq : (k : Nat) → DecidableEq (D n k)
  | 0, .leaf a, .leaf b => decidable_of_iff (a = b) (by simp)
  | _+1, .pass, .pass => isTrue rfl
  | k+1, .skip h i t, .skip l j u =>
    if e : i = j then
      match j,e,u with
      | _,rfl,u =>
        letI : DecidableEq (D n i.val) := fun x y => withPtrEqDecEq x y fun _ => deq i.val x y
        decidable_of_iff (h = l ∧ t = u) (by simp)
    else isFalse (by intro h; cases h; exact e rfl)
  | _+1, .pass, .skip .. | _+1, .pass, .node ..
  | _+1, .node .., .pass | _+1, .node .., .skip ..
  | _+1, .skip .., .pass | _+1, .skip .., .node .. => isFalse (by simp)
  | _+1, .sparseNode .., .node .. | _+1, .node .., .sparseNode ..
  | _+1, .sparseNode .., .pass | _+1, .pass, .sparseNode ..
  | _+1, .sparseNode .., .skip .. | _+1, .skip .., .sparseNode .. => isFalse (by simp)
  | k+1, .sparseNode a r ad atail ix af f, .sparseNode b t bd btail iy bf g =>
    if e : ix = iy then
      match iy,e,bf,g with
      | _,rfl,bf,g =>
        letI : DecidableEq (D n k) := fun x y => withPtrEqDecEq x y fun _ => deq k x y
        letI : DecidableEq (Row n k) := fun x y => withPtrEqDecEq x y fun _ => req inferInstance x y
        decidable_of_iff (a = b ∧ r = t ∧ ad = bd ∧ atail = btail ∧
          ix.attach.all (fun i => decide (f i.val i.property = g i.val i.property)) = true) (by
          simp only [List.all_eq_true, List.mem_attach, true_implies, decide_eq_true_eq]
          rw [show (∀ i : {i // i ∈ ix}, f i.val i.property = g i.val i.property) ↔
              (∀ i h, f i h = g i h) from ⟨fun p i h => p ⟨i,h⟩, fun p i => p i.val i.property⟩]
          have eq : af = bf := Subsingleton.elim _ _
          subst bf
          simp [funext_iff])
    else isFalse (by intro h; cases h; exact e rfl)
  | k+1, .node a f, .node b g =>
    letI : DecidableEq (D n k) := fun x y => withPtrEqDecEq x y fun _ => deq k x y
    letI : DecidableEq (Row n k) := fun x y => withPtrEqDecEq x y fun _ => req inferInstance x y
    decidable_of_iff (a = b ∧ ∀ i, f i = g i) (by simp [funext_iff])

termination_by depth _ _ => depth
decreasing_by all_goals first | exact i.isLt | omega

instance : DecidableEq (D n k) := fun x y => withPtrEqDecEq x y fun _ => deq k x y


def zero : (k : Nat) → D n k
  | 0 => .leaf false
  | _+1 => .node 0 (fun _ => .nil)

def get (j : Fin n) : Row n k → D n k
  | .nil => zero k
  | .cons i t xs => if j = i then t else get j xs

def unitD : (k : Nat) → D n k
  | 0 => .leaf true
  | _+1 => .pass

def widen (tag : UInt64) (j k : Nat) (h : j ≤ k) (t : D n j) : D n k :=
  if e : j = k then e ▸ t else
    match k with
    | 0 => False.elim (e (by omega))
    | k+1 => .skip tag ⟨j,by omega⟩ t

-- The identity continuation is available only when no default write
-- already uses the input value as its output.
def hasOutput (i : Fin n) : Row n k → Bool
  | .nil => false
  | .cons j _ rest => i == j || hasOutput i rest

def insertIdentity (i : Fin n) (tail : D n k) : Row n k → Row n k
  | .nil => .cons i tail .nil
  | .cons j value rest =>
    if i < j then .cons i tail (.cons j value rest)
    else .cons j value (insertIdentity i tail rest)

def defaultRow (diagonal : Bool) (tail : D n k) (fallback : Row n k) (i : Fin n) : Row n k :=
  if diagonal && !hasOutput i fallback then insertIdentity i tail fallback else fallback

@[simp] theorem defaultRow_const (t : D n k) (r : Row n k) (i : Fin n) :
    defaultRow false t r i = r := rfl

@[simp] theorem defaultRow_diag (t : D n k) (i : Fin n) :
    defaultRow true t .nil i = .cons i t .nil := rfl

theorem defaultRow_existing (t : D n k) (r : Row n k) (i : Fin n)
    (h : hasOutput i r = true) : defaultRow true t r i = r := by
  simp [defaultRow,h]

-- Build the index before creating the lookup closure. The two definitions
-- keep map construction outside the executable lookup function.
@[noinline] def buildHashIndex (keys : List (Fin n)) :
    {m : Std.HashMap (Fin n) Unit // ∀ i, m.contains i = true ↔ i ∈ keys} :=
  ⟨Std.HashMap.ofList (keys.map fun i => (i, ())), by
    intro i
    simp [List.map_map, Function.comp_def]⟩

@[noinline] def hashLookup {keys : List (Fin n)}
    (index : {m : Std.HashMap (Fin n) Unit // ∀ i, m.contains i = true ↔ i ∈ keys})
    (i : Fin n) : Decidable (i ∈ keys) :=
  decidable_of_iff (index.val.contains i = true) (index.property i)

def view : D n (k+1) → Fin n → Row n k
  | .node _ f => f
  | .sparseNode _ r diagonal tail exceptions find f => fun i =>
    @dite _ (i ∈ exceptions) (find i) (fun h => f i h) (fun _ => defaultRow diagonal tail r i)
  | .skip h j t => fun i => .cons i (widen h j.val k (by omega) t) .nil
  | .pass => fun i => .cons i (unitD k) .nil

theorem get_insertIdentity (i j : Fin n) (tail : D n k) (row : Row n k)
    (absent : hasOutput i row = false) :
    get j (insertIdentity i tail row) = if j = i then tail else get j row := by
  cases row with
  | nil => simp [insertIdentity,get]
  | cons v child rest =>
    simp only [hasOutput,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at absent
    by_cases h : i < v
    · simp [insertIdentity,get,h]
    · by_cases e : j = v
      · subst j; simp [insertIdentity,get,h,Ne.symm absent.1]
      · rw [insertIdentity,if_neg h]
        simp only [get,if_neg e]
        exact get_insertIdentity i j tail rest absent.2
termination_by row

theorem get_combinedDefault (i j : Fin n) (tail : D n k) (row : Row n k) :
    get j (defaultRow true tail row i) =
      if hasOutput i row = false ∧ j = i then tail else get j row := by
  cases h : hasOutput i row with
  | false => simp [defaultRow,h,get_insertIdentity i j tail row h]
  | true => simp [defaultRow,h]

def eval : (k : Nat) → D n k → Pkt k n → Pkt k n → Prop
  | 0, .leaf b, _, _ => b = true
  | k+1, t, x, y => eval k (get (y 0) (view t (x 0))) (Fin.tail x) (Fin.tail y)

@[simp] theorem eval_zero (x y : Pkt k n) : ¬ eval k (zero k) x y := by
  induction k with
  | zero => simp [zero, eval]
  | succ k ih => rw [zero,eval,view,get]; apply ih

def keys : Row n k → List (Fin n)
  | .nil => []
  | .cons i _ l => i :: keys l

def hashRow (h : UInt64) : Row n k → UInt64
  | .nil => h
  | .cons i t l => hashRow (mixHash h (hash (i,t))) l

theorem present {l : Row n k} {j : Fin n} {x y : Pkt k n}
    (h : eval k (get j l) x y) : j ∈ keys l := by
  cases l with
  | nil => simp [get] at h
  | cons i t l =>
    rw [get] at h
    split at h
    · subst j; simp [keys]
    · exact List.mem_cons_of_mem _ (present h)
termination_by l

abbrev R (k n : Nat) := Pkt k n → Pkt k n → Prop

structure Key (n : Nat) where
  k : Nat
  mul : Bool
  a : D n k
  b : D n k
  deriving DecidableEq

instance : Hashable (Key n) where
  hash p := hash (p.k,p.mul,hash p.a,hash p.b)

def op (mul : Bool) (a b : R k n) : R k n :=
  if mul then fun x y => ∃ z, a x z ∧ b z y else fun x y => a x y ∨ b x y

abbrev Cert (r : R k n) := {t : D n k // eval k t = r}
local instance : Hashable (Σ k, D n k) := ⟨fun p => hash (p.1,hash p.2)⟩
abbrev Policy (d n : Nat) := NetKAT (schema d n)

private def predicateHash : Predicate (schema d n) → UInt64
  | .pFalse => 0
  | .pTrue => 1
  | .pFieldEq ⟨f,v⟩ => hash ((2 : Nat), (@Fin.val d f), (@Fin.val n v))
  | .pAnd p q => mixHash 3 (mixHash (predicateHash p) (predicateHash q))
  | .pOr p q => mixHash 4 (mixHash (predicateHash p) (predicateHash q))
  | .pNot p => mixHash 5 (predicateHash p)

private def policyHash : Policy d n → UInt64
  | .drop => 0
  | .id => 1
  | .test p => mixHash 2 (predicateHash p)
  | .completeTest a => (List.finRange d).foldl (fun h i => mixHash h (hash (@Fin.val n (a i)))) 3
  | .assign1 f v => hash ((4 : Nat), (@Fin.val d f), (@Fin.val n v))
  | .union p q => mixHash 5 (mixHash (policyHash p) (policyHash q))
  | .seq p q => mixHash 6 (mixHash (policyHash p) (policyHash q))
  | .star p => mixHash 7 (policyHash p)

local instance : Hashable (Σ d, Policy d n) := ⟨fun p => mixHash (hash p.1) (policyHash p.2)⟩

structure Arena (n : Nat) where
  compiled : Std.DHashMap (Σ d, Policy d n) (fun p => Cert (Semantics p.2)) := {}
  cache : Std.DHashMap (Key n) (fun p => Cert (op p.mul (eval p.k p.a) (eval p.k p.b))) := {}
  pool : Std.DHashMap (Σ k, D n k) (fun p => {a : D n p.1 // a = p.2}) := {}

abbrev M (n : Nat) := StateM (Arena n)

def intern (a : D n k) : M n {b // b = a} := fun s =>
  match s.pool.get? ⟨k,a⟩ with
  | some b => (b,s)
  | none => (⟨a,rfl⟩,{s with pool := s.pool.insert ⟨k,a⟩ ⟨a,rfl⟩})

-- Closure roots are interned by their ID table. Descendants use the
-- ordinary arena so a root does not go through two hash tables per round.
def finishNode (useArena : Bool) (a : D n k) : M n {b // b = a} :=
  if useArena then intern a else pure ⟨a,rfl⟩

-- Tabulation with an erased pointwise invariant.
def table {α β : Type} [DecidableEq β] {P : Fin n → α → Prop}
    (key : Fin n → β) (reuse : ∀ i j a, key i = key j → P j a → P i a)
    (f : ∀ i, M n {x // P i x}) : M n (∀ i, {x // P i x}) := do
  let rec go : (m : Nat) → m ≤ n → M n {a : Array α // a.size = m ∧
      ∀ (i : Fin n) (h : i.val < a.size), P i a[i.val]}
    | 0, _ => pure ⟨#[],by simp⟩
    | m+1, h => do
      let a ← go m (by omega)
      let i : Fin n := ⟨m,h⟩
      let x ← (show M n {x // P i x} from do
        if hp : 0 < m then
          let j : Fin n := ⟨m-1,by omega⟩
          if e : key i = key j then
            have hj : j.val < a.val.size := by
              have hs := a.property.1
              change m-1 < a.val.size
              omega
            return ⟨a.val[j.val]'hj,reuse i j _ e (a.property.2 j hj)⟩
        f i)
      return ⟨a.val.push x.val,by
        obtain ⟨hs,hp⟩ := a.property
        refine ⟨by simp [hs],?_⟩
        intro i hi
        rw [Array.getElem_push]
        split
        · apply hp
        · simp only [Array.size_push] at hi
          have e : i = ⟨m,h⟩ := Fin.ext (by simp; omega)
          rw [e]; exact x.property⟩
  let a ← go n le_rfl
  return fun i => ⟨a.val[i.val]'(by rw [a.property.1]; exact i.isLt),a.property.2 i (by rw [a.property.1]; exact i.isLt)⟩

local instance rowEq : DecidableEq (Row n k) :=
  fun x y => withPtrEqDecEq x y fun _ => req inferInstance x y

-- Store only deviations from a constant or input-preserving default.
def overrides (f base : Fin n → Row n k) :
    List (Fin n) → Std.HashMap (Fin n) (Row n k)
  | [] => {}
  | i::is =>
    let m := overrides f base is
    if f i = base i then m else m.insert i (f i)

theorem overrides_lookup (f base : Fin n → Row n k) (is : List (Fin n)) (i : Fin n) :
    ((overrides f base is)[i]?).getD (base i) = if i ∈ is then f i else base i := by
  induction is with
  | nil => simp [overrides]
  | cons j js ih =>
    by_cases e : i = j
    · subst j
      rw [overrides]
      split
      · rename_i h; rw [ih]; simp [h]
      · simp
    · rw [overrides]
      split <;> simp [ih,e,Ne.symm e,Std.HashMap.getElem?_insert]

def compress (f base : Fin n → Row n k) : {g : Fin n → Row n k // g = f} :=
  let m := overrides f base (List.finRange n)
  if m.size * 2 < n then
    ⟨fun i => (m[i]?).getD (base i), by
      funext i; simpa using overrides_lookup f base (List.finRange n) i⟩
  else ⟨f,rfl⟩

-- Majority voting finds a repeated row even if the first input is exceptional.
-- Normalize a singleton diagonal to the same pattern at every input.
def patternRow (i : Fin n) (r : Row n k) : Option (D n k) × Row n k :=
  match r with
  | .cons j t .nil => if j = i then (some t,.nil) else (none,r)
  | _ => (none,r)

def compact (f : Fin n → Row n k) : {g : Fin n → Row n k // g = f} :=
  if h : 0 < n then
    let first := f ⟨0,h⟩
    if k = 0 then ⟨f,rfl⟩
    else if eq : ∀ i, first = f i then ⟨fun _ => first,funext eq⟩
    else
      let vote := (List.finRange n).foldl (fun (v : Nat × Option (D n k) × Row n k) i =>
        let p := patternRow i (f i)
        if v.1 = 0 then (1,p)
        else if v.2 = p then (v.1 + 1,p) else (v.1 - 1,v.2)) (0,none,.nil)
      match vote.2 with
      | (some t,_) => compress f (fun i => .cons i t .nil)
      | (none,r) => compress f (fun _ => r)
  else ⟨f,rfl⟩

theorem diagonal {a : D n (k+1)} {t : D n k}
    (h : ∀ i, view a i = .cons i t .nil) (x y : Pkt (k+1) n) :
    eval (k+1) a x y ↔ x 0 = y 0 ∧ eval k t (Fin.tail x) (Fin.tail y) := by
  rw [eval,h,get]
  split
  · rename_i e; simp [e]
  · rename_i e; simp [get,Ne.symm e]

@[simp] theorem unit_correct (x y : Pkt k n) : eval k (unitD k) x y ↔ x = y := by
  induction k with
  | zero => simp [unitD,eval,Subsingleton.elim x y]
  | succ k ih =>
    rw [diagonal (t := unitD k) (fun _ => rfl),ih]
    exact ⟨fun h => by
      simpa using congrArg₂ (fun u v => Fin.cons u v : Fin n → Pkt k n → Pkt (k+1) n) h.1 h.2,
      fun e => by rw [e]; simp⟩

def ident (n k : Nat) : M n (Cert (fun x y : Pkt k n => x = y)) :=
  pure ⟨unitD k,by funext x y; exact propext (unit_correct x y)⟩

theorem widen_same (h : UInt64) (t : D n k) : widen h k k (Nat.le_refl _) t = t := by simp [widen]

def prepend (t : D n k) : D n (k+1) :=
  match t with
  | .skip h j u => widen h j.val _ (by omega) u
  | t => widen (mixHash 37 (hash t)) k _ (by omega) t

theorem view_prepend (t : D n k) (i : Fin n) :
    view (prepend t) i = .cons i t .nil := by
  cases t <;> simp [prepend,widen,view]
  next j h target u =>
    have hlt := target.isLt
    simp [view,widen,show target.val ≠ j+1 by omega,show target.val ≠ j+1+1 by omega]

def liftField (t : D n k) (useArena : Bool := true) : M n (Cert (fun x y : Pkt (k+1) n =>
    x 0 = y 0 ∧ eval k t (Fin.tail x) (Fin.tail y))) := do
  if h : t = zero k then
    return ⟨zero _, by funext x y; simp [h]⟩
  if h : t = unitD k then
    return ⟨.pass, by
      rw [h]; funext x y; exact propext (diagonal (fun _ => rfl) x y)⟩
  let a ← finishNode useArena (prepend t)
  return ⟨a.val,by rw [a.property]; funext x y; exact propext (diagonal (view_prepend t) x y)⟩



-- Only exceptional inputs need to be evaluated by a subsequent row join.
def sparseInput (f fallback : Fin n → Row n k) :=
  (List.finRange n).filter fun i => f i != fallback i

theorem sparseInput_sound (f fallback : Fin n → Row n k)
    (i : Fin n) (h : i ∉ sparseInput f fallback) : f i = fallback i := by
  by_contra e
  exact h (by simp [sparseInput,e])

-- Rows constructed by the join are ordered. At input zero, an identity
-- continuation therefore appears first whenever it is present.
def defaultPattern (i : Fin n) (r : Row n k) : Option (D n k) × Row n k :=
  match r with
  | .cons j t rest => if j = i then (some t,rest) else (none,r)
  | .nil => (none,r)

def make (f : Fin n → Row n k) (useArena : Bool := true) : M n {t : D n (k+1) //
    ∀ x y, eval (k+1) t x y ↔ eval k (get (y 0) (f (x 0))) (Fin.tail x) (Fin.tail y)} := do
  let rows := Array.ofFn f
  let g : Fin n → Row n k := fun i => rows[i.val]'(by simp [rows])
  have eg : g = f := by funext i; simp [g,rows]
  if hn : 0 < n then
    if let .cons _ t .nil := g ⟨0,hn⟩ then
      if e : ∀ i, g i = .cons i t .nil then
        let u ← liftField t useArena
        return ⟨u.val,by
          intro x y; rw [u.property,← eg,e,get]
          split
          · rename_i eq; simp [eq]
          · rename_i eq; simp [get,Ne.symm eq]⟩
  let h : UInt64 := rows.foldl (fun h row =>
    match row with
    | .nil => h * 16777619
    | _ => hashRow h row) 0
  if hn : 3 < n then
    let first := g ⟨0,by omega⟩
    let (candidate, writes) := defaultPattern ⟨0,by omega⟩ first
    let (diag, fallback) := match candidate with
      | some t =>
        if (sparseInput g (defaultRow true t writes)).length * 2 < n then
          (some t,writes)
        else (none,first)
      | none => (none,writes)
    let tail := diag.getD (zero k)
    let base := defaultRow diag.isSome tail fallback
    let exceptions := sparseInput g base
    if exceptions.length * 2 < n then
      let m := overrides g base exceptions
      let child : Fin n → Row n k := fun i => (m[i]?).getD (base i)
      have ec : child = g := by
        funext i
        change ((overrides g base exceptions)[i]?).getD (base i) = g i
        rw [overrides_lookup]
        split
        · rfl
        · exact (sparseInput_sound g base _ (by assumption)).symm
      let t ← finishNode useArena (D.sparseNode h fallback diag.isSome tail exceptions (hashLookup (buildHashIndex exceptions)) (fun i _ => child i))
      return ⟨t.val,by
        rw [t.property]; intro x y
        simp only [eval,view,ec,← eg]
        split
        · rfl
        · rw [sparseInput_sound g base _ (by assumption)]⟩
  let c := compact g
  let t ← finishNode useArena (D.node h c.val)
  return ⟨t.val,by rw [t.property,c.property,eg]; intros; rfl⟩

def sparse (r : Fin n → R k n) (f : ∀ j, M n (Cert (r j))) :
    (js : List (Fin n)) → M n {l : Row n k // ∀ j x y,
      eval k (get j l) x y ↔ j ∈ js ∧ r j x y}
  | [] => pure ⟨.nil,by simp [get]⟩
  | i::is => do
    let t ← f i
    let tail ← sparse r f is
    if e : t.val = zero k then
      return ⟨tail.val,by
        intro j x y; rw [tail.property]
        by_cases h : j = i
        · subst j; rw [← t.property,e]; simp
        · simp [h]⟩
    else
      return ⟨.cons i t.val tail.val,by
        intro j x y; by_cases h : j = i
        · subst j; simp [get,t.property]
        · simp [get,h,tail.property]⟩

-- Sorting brings duplicate candidates together. Removing adjacent
-- duplicates preserves membership independently of the sort order.
def uniqueRuns {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    match xs with
    | [] => [x]
    | y :: _ => if x = y then uniqueRuns xs else x :: uniqueRuns xs

@[simp] theorem mem_uniqueRuns {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    x ∈ uniqueRuns xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueRuns]
  | cons a xs ih =>
    cases xs with
    | nil => simp [uniqueRuns]
    | cons b xs =>
      by_cases h : a = b
      · rw [uniqueRuns, if_pos h, ih]
        simp [h]
      · rw [uniqueRuns, if_neg h]
        simp only [List.mem_cons, ih]

-- Binary fields have at most two candidates, so testing the two possible
-- values avoids sorting the multiset produced by a join.
def outputSupport (xs : List (Fin n)) : List (Fin n) :=
  if n ≤ 2 then (List.finRange n).filter (fun j => xs.contains j)
  else uniqueRuns (xs.mergeSort (fun a b => a ≤ b))

@[simp] theorem mem_outputSupport (j : Fin n) (xs : List (Fin n)) :
    j ∈ outputSupport xs ↔ j ∈ xs := by
  unfold outputSupport
  split <;> simp

def buildRows {α : Type} [DecidableEq α] (r : R (k+1) n) (key : Fin n → α)
    (uniform : ∀ i u, key i = key u → ∀ (x : Pkt k n) y,
      r (Fin.cons i x) y ↔ r (Fin.cons u x) y)
    (mk : ∀ i, M n {row : Row n k // ∀ j x y,
      eval k (get j row) x y ↔ r (Fin.cons i x) (Fin.cons j y)}) (useArena : Bool := true) :
    M n (Cert r) := do
  let P := fun i (row : Row n k) => ∀ j x y,
    eval k (get j row) x y ↔ r (Fin.cons i x) (Fin.cons j y)
  let rows ← (show M n (∀ i, {row // P i row}) from do
    if hn : 0 < n then
      let u : Fin n := ⟨0,hn⟩
      if h : ∀ i, key i = key u then
        let defaultRow ← mk u
        return fun i => ⟨defaultRow.val,by
          intro j x y
          exact (defaultRow.property j x y).trans (uniform i u (h i) x _).symm⟩
    table key (fun i j row e h out x y =>
      (h out x y).trans (uniform i j e x _).symm) mk)
  let t ← make (fun i => (rows i).val) useArena
  return ⟨t.val, by
    funext x y; apply propext
    rw [t.property, (rows _).property]; simp⟩

def build {α : Type} [DecidableEq α] (r : R (k+1) n) (key : Fin n → α)
    (uniform : ∀ i u, key i = key u → ∀ (x : Pkt k n) y,
      r (Fin.cons i x) y ↔ r (Fin.cons u x) y)
    (support : Fin n → List (Fin n))
    (ok : ∀ (i j : Fin n) (x y : Pkt k n), r (Fin.cons i x) (Fin.cons j y) → j ∈ support i)
    (f : ∀ i j : Fin n, M n (Cert (fun x y : Pkt k n => r (Fin.cons i x) (Fin.cons j y)))) (useArena : Bool := true) :
    M n (Cert r) := do
  buildRows r key uniform (fun i => do
    let row ← sparse (fun j x y => r (Fin.cons i x) (Fin.cons j y)) (f i)
      (outputSupport (support i))
    return ⟨row.val,by
      intro j x y; rw [row.property]
      simp only [mem_outputSupport]
      exact and_iff_right_of_imp (ok i j x y)⟩) useArena

def memo (m : Bool) (a b : D n k)
    (run : Unit → M n (Cert (op m (eval k a) (eval k b)))) :
    M n (Cert (op m (eval k a) (eval k b))) := fun s =>
  let key : Key n := ⟨k,m,a,b⟩
  match s.cache.get? key with
  | some v => (v,s)
  | none =>
    let (v,s) := run () s
    (v,{s with cache := s.cache.insert key v})

def empty (n k : Nat) : Cert (fun _ _ : Pkt k n => False) :=
  ⟨zero k,by funext x y; simp⟩

def strip (a : D n (k+1)) : Option {t : D n k // ∀ x y,
    eval (k+1) a x y ↔ x 0 = y 0 ∧ eval k t (Fin.tail x) (Fin.tail y)} :=
  match a with
  | .pass => some ⟨unitD k,diagonal (fun _ => rfl)⟩
  | .skip h j t => some ⟨widen h j.val k (by omega) t,diagonal (fun _ => rfl)⟩
  | .node .. | .sparseNode .. => none

theorem skip_op (m : Bool) (a b : D n (k+1)) (u v : D n k)
    (ha : ∀ x y, eval (k+1) a x y ↔ x 0 = y 0 ∧ eval k u (Fin.tail x) (Fin.tail y))
    (hb : ∀ x y, eval (k+1) b x y ↔ x 0 = y 0 ∧ eval k v (Fin.tail x) (Fin.tail y))
    (x y : Pkt (k+1) n) :
    op m (eval (k+1) a) (eval (k+1) b) x y ↔
      x 0 = y 0 ∧ op m (eval k u) (eval k v) (Fin.tail x) (Fin.tail y) := by
  cases m
  · simp [op,ha,hb,and_or_left]
  simp only [op,if_true,ha,hb]
  constructor
  · rintro ⟨z,⟨e,l⟩,h,r⟩
    exact ⟨e.trans h,Fin.tail z,l,r⟩
  · rintro ⟨h,z,l,r⟩
    exact ⟨Fin.cons (x 0) z,by simp [l,h,r]⟩

def cached (m : Bool) (a b : D n k)
    (run : Unit → M n (Cert (op m (eval k a) (eval k b)))) (useArena : Bool := true) :
    M n (Cert (op m (eval k a) (eval k b))) := do
  if ha : a = zero k then
    return ⟨if m then a else b, by
      rw [ha]; funext x y; cases m <;> simp [op]⟩
  else if hb : b = zero k then
    return ⟨if m then b else a, by
      rw [hb]; funext x y; cases m <;> simp [op]⟩
  else if e : m = false ∧ a = b then
    return ⟨a,by rw [e.1,e.2]; funext x y; simp [op]⟩
  else if ha : m = true ∧ a = unitD k then
    return ⟨b,by rw [ha.1,ha.2]; funext x y; simp [op]⟩
  else if hb : m = true ∧ b = unitD k then
    return ⟨a,by rw [hb.1,hb.2]; funext x y; simp [op]⟩
  else if !useArena then run ()
  else if h : m = false ∧ hash a > hash b then
    have commute : op m (eval k a) (eval k b) = op m (eval k b) (eval k a) := by
      rw [h.1]; funext x y; exact propext or_comm
    let t ← memo m b a fun _ => do
      let t ← run ()
      return ⟨t.val,t.property.trans commute⟩
    return ⟨t.val,t.property.trans commute.symm⟩
  else memo m a b run

def preserve (j : Nat) (r : R j n) (k : Nat) (h : j ≤ k) : R k n :=
  if e : j = k then e ▸ r else
    match k with
    | 0 => False.elim (e (by omega))
    | k+1 => fun x y => x 0 = y 0 ∧ preserve j r k (by omega) (Fin.tail x) (Fin.tail y)

theorem eval_widen (tag : UInt64) (j k : Nat) (h : j ≤ k) (t : D n j) :
    eval k (widen tag j k h t) = preserve j (eval j t) k h := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    subst j
    simp [widen,preserve]
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; simp [widen,preserve]
    · funext x y; apply propext
      rw [widen,preserve,dif_neg e,dif_neg e]
      rw [diagonal (fun _ => rfl),ih]

theorem preserve_step (j k : Nat) (h : j ≤ k) (r : R j n) :
    preserve j r (k+1) (by omega) = fun x y =>
      x 0 = y 0 ∧ preserve j r k h (Fin.tail x) (Fin.tail y) := by
  rw [preserve,dif_neg (by omega : j ≠ k+1)]

theorem preserve_op (m : Bool) (j k : Nat) (h : j ≤ k) (a b : R j n) :
    op m (preserve j a k h) (preserve j b k h) = preserve j (op m a b) k h := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    subst j
    simp [preserve]
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; simp [preserve]
    · simp only [preserve_step j k (by omega : j ≤ k), ← ih]
      funext x y; apply propext
      cases m
      · simp [op,and_or_left]
      · simp only [op,if_true]
        constructor
        · rintro ⟨z,⟨e,l⟩,h,r⟩
          exact ⟨e.trans h,Fin.tail z,l,r⟩
        · rintro ⟨h,z,l,r⟩
          exact ⟨Fin.cons (x 0) z,by simp [l,h,r]⟩

def prefixInfo (a : D n k) : Option (Σ j : Fin k, {t : D n j.val //
    ∃ tag, a = widen tag j.val k (Nat.le_of_lt j.isLt) t}) :=
  match a with
  | .skip tag j t => some ⟨j,t,tag,by simp [widen,show j.val ≠ _ by exact Nat.ne_of_lt j.isLt]⟩
  | _ => none

theorem widen_widen (tag : UInt64) (j l k : Nat) (hj : j ≤ l) (hl : l < k) (t : D n j) :
    eval k (widen tag j k (by omega) t) =
    preserve l (eval l (widen tag j l hj t)) k (by omega) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk : l ≤ k := by omega
    rw [eval_widen, preserve_step j k (hj.trans hk), preserve_step l k hk]
    by_cases e : l = k
    · subst l
      have self : preserve k (eval k (widen tag j k hj t)) k hk =
          eval k (widen tag j k hj t) := by simp [preserve]
      rw [self,eval_widen]
    · have h' : l < k := by omega
      rw [← ih h',eval_widen]

def prefixAt (a : D n k) (j : Fin k) (t : D n j.val)
    (h : ∃ tag, a = widen tag j.val k (Nat.le_of_lt j.isLt) t)
    (l : Fin k) (hle : j.val ≤ l.val) :
    {u : D n l.val // eval k a = preserve l.val (eval l.val u) k (Nat.le_of_lt l.isLt)} :=
  let tag := fingerprint a
  ⟨widen tag j.val l.val hle t,by
    obtain ⟨tag',e⟩ := h
    rw [e,widen_widen tag' j.val l.val k hle l.isLt,eval_widen tag',eval_widen tag]⟩

theorem preserve_unit (j k : Nat) (h : j ≤ k) :
    preserve j (eval j (unitD j : D n j)) k h = eval k (unitD k : D n k) := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    subst j
    simp [preserve]
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; simp [preserve]
    · rw [preserve_step j k (by omega), ih]
      funext x y
      exact (propext (diagonal (a := unitD (k+1)) (fun _ => rfl) x y)).symm

def sharedPrefix (a b : D n k) : Option (Σ l : Fin k,
    {p : D n l.val × D n l.val // 
      eval k a = preserve l.val (eval l.val p.1) k (Nat.le_of_lt l.isLt) ∧
      eval k b = preserve l.val (eval l.val p.2) k (Nat.le_of_lt l.isLt)}) := do
  match prefixInfo a, prefixInfo b with
  | some ⟨i,u⟩, some ⟨j,v⟩ =>
    let l : Fin k := ⟨max i.val j.val, max_lt i.isLt j.isLt⟩
    let x := prefixAt a i u.val u.property l (le_max_left ..)
    let y := prefixAt b j v.val v.property l (le_max_right ..)
    return ⟨l,(x.val,y.val),x.property,y.property⟩
  | some ⟨i,u⟩, none =>
    if h : b = unitD k then
      let x := prefixAt a i u.val u.property i le_rfl
      return ⟨i,(x.val,unitD i.val),x.property,by
        exact (congrArg (eval k) h).trans (preserve_unit _ _ _).symm⟩
    else none
  | none, some ⟨j,v⟩ =>
    if h : a = unitD k then
      let y := prefixAt b j v.val v.property j le_rfl
      return ⟨j,(unitD j.val,y.val),by
        exact (congrArg (eval k) h).trans (preserve_unit _ _ _).symm,y.property⟩
    else none
  | none, none => none

theorem preserve_inj (i : Fin n) (j k : Nat) (h : j ≤ k) (a b : R j n) :
    preserve j a k h = preserve j b k h ↔ a = b := by
  constructor
  · induction k with
    | zero =>
      have e : j = 0 := by omega
      subst j
      simp [preserve]
    | succ k ih =>
      by_cases e : j = k+1
      · subst j; simp [preserve]
      · have h' : j ≤ k := by omega
        intro eq
        apply ih h'
        funext x y
        simpa only [preserve_step j k h', Fin.cons_zero, Fin.tail_cons, true_and] using
          congrFun (congrFun eq (Fin.cons i x)) (Fin.cons i y)
  · rintro rfl; rfl

def same : (k : Nat) → D n k → D n k → Bool
  | 0, .leaf a, .leaf b => a == b
  | k+1, x, y =>
    if x = y then true
    else if let some ⟨l,p⟩ := sharedPrefix x y then
      if 0 < n then same l.val p.val.1 p.val.2 else true
    else decide (∀ i j, same k (get j (view x i)) (get j (view y i)) = true)
termination_by depth _ _ => depth
decreasing_by all_goals first | exact l.isLt | omega

theorem same_iff (a b : D n k) : same k a b = true ↔ eval k a = eval k b := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => cases a; cases b; simp [same, funext_iff, eval]
    | succ k =>
      rw [same]
      split
      · rename_i h; rw [h]; simp
      split
      · rename_i l p _
        have ha := p.property.1
        have hb := p.property.2
        by_cases hn : 0 < n
        · have inj := preserve_inj (⟨0,hn⟩ : Fin n) l.val (k+1)
              (Nat.le_of_lt l.isLt) (eval l.val p.val.1) (eval l.val p.val.2)
          exact (by
            simp only [if_pos hn, ih l.val l.isLt]
            exact (show (eval (k+1) a = eval (k+1) b) ↔ _ by exact ⟨fun h => ha.symm.trans (h.trans hb), fun h => ha.trans (h.trans hb.symm)⟩).trans inj |>.symm)
        · simp only [if_neg hn, true_iff]
          funext x y
          exact False.elim (by have := (x 0).isLt; omega)
      · simp only [decide_eq_true_eq, ih k (Nat.lt_succ_self k)]
        constructor
        · intro h; funext x y; rw [eval, eval, h]
        · intro h i j; funext x y
          simpa [eval] using congrFun (congrFun h (Fin.cons i x)) (Fin.cons j y)

private theorem preserve_zero (j k : Nat) (h : j ≤ k) :
    preserve j (eval j (zero j : D n j)) k h = eval k (zero k : D n k) := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    subst j
    simp [preserve]
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; simp [preserve]
    · rw [preserve_step j k (by omega), ih]
      funext x y
      simp

def rebuildPrefix (l : Fin k) (t : D n l.val) (useArena : Bool := true) :
    M n (Cert (preserve l.val (eval l.val t) k (Nat.le_of_lt l.isLt))) := do
  if h : t = unitD l.val then
    return ⟨unitD k,by rw [h,preserve_unit]⟩
  if h : t = zero l.val then
    return ⟨zero k,by rw [h,preserve_zero]⟩
  let r ← finishNode useArena (widen (mixHash 37 (hash t)) l.val k (Nat.le_of_lt l.isLt) t)
  return ⟨r.val,by rw [r.property,eval_widen]⟩

def exceptionTable {P : Fin n → Row n k → Prop}
    (mk : ∀ i, M n {r // P i r}) :
    (is : List (Fin n)) → M n
      {m : Std.DHashMap (Fin n) (fun i => {r // P i r}) //
        ∀ i, (m.get? i).isSome = true ↔ i ∈ is}
  | [] => pure ⟨{},by simp⟩
  | i :: is => do
    let m ← exceptionTable mk is
    let row ← mk i
    return ⟨m.val.insert i row, by
      intro j
      by_cases e : j = i
      · subst j; simp [Std.DHashMap.get?_insert_self]
      · rw [Std.DHashMap.get?_insert]
        simp [e,Ne.symm e,m.property j]⟩

def buildSparse (r : Fin n → Fin n → R k n) (fallback : Row n k) (diagonal : Bool)
    (tail : D n k) (exceptions : List (Fin n))
    (sound : ∀ i, i ∉ exceptions → ∀ j x y,
      eval k (get j (defaultRow diagonal tail fallback i)) x y ↔ r i j x y)
    (mk : ∀ i, M n {row : Row n k // ∀ j x y, eval k (get j row) x y ↔ r i j x y}) (useArena : Bool := true) :
    M n {t : D n (k+1) // ∀ i j x y, eval k (get j (view t i)) x y ↔ r i j x y} := do
  let base := defaultRow diagonal tail fallback
  let edits ← exceptionTable mk exceptions
  let child := fun i => ((edits.val.get? i).map Subtype.val).getD (base i)
  have hchild i j x y : eval k (get j (child i)) x y ↔
      r i j x y := by
    cases he : edits.val.get? i with
    | some row => simpa [child,he] using row.property j x y
    | none =>
      have absent : i ∉ exceptions := by
        intro hi
        have h := (edits.property i).mpr hi
        simp [he] at h
      simpa [child,he,base] using sound i absent j x y
  let live := exceptions.filter fun i => child i != base i
  let tag := live.foldl (fun h i => hashRow (mixHash h (hash i)) (child i))
    (hashRow (mixHash 73 (hash (diagonal,hash tail))) fallback)
  let t ← finishNode useArena (D.sparseNode tag fallback diagonal tail live (hashLookup (buildHashIndex live)) (fun i _ => child i))
  return ⟨t.val,by
    rw [t.property]
    have lookup i : view (D.sparseNode tag fallback diagonal tail live (hashLookup (buildHashIndex live)) (fun i _ => child i)) i = child i := by
      simp only [view]
      split
      · rfl
      · rename_i hi
        by_cases present : i ∈ exceptions
        · have eq : child i = base i := by
            by_contra ne
            exact hi (by simp [live,present,ne])
          exact eq.symm
        · have hnone : edits.val.get? i = none := by
            cases he : edits.val.get? i with
            | none => rfl
            | some r => exact False.elim (present ((edits.property i).mp (by simp [he])))
          simp [child,hnone,base]
    intro i j x y
    rw [lookup]
    exact hchild i j x y⟩

theorem diagonal_get (i j : Fin n) (a : D n k) (x y : Pkt k n) :
    eval k (get j (.cons i a .nil)) x y ↔ j = i ∧ eval k a x y := by
  by_cases h : j = i <;> simp [get,h]

def mergeRow (a b : Row n k)
    (add : (a b : D n k) → M n (Cert (op false (eval k a) (eval k b)))) :
    M n {row : Row n k // ∀ j x y, eval k (get j row) x y ↔
      eval k (get j a) x y ∨ eval k (get j b) x y} := do
  let t ← sparse _ (fun j => add (get j a) (get j b))
    (uniqueRuns ((keys a ++ keys b).mergeSort (fun i j => i ≤ j)))
  return ⟨t.val,by
    intro j x y
    rw [t.property]
    simp only [mem_uniqueRuns,List.mem_mergeSort]
    exact and_iff_right_of_imp (fun h => List.mem_append.mpr (h.imp present present))⟩

def sparseUnion (a b : D n (k+1)) (ra rb : Row n k) (u v : D n k)
    (diagonal : Bool) (xs ys : List (Fin n))
    (hrows : diagonal = true → ra = .nil ∧ rb = .nil)
    (ha : ∀ i, i ∉ xs → view a i = defaultRow diagonal u ra i)
    (hb : ∀ i, i ∉ ys → view b i = defaultRow diagonal v rb i)
    (add : (a b : D n k) → M n (Cert (op false (eval k a) (eval k b)))) (useArena : Bool := true) :
    M n (Cert (op false (eval (k+1) a) (eval (k+1) b))) := do
  let branches := uniqueRuns ((xs ++ ys).mergeSort (fun a b => a ≤ b))
  let finish := fun fallback diag tail h => do
    let t ← buildSparse (fun i j x y =>
      eval k (get j (view a i)) x y ∨ eval k (get j (view b i)) x y)
      fallback diag tail branches h (fun i => mergeRow (view a i) (view b i) add) useArena
    pure (⟨t.val,by funext x y; exact propext (t.property ..)⟩ :
      Cert (op false (eval (k+1) a) (eval (k+1) b)))
  match diagonal with
  | false =>
    let r ← mergeRow ra rb add
    finish r.val false (zero k) (by
      intro i hi j x y
      simp only [branches,mem_uniqueRuns,List.mem_mergeSort] at hi
      dsimp only
      rw [ha i (fun h => hi (List.mem_append_left _ h)),hb i (fun h => hi (List.mem_append_right _ h))]
      exact r.property j x y)
  | true =>
    let t ← add u v
    finish .nil true t.val (by
      intro i hi j x y
      simp only [branches,mem_uniqueRuns,List.mem_mergeSort] at hi
      dsimp only
      rw [ha i (fun h => hi (List.mem_append_left _ h)),hb i (fun h => hi (List.mem_append_right _ h))]
      obtain ⟨hra,hrb⟩ := hrows rfl
      simp [hra,hrb,diagonal_get,t.property,op,and_or_left])

def sparseShape (a : D n (k+1)) : Option
    {p : Bool × Row n k × D n k × List (Fin n) //
      (p.1 = true → p.2.1 = .nil) ∧
      ∀ i, i ∉ p.2.2.2 → view a i = defaultRow p.1 p.2.2.1 p.2.1 i} :=
  match a with
  | .sparseNode _ r diag tail exceptions _ _ =>
    if h : diag = true → r = .nil then
      some ⟨(diag,r,tail,exceptions),h,by intro i hi; simp [view,hi]⟩
    else none
  | _ => none

def sharedSparseShape (a b : D n (k+1)) : Option
    {p : Bool × Row n k × Row n k × D n k × D n k × List (Fin n) × List (Fin n) //
      (p.1 = true → p.2.1 = .nil ∧ p.2.2.1 = .nil) ∧
      ∀ i, (i ∉ p.2.2.2.2.2.1 → view a i = defaultRow p.1 p.2.2.2.1 p.2.1 i) ∧
           (i ∉ p.2.2.2.2.2.2 → view b i = defaultRow p.1 p.2.2.2.2.1 p.2.2.1 i)} := do
  let ⟨⟨da,ra,u,xs⟩,hda,ha⟩ ← sparseShape a
  let ⟨⟨db,rb,v,ys⟩,hdb,hb⟩ ← sparseShape b
  if h : da = db then
    return ⟨(da,ra,rb,u,v,xs,ys),fun e => ⟨hda e,hdb (h.symm.trans e)⟩,
      fun i => ⟨ha i,by simpa only [h] using hb i⟩⟩
  else none

def plusWithRoot : Bool → (k : Nat) → (a b : D n k) → M n (Cert (op false (eval k a) (eval k b)))
  | _, 0, .leaf a, .leaf b => pure ⟨.leaf (a || b),by funext x y; simp [op,eval]⟩
  | useArena, k+1, a, b => cached false a b (fun _ =>
    if let some ⟨⟨diag,ra,rb,u,v,xs,ys⟩,h⟩ := sharedSparseShape a b then
      sparseUnion a b ra rb u v diag xs ys h.1 (fun i => (h.2 i).1) (fun i => (h.2 i).2) (plusWithRoot true k) useArena
    else
      if let some ⟨l,p⟩ := sharedPrefix a b then do
        let c ← plusWithRoot true l.val p.val.1 p.val.2
        let t ← rebuildPrefix l c.val useArena
        return ⟨t.val,by exact t.property.trans ((congrArg (fun r => preserve l.val r (k+1) (Nat.le_of_lt l.isLt)) c.property).trans ((preserve_op _ _ _ _ _ _).symm.trans (congrArg₂ (op _) p.property.1.symm p.property.2.symm)))⟩
      else
        match strip a, strip b with
        | some u, some v => do
          let c ← plusWithRoot true k u.val v.val
          let t ← liftField c.val useArena
          return ⟨t.val,by
            rw [t.property,c.property]; funext x y
            exact propext (skip_op false a b _ _ u.property v.property x y).symm⟩
        | _, _ =>
          let f := view a
          let g := view b
          letI : DecidableEq (Row n k) := fun x y => withPtrEqDecEq x y fun _ => req inferInstance x y
          build _ (fun i => (f i,g i)) (by
            intro i u e x y
            obtain ⟨h,l⟩ := Prod.mk.inj e
            simp [op,eval,← show f = view a from rfl,← show g = view b from rfl,h,l]) (fun i => keys (f i) ++ keys (g i)) (by
            intro i j x y h
            simp [op,eval] at h
            exact List.mem_append.mpr (h.imp present present)) (fun i j => do
            let t ← plusWithRoot true k (get j (f i)) (get j (g i))
            return ⟨t.val,by rw [t.property]; funext x y; simp [op,eval,f,g]⟩) useArena
    ) useArena
termination_by _ depth _ _ => depth
decreasing_by all_goals first | exact l.isLt | omega

def plus (k : Nat) (a b : D n k) : M n (Cert (op false (eval k a) (eval k b))) :=
  plusWithRoot true k a b



def sumMid (a b : Fin n → D n k)
    (prod : (x y : D n k) → M n (Cert (op true (eval k x) (eval k y)))) :
    (is : List (Fin n)) → M n (Cert (fun x y : Pkt k n =>
      ∃ i ∈ is, ∃ z, eval k (a i) x z ∧ eval k (b i) z y))
  | [] => pure ⟨(empty n k).val,by rw [(empty n k).property]; simp⟩
  | [i] => do
    let p ← prod (a i) (b i)
    return ⟨p.val,by rw [p.property]; funext x y; simp [op]⟩
  | i::is => do
    let p ← prod (a i) (b i)
    let q ← sumMid a b prod is
    let t ← plus k p.val q.val
    return ⟨t.val,by rw [t.property,p.property,q.property]; funext x y; simp [op]⟩

-- Bucket each feasible intermediate/output pair once. The keys are output
-- values and a bucket contains exactly the corresponding intermediates.
def outputBuckets {α : Type} : List (Fin n × α) → Std.HashMap (Fin n) (List α)
  | [] => {}
  | (j,i) :: pairs =>
    let m := outputBuckets pairs
    m.insert j (i :: (m[j]?).getD [])

theorem mem_outputBuckets {α : Type} (pairs : List (Fin n × α)) (j : Fin n) (i : α) :
    i ∈ ((outputBuckets pairs)[j]?).getD [] ↔ (j,i) ∈ pairs := by
  induction pairs with
  | nil => simp [outputBuckets]
  | cons pair pairs ih =>
    rcases pair with ⟨j',i'⟩
    by_cases h : j = j'
    · subst j'
      simp [outputBuckets, ih]
    · simp [outputBuckets, Std.HashMap.getElem?_insert, h, Ne.symm h, ih]

-- Join one sparse input row with the right operand's actual outgoing rows.
def joinRow (left : Row n k) (right : Fin n → Row n k)
    (prod : (a b : D n k) → M n (Cert (op true (eval k a) (eval k b)))) :
    M n {r : Row n k // ∀ j x y, eval k (get j r) x y ↔
      ∃ i z, eval k (get i left) x z ∧ eval k (get j (right i)) z y} := do
  let edges := (keys left).flatMap fun i => (keys (right i)).map fun j => (j,i)
  let buckets := outputBuckets edges
  have he j i : (j,i) ∈ edges ↔ i ∈ keys left ∧ j ∈ keys (right i) := by
    simp [edges,List.mem_flatMap,List.mem_map,Prod.mk.injEq,eq_comm,and_assoc]
  let r ← sparse (fun j x y => ∃ i z, eval k (get i left) x z ∧
      eval k (get j (right i)) z y) (fun j => do
    let t ← sumMid (fun i => get i left) (fun i => get j (right i)) prod ((buckets[j]?).getD [])
    return ⟨t.val,by
      rw [t.property]
      funext x y; apply propext
      exact ⟨fun ⟨i,_,z,a,b⟩ => ⟨i,z,a,b⟩, fun ⟨i,z,a,b⟩ =>
        ⟨i,(mem_outputBuckets edges j i).mpr ((he j i).mpr ⟨present a,present b⟩),z,a,b⟩⟩⟩)
    (outputSupport (edges.map Prod.fst))
  return ⟨r.val,by
    intro j x y
    rw [r.property]
    simp only [mem_outputSupport]
    apply and_iff_right_of_imp
    rintro ⟨i,z,a,b⟩
    exact List.mem_map.mpr ⟨(j,i),(he j i).mpr ⟨present a,present b⟩,rfl⟩⟩


def composeSparse (a b : D n (k+1)) (fallback : Row n k) (diagonal : Bool)
    (tail : D n k) (exceptions : List (Fin n))
    (sound : ∀ i, i ∉ exceptions → ∀ j x y,
      eval k (get j (defaultRow diagonal tail fallback i)) x y ↔
        ∃ m z, eval k (get m (view a i)) x z ∧ eval k (get j (view b m)) z y)
    (prod : (x y : D n k) → M n (Cert (op true (eval k x) (eval k y)))) (useArena : Bool := true) :
    M n (Cert (op true (eval (k+1) a) (eval (k+1) b))) := do
  let t ← buildSparse (fun i j x y =>
      ∃ m z, eval k (get m (view a i)) x z ∧ eval k (get j (view b m)) z y)
    fallback diagonal tail exceptions sound (fun i => joinRow (view a i) (view b) prod) useArena
  return ⟨t.val,by
    funext x y; apply propext
    simp only [eval,op,if_true,t.property]
    constructor
    · rintro ⟨i,z,hl,hr⟩
      exact ⟨Fin.cons i z,by simpa using hl,by simpa using hr⟩
    · rintro ⟨z,hl,hr⟩
      exact ⟨z 0,Fin.tail z,hl,hr⟩⟩

def composeSparseLeft (a b : D n (k+1)) (fallback : Row n k) (exceptions : List (Fin n))
    (sound : ∀ i, i ∉ exceptions → view a i = fallback)
    (prod : (x y : D n k) → M n (Cert (op true (eval k x) (eval k y)))) (useArena : Bool := true) :
    M n (Cert (op true (eval (k+1) a) (eval (k+1) b))) := do
  let t ← joinRow fallback (view b) prod
  composeSparse a b t.val false (zero k) exceptions
    (by intro i hi j x y; rw [sound i hi]; exact t.property j x y) prod useArena

def composeDiagonals (a b : D n (k+1)) (u v : D n k) (xs ys : List (Fin n))
    (ha : ∀ i, i ∉ xs → view a i = .cons i u .nil)
    (hb : ∀ i, i ∉ ys → view b i = .cons i v .nil)
    (prod : (x y : D n k) → M n (Cert (op true (eval k x) (eval k y)))) (useArena : Bool := true) :
    M n (Cert (op true (eval (k+1) a) (eval (k+1) b))) := do
  let t ← prod u v
  composeSparse a b .nil true t.val (uniqueRuns ((xs ++ ys).mergeSort (fun a b => a ≤ b))) (by
    intro i hi j x y
    simp only [mem_uniqueRuns,List.mem_mergeSort] at hi
    have hx : i ∉ xs := fun h => hi (List.mem_append_left _ h)
    have hy : i ∉ ys := fun h => hi (List.mem_append_right _ h)
    simp only [defaultRow_diag, diagonal_get, t.property, op, if_true, ha i hx]
    constructor
    · rintro ⟨e,z,l,r⟩
      exact ⟨i,z,⟨rfl,l⟩,by rw [hb i hy]; exact (diagonal_get ..).mpr ⟨e,r⟩⟩
    · rintro ⟨m,z,⟨e,l⟩,r⟩
      subst m
      rw [hb i hy,diagonal_get] at r
      exact ⟨r.1,z,l,r.2⟩) prod useArena

def sparseDiagonal (a : D n (k+1)) :
    Option {p : D n k × List (Fin n) // ∀ i, i ∉ p.2 → view a i = .cons i p.1 .nil} :=
  match a with
  | .sparseNode _ .nil true tail exceptions _ _ =>
    some ⟨(tail,exceptions),by intro i hi; simp [view,hi]⟩
  | .skip h j t => some ⟨(widen h j.val k (by omega) t, []), by intros; rfl⟩
  | .pass => some ⟨(unitD k, []), by intros; rfl⟩
  | _ => none

def sparseConstant (a : D n (k+1)) :
    Option {p : Row n k × List (Fin n) // ∀ i, i ∉ p.2 → view a i = p.1} :=
  match a with
  | .sparseNode _ row false _ exceptions _ _ =>
    some ⟨(row,exceptions),by intro i hi; simp [view,hi]⟩
  | _ => none

def composeDiagonalConstant (a b : D n (k+1)) (u : D n k) (v : Row n k)
    (xs ys : List (Fin n)) (anchor : Fin n)
    (ha : ∀ i, i ∉ xs → view a i = .cons i u .nil)
    (hb : ∀ i, i ∉ ys → view b i = v)
    (prod : (x y : D n k) → M n (Cert (op true (eval k x) (eval k y)))) (useArena : Bool := true) :
    M n (Cert (op true (eval (k+1) a) (eval (k+1) b))) := do
  let t ← joinRow (.cons anchor u .nil) (fun _ => v) prod
  composeSparse a b t.val false (zero k) (uniqueRuns ((xs ++ ys).mergeSort (fun a b => a ≤ b))) (by
    intro i hi j x y
    simp only [mem_uniqueRuns,List.mem_mergeSort] at hi
    have hx : i ∉ xs := fun h => hi (List.mem_append_left _ h)
    have hy : i ∉ ys := fun h => hi (List.mem_append_right _ h)
    simp only [defaultRow_const, t.property, ha i hx, diagonal_get]
    constructor
    · rintro ⟨_,z,⟨_,l⟩,r⟩
      exact ⟨i,z,⟨rfl,l⟩,by rwa [hb i hy]⟩
    · rintro ⟨m,z,⟨e,l⟩,r⟩
      subst m
      exact ⟨anchor,z,⟨rfl,l⟩,by rwa [hb i hy] at r⟩) prod useArena

-- A binary field has exactly two possible intermediate values. Build
-- its two output columns directly.
-- The binary product already computed both rows. Build the node directly,
-- with the same fingerprint and identity reduction as the general builder.
private def makeBinary (low high : Fin n) (two : ∀ i, i = low ∨ i = high)
    (diff : low ≠ high) (left right : Row n k) (useArena : Bool) :
    M n {t : D n (k+1) // ∀ x y,
      eval (k+1) t x y ↔ eval k
        (get (y 0) (if x 0 = low then left else right)) (Fin.tail x) (Fin.tail y)} := do
  let candidate := match left with
    | .cons _ tail .nil => some tail
    | _ => none
  if let some tail := candidate then
    if h : left = .cons low tail .nil ∧ right = .cons high tail .nil then
      let t ← liftField tail useArena
      return ⟨t.val,by
        intro x y
        rw [t.property]
        rcases two (x 0) with e|e
        · simp [e, h.1, diagonal_get, eq_comm (a := low)]
        · simp [e, Ne.symm diff, h.2, diagonal_get, eq_comm (a := high)]⟩
  let step h row := match row with
    | .nil => h * 16777619
    | _ => hashRow h row
  let tag := step (step 0 left) right
  let t ← finishNode useArena (.node tag (fun i => if i = low then left else right))
  return ⟨t.val,by rw [t.property]; intros; rfl⟩

def binaryProduct (hn : n = 2) (a b : D n (k+1))
    (prod : (x y : D n k) → M n (Cert (op true (eval k x) (eval k y)))) (useArena : Bool := true) :
    M n (Cert (op true (eval (k+1) a) (eval (k+1) b))) := do
  let low : Fin n := ⟨0,by omega⟩
  let high : Fin n := ⟨1,by omega⟩
  have two (i : Fin n) : i = low ∨ i = high := by
    have hi := i.isLt
    have h : i.val = 0 ∨ i.val = 1 := by omega
    exact h.imp Fin.ext Fin.ext
  have diff : low ≠ high := by intro e; have h := congrArg Fin.val e; contradiction
  let f : Fin n → Row n k := view a
  let g : Fin n → Row n k := view b
  let col : ∀ i j : Fin n, M n (Cert (op false
      (op true (eval k (get low (f i))) (eval k (get j (g low))))
      (op true (eval k (get high (f i))) (eval k (get j (g high)))))) := fun i j => do
    let l ← prod (get low (f i)) (get j (g low))
    let r ← prod (get high (f i)) (get j (g high))
    let t ← plus k l.val r.val
    pure (⟨t.val,by rw [t.property,l.property,r.property]⟩ :
      Cert (op false
        (op true (eval k (get low (f i))) (eval k (get j (g low))))
        (op true (eval k (get high (f i))) (eval k (get j (g high))))))
  let mk : ∀ i : Fin n, M n {row : Row n k // ∀ j x y, eval k (get j row) x y ↔
      (∃ z, eval k (get low (f i)) x z ∧ eval k (get j (g low)) z y) ∨
      (∃ z, eval k (get high (f i)) x z ∧ eval k (get j (g high)) z y)} := fun i => do
    let l ← col i low
    let r ← col i high
    let rest := if r.val = zero k then Row.nil else Row.cons high r.val .nil
    let result := if l.val = zero k then rest else Row.cons low l.val rest
    pure (⟨result,by
      intro j x y
      have h : j = low ∨ j = high := two j
      rcases h with rfl|rfl
      · have he : eval k (get low result) x y ↔ eval k l.val x y := by
          by_cases e : l.val = zero k <;> by_cases h : r.val = zero k <;> simp [result,rest,get,e,h,diff,Ne.symm diff]
        rw [he,l.property]
        simp [op]
      · have he : eval k (get high result) x y ↔ eval k r.val x y := by
          by_cases e : r.val = zero k <;> by_cases h : l.val = zero k <;>
            simp [result,rest,get,e,h,diff,Ne.symm diff]
        rw [he,r.property]
        simp [op]⟩ : {row : Row n k // ∀ j x y, eval k (get j row) x y ↔
        (∃ z, eval k (get low (f i)) x z ∧ eval k (get j (g low)) z y) ∨
        (∃ z, eval k (get high (f i)) x z ∧ eval k (get j (g high)) z y)})
  let l ← mk low
  let r ← mk high
  let t ← makeBinary low high two diff l.val r.val useArena
  return ⟨t.val,by
    funext x y; apply propext
    rw [t.property]
    have hr (i j : Fin n) (x y : Pkt k n) :
        eval k (get j (if i = low then l.val else r.val)) x y ↔
        (∃ z, eval k (get low (f i)) x z ∧ eval k (get j (g low)) z y) ∨
        (∃ z, eval k (get high (f i)) x z ∧ eval k (get j (g high)) z y) := by
      have h : i = low ∨ i = high := two i
      rcases h with rfl|rfl
      · simpa using l.property j x y
      · simpa [Ne.symm diff] using r.property j x y
    rw [hr]
    simp only [op,if_true,eval]
    constructor
    · rintro (⟨z,ha,hb⟩|⟨z,ha,hb⟩)
      · exact ⟨Fin.cons low z,by simpa [f] using ha,by simpa [g] using hb⟩
      · exact ⟨Fin.cons high z,by simpa [f] using ha,by simpa [g] using hb⟩
    · rintro ⟨z,ha,hb⟩
      have h : z 0 = low ∨ z 0 = high := two (z 0)
      rcases h with h|h
      · exact .inl ⟨Fin.tail z,by simpa [f,h] using ha,by simpa [g,h] using hb⟩
      · exact .inr ⟨Fin.tail z,by simpa [f,h] using ha,by simpa [g,h] using hb⟩⟩

def timesWithRoot : Bool → (k : Nat) → (a b : D n k) → M n (Cert (op true (eval k a) (eval k b)))
  | _, 0, .leaf a, .leaf b => pure ⟨.leaf (a && b),by funext x y; simp [op,eval]⟩
  | useArena, k+1, a, b => cached true a b (fun _ =>
    match a with
    | .sparseNode h fallback false tail exceptions find child =>
      composeSparseLeft (.sparseNode h fallback false tail exceptions find child) b fallback exceptions
        (by intro i hi; simp [view,hi]) (timesWithRoot true k) useArena
    | a =>
      if let some ⟨l,p⟩ := sharedPrefix a b then do
        let c ← timesWithRoot true l.val p.val.1 p.val.2
        let t ← rebuildPrefix l c.val useArena
        return ⟨t.val,by exact t.property.trans ((congrArg (fun r => preserve l.val r (k+1) (Nat.le_of_lt l.isLt)) c.property).trans ((preserve_op _ _ _ _ _ _).symm.trans (congrArg₂ (op _) p.property.1.symm p.property.2.symm)))⟩
      else
        if h : n = 2 then
          binaryProduct h a b (timesWithRoot true k) useArena
        else
          match sparseDiagonal a, sparseDiagonal b, sparseConstant b, (if h : 0 < n then some (⟨0,h⟩ : Fin n) else none) with
          | some u, some v, _, _ =>
            composeDiagonals a b u.val.1 v.val.1 u.val.2 v.val.2 u.property v.property (timesWithRoot true k) useArena
          | some u, none, some v, some anchor =>
            composeDiagonalConstant a b u.val.1 v.val.1 u.val.2 v.val.2 anchor u.property v.property (timesWithRoot true k) useArena
          | _, _, _, _ =>
            match strip a, strip b with
            | some u, some v => do
              let c ← timesWithRoot true k u.val v.val
              let t ← liftField c.val useArena
              return ⟨t.val,by
                rw [t.property,c.property]; funext x y
                exact propext (skip_op true a b _ _ u.property v.property x y).symm⟩
            | _, _ =>
              let f := view a
              let g := view b
              letI : DecidableEq (Row n k) := fun x y => withPtrEqDecEq x y fun _ => req inferInstance x y
              buildRows _ f (by
              intro i u e x y
              simp [op,eval,← show f = view a from rfl,e]) (fun i => do
              let t ← joinRow (f i) g (timesWithRoot true k)
              return ⟨t.val,by
                intro j x y
                rw [t.property]
                simp only [op,if_true,eval,Fin.cons_zero,Fin.tail_cons,true_and]
                constructor
                · rintro ⟨u,z,ha,hb⟩
                  exact ⟨Fin.cons u z,by simpa using ha,by simpa using hb⟩
                · rintro ⟨z,ha,hb⟩
                  exact ⟨z 0,Fin.tail z,ha,hb⟩⟩) useArena
    ) useArena
termination_by _ depth _ _ => depth
decreasing_by all_goals first | exact l.isLt | omega

def times (k : Nat) (a b : D n k) : M n (Cert (op true (eval k a) (eval k b))) :=
  timesWithRoot true k a b



private theorem trans {α : Type} {r : α → α → Prop} {x y z : α}
    (a : StarClosure r x y) (b : StarClosure r y z) : StarClosure r x z := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

def Sound (p : Policy d n) (a : D n d) :=
  ∀ x y, eval d a x y → StarClosure (Semantics p) x y
def Covers (p : Policy d n) (a : D n d) (m : Nat) :=
  ∀ x y, ReachableWithin p m x y → eval d a x y

local instance nodeBEq : BEq (D n k) := ⟨fun a b => decide (a = b)⟩

local instance nodeLawfulBEq : LawfulBEq (D n k) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

-- IDs are canonical for structurally equal nodes within one closure.
-- The counter is disjoint from every ID already present in the table.
structure NodeIDs (n k : Nat) where
  ids : Std.HashMap (D n k) Nat
  next : Nat
  bounded : ∀ (a : D n k) (i : Nat), ids[a]? = some i → i < next
  unique : ∀ (a b : D n k) (i : Nat), ids[a]? = some i → ids[b]? = some i → a = b

def NodeIDs.empty : NodeIDs n k :=
  ⟨{},0,by simp,by simp⟩

structure NodeIDInsertion (s : NodeIDs n k) (a : D n k) where
  table : NodeIDs n k
  id : Nat
  present : table.ids[a]? = some id
  keeps : ∀ (b : D n k) (i : Nat), s.ids[b]? = some i → table.ids[b]? = some i

def NodeIDs.register (s : NodeIDs n k) (a : D n k) : NodeIDInsertion s a :=
  match h : s.ids[a]? with
  | some i => ⟨s,i,h,fun _ _ h => h⟩
  | none =>
    let table : NodeIDs n k := ⟨s.ids.insert a s.next, s.next+1, by
      intro b i hb
      by_cases e : b = a
      · subst b
        simp at hb
        omega
      · have old : s.ids[b]? = some i := by
          simpa [Std.HashMap.getElem?_insert, e, Ne.symm e] using hb
        have := s.bounded b i old
        omega, by
      intro b c i hb hc
      by_cases eb : b = a <;> by_cases ec : c = a
      · exact eb.trans ec.symm
      · subst b
        simp at hb
        have old : s.ids[c]? = some i := by
          simpa [Std.HashMap.getElem?_insert, ec, Ne.symm ec] using hc
        have := s.bounded c i old
        omega
      · subst c
        simp at hc
        have old : s.ids[b]? = some i := by
          simpa [Std.HashMap.getElem?_insert, eb, Ne.symm eb] using hb
        have := s.bounded b i old
        omega
      · exact s.unique b c i
          (by simpa [Std.HashMap.getElem?_insert, eb, Ne.symm eb] using hb)
          (by simpa [Std.HashMap.getElem?_insert, ec, Ne.symm ec] using hc)⟩
    ⟨table,s.next,by simp [table],by
      intro b i hb
      have ne : b ≠ a := by
        intro e; subst b; rw [h] at hb; contradiction
      simpa [table, Std.HashMap.getElem?_insert, ne, Ne.symm ne] using hb⟩

theorem NodeIDs.same_iff (s : NodeIDs n k) (a b : D n k) (i j : Nat)
    (ha : s.ids[a]? = some i) (hb : s.ids[b]? = some j) :
    i = j ↔ a = b := by
  constructor
  · rintro rfl; exact s.unique a b i ha hb
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb

-- Reflexive repeated squaring. Every strict step includes at least one
-- more path length. Finite reachability gives a total recursion bound.
def close (p : Policy d n) : (fuel m : Nat) → (a : D n d) →
    (ids : NodeIDs n d) → (id : Nat) → ids.ids[a]? = some id →
    Fintype.card (Pkt d n) = m + fuel → Sound p a → Covers p a m →
    (∀ x y, Semantics p x y → eval d a x y) →
    (∀ x, eval d a x x) → M n (Cert (Semantics (.star p)))
  | 0,m,a,_,_,_,bound,hs,hc,_,_ => pure ⟨a,by
      funext x y; apply propext
      refine ⟨hs x y,fun h => hc x y ?_⟩
      rw [semantics_star_iff_reachableWithin,reachableWithin_iff_at_card] at h
      change ReachableWithin p (Fintype.card (Pkt d n)) x y at h
      rwa [bound] at h⟩
  | fuel+1,m,a,ids,id,ha,bound,hs,hc,hp,hr => do
    let t ← timesWithRoot false d a a
    have ht : ∀ x y, eval d t.val x y ↔ ∃ z, eval d a x z ∧ eval d a z y := by
      rw [t.property]; intros; rfl
    let inserted := ids.register t.val
    if same : id = inserted.id then
      have e : a = t.val :=
        (inserted.table.same_iff a t.val id inserted.id (inserted.keeps a id ha) inserted.present).mp same
      return ⟨a,by
        funext x y; apply propext; refine ⟨hs x y,?_⟩
        change StarClosure (Semantics p) x y → _
        intro h; induction h with
        | refl => apply hr
        | step h _ ih =>
          rw [← e] at ht
          exact (ht _ _).mpr ⟨_,hp _ _ h,ih⟩⟩
    else
      close p fuel (m+1) t.val inserted.table inserted.id inserted.present (by omega)
        (by intro x y h; obtain ⟨z,l,r⟩ := (ht x y).mp h
            exact trans (hs x z l) (hs z y r))
        (by intro x y h; apply (ht x y).mpr
            rcases (reachableWithin_succ_iff p m x y).mp h with h|⟨z,l,r⟩
            · exact ⟨y,hc x y h,hr y⟩
            · exact ⟨z,hc x z l,hp z y r⟩)
        (fun x y h => (ht x y).mpr ⟨y,hp x y h,hr y⟩)
        (fun x => (ht x x).mpr ⟨x,hr x,hr x⟩)

def star (p : Policy d n) (a : Cert (Semantics p)) : M n (Cert (Semantics (.star p))) := do
  let idn ← ident n d
  let t ← plusWithRoot false d idn.val a.val
  have ht : ∀ x y, eval d t.val x y ↔ x = y ∨ Semantics p x y := by
    rw [t.property,a.property,idn.property]; intros; rfl
  let root := NodeIDs.empty.register t.val
  close p (n^d) 0 t.val root.table root.id root.present (by simp [Pkt,Fintype.card_fun])
    (by intro x y h; rcases (ht x y).mp h with rfl|h
        · exact .refl _
        · exact .step h (.refl _))
    (fun x y h => (ht x y).mpr (.inl ((reachableWithin_zero_iff p x y).mp h).symm))
    (fun x y h => (ht x y).mpr (.inr h))
    (fun x => (ht x x).mpr (.inl rfl))

-- Atomic programs have at most one output value per input field.
def atom : (k : Nat) → (r : Fin k → Fin n → Fin n → Bool) →
    (out : Fin k → Fin n → Fin n) → (∀ i x y, r i x y = true → y = out i x) →
    M n (Cert (fun x y : Pkt k n => ∀ i, r i (x i) (y i) = true))
  | 0, _, _, _ => pure ⟨.leaf true,by funext x y; simp [eval]⟩
  | k+1, r, out, ok => do
    let t ← atom k (fun i => r i.succ) (fun i => out i.succ) (fun i => ok i.succ)
    let a ← make fun i => if r 0 i (out 0 i) then Row.cons (out 0 i) t.val .nil else .nil
    return ⟨a.val,by
      funext x y; apply propext; rw [a.property,Fin.forall_fin_succ]
      by_cases e : y 0 = out 0 (x 0)
      · simp only [e]; split <;> rename_i h <;> simp [get,t.property,h,Fin.tail]
      · have h := mt (ok 0 (x 0) (y 0)) e
        split <;> simp [get,e,h]⟩

-- This induction is a proof only. The executable compiler builds one
-- active node, then wraps it in a jump to that field.
theorem atom_prefix (k : Nat) (target : Fin k)
    (r : Fin k → Fin n → Fin n → Bool)
    (keep : ∀ i, i ≠ target → ∀ x y, r i x y = true ↔ x = y) :
    preserve (k-target.val) (fun x y : Pkt (k-target.val) n =>
      (∀ h : 0 < k-target.val, r target (x ⟨0,h⟩) (y ⟨0,h⟩) = true) ∧
      ∀ i : Fin (k-target.val), i.val ≠ 0 → x i = y i) k (by omega) =
    fun x y => ∀ i, r i (x i) (y i) = true := by
  induction k with
  | zero => exact target.elim0
  | succ k ih =>
    by_cases e : target = 0
    · subst target
      simp only [Fin.val_zero, Nat.sub_zero]
      rw [preserve,dif_pos rfl]
      funext x y; apply propext
      rw [Fin.forall_fin_succ]
      simp only [Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ,
        Nat.succ_ne_zero, ne_eq, not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
      exact and_congr (⟨fun h => h (by omega), fun h _ => h⟩)
        (forall_congr' fun i => (keep _ i.succ_ne_zero _ _).symm)
    · let j := target.pred e
      have hj : k+1-target.val = k-j.val := by
        have eq := congrArg Fin.val (Fin.succ_pred target e)
        change j.val + 1 = target.val at eq
        omega
      have h := ih j (fun i => r i.succ) (fun i hi => keep i.succ (by
        intro he; apply hi; apply Fin.succ_injective; simpa [j] using he))
      rw [preserve_step _ k (by have := target.isLt; have : target.val ≠ 0 := fun h => e (Fin.ext h); omega)]
      funext x y; apply propext
      rw [Fin.forall_fin_succ, keep 0 (Ne.symm e)]
      congr 1
      apply and_congr_right
      intro _
      change _ ↔ ∀ (i : Fin k), r i.succ (Fin.tail x i) (Fin.tail y i) = true
      rw [← congrFun (congrFun h (Fin.tail x)) (Fin.tail y)]
      have he : j.succ = target := Fin.succ_pred target e
      simp only [he]
      have sameSize := Iff.of_eq (congrArg (fun size =>
        if hs : size ≤ k then
          preserve size (fun (u v : Pkt size n) =>
            (∀ h : 0 < size, r target (u ⟨0,h⟩) (v ⟨0,h⟩) = true) ∧
            ∀ i : Fin size, i.val ≠ 0 → u i = v i) k hs (Fin.tail x) (Fin.tail y)
        else False) hj)
      simpa only [dif_pos (show k+1-target.val ≤ k by omega), dif_pos (Nat.sub_le k j.val)] using sameSize

-- A positive field test has one live input row. A negated test
-- has a diagonal default and one rejecting row.
private def testFieldNode (m : Nat) (value : Fin n) (b : Bool) :
    M n {a : D n (m+1) // ∀ i j x y,
      eval m (get j (view a i)) x y ↔
        decide (i = j ∧ decide (i = value) = b) = true ∧ x = y} := do
  let row := fun i => if decide (i = value) = b then
    Row.cons i (unitD m) .nil else .nil
  have hr i j (x y : Pkt m n) : eval m (get j (row i)) x y ↔
      decide (i = j ∧ decide (i = value) = b) = true ∧ x = y := by
    by_cases h : decide (i = value) = b
    · simp only [row,h,if_true,diagonal_get,decide_eq_true_eq,true_and,and_true]
      exact and_congr eq_comm (unit_correct x y)
    · simp [row,h,get]
  if n ≤ 3 then
    let node ← make row
    return ⟨node.val,by
      intro i j x y
      simpa [eval] using (node.property (Fin.cons i x) (Fin.cons j y)).trans (hr i j x y)⟩
  buildSparse _ .nil (!b) (unitD m) [value]
    (by
      intro i hi j x y
      rw [← hr]
      have ne : i ≠ value := by simpa using hi
      cases b <;> simp [row,ne])
    (fun i => pure ⟨row i,hr i⟩)

-- A field write uses one constant row for every input value.
private def writeFieldNode (m : Nat) (value : Fin n) :
    M n {a : D n (m+1) // ∀ i j x y,
      eval m (get j (view a i)) x y ↔ decide (j = value) = true ∧ x = y} := do
  let row := Row.cons value (unitD m) .nil
  have hr (j : Fin n) (x y : Pkt m n) :
      eval m (get j row) x y ↔ decide (j = value) = true ∧ x = y := by
    simp [row,diagonal_get]
  if n ≤ 3 then
    let node ← make (fun _ => row)
    return ⟨node.val,by
      intro i j x y
      simpa [eval] using (node.property (Fin.cons i x) (Fin.cons j y)).trans (hr j x y)⟩
  buildSparse _ row false (zero m) [] (fun _ _ => hr) (fun _ => pure ⟨row,hr⟩)

def atomAt (k : Nat) (target : Fin k) (r : Fin k → Fin n → Fin n → Bool)
    (active : (m : Nat) → M n {a : D n (m+1) //
      ∀ i j x y, eval m (get j (view a i)) x y ↔ r target i j = true ∧ x = y})
    (keep : ∀ i, i ≠ target → ∀ x y, r i x y = true ↔ x = y) :
    M n (Cert (fun x y : Pkt k n => ∀ i, r i (x i) (y i) = true)) := do
  have h : 0 < k-target.val := Nat.sub_pos_of_lt target.isLt
  let m := k-target.val-1
  have hm : m+1 = k-target.val := by dsimp [m]; omega
  let a ← active m
  let t : D n (k-target.val) := hm ▸ a.val
  let u ← intern (widen (mixHash 37 (hash t)) (k-target.val) k (Nat.sub_le ..) t)
  return ⟨u.val,by
    rw [u.property,eval_widen,← atom_prefix k target r keep]
    have transport (size : Nat) (e : m+1 = size)
        (p : eval (m+1) a.val = fun x y : Pkt (m+1) n =>
          (∀ h : 0 < m+1, r target (x ⟨0,h⟩) (y ⟨0,h⟩) = true) ∧
          ∀ i : Fin (m+1), i.val ≠ 0 → x i = y i) :
        eval size (e ▸ a.val) = fun x y : Pkt size n =>
          (∀ h : 0 < size, r target (x ⟨0,h⟩) (y ⟨0,h⟩) = true) ∧
          ∀ i : Fin size, i.val ≠ 0 → x i = y i := by cases e; exact p
    refine congrArg (fun rel => preserve (k-target.val) rel k (Nat.sub_le ..)) (transport _ hm ?_)
    funext x y; apply propext
    rw [eval,a.property]
    have tail : (∀ i : Fin (m+1), i.val ≠ 0 → x i = y i) ↔ Fin.tail x = Fin.tail y := by
      rw [funext_iff, Fin.forall_fin_succ]
      simp [Fin.tail]
    rw [tail]
    simp only [forall_const, Nat.zero_lt_succ, true_implies]
    exact and_congr ⟨fun h _ => h, fun h => h True.intro⟩ Iff.rfl⟩

abbrev testR (p : Predicate (schema d n)) (b : Bool) : R d n :=
  fun x y => p.eval x = b ∧ x = y

def combine {p q : Predicate (schema d n)} (b m : Bool)
    (a : Cert (testR p b)) (c : Cert (testR q b)) :
    M n (Cert (op m (testR p b) (testR q b))) := do
  if h : m then
    let t ← times d a.val c.val
    return ⟨t.val,by rw [t.property,a.property,c.property,h]⟩
  else
    let t ← plus d a.val c.val
    return ⟨t.val,by rw [t.property,a.property,c.property,Bool.eq_false_iff.mpr h]⟩

def guard : (p : Predicate (schema d n)) → (b : Bool) → M n (Cert (testR p b))
  | .pFalse, b => if h : b = false then
      do
        let idn ← ident n d
        return ⟨idn.val,by rw [idn.property]; funext x y; simp [testR,Predicate.eval,h]⟩
    else pure ⟨(empty n d).val,by rw [(empty n d).property]; funext x y; simp [testR,Predicate.eval,Ne.symm h]⟩
  | .pTrue, b => if h : b = true then
      do
        let idn ← ident n d
        return ⟨idn.val,by rw [idn.property]; funext x y; simp [testR,Predicate.eval,h]⟩
    else pure ⟨(empty n d).val,by rw [(empty n d).property]; funext x y; simp [testR,Predicate.eval,Ne.symm h]⟩
  | .pFieldEq ⟨f,v⟩, b => do
    let t ← atomAt (n:=n) d f (fun i x y => decide (x = y ∧ (i = f → decide (x = v) = b)))
      (fun m => by simpa using testFieldNode m v b)
      (by intro i h x y; simp [h])
    return ⟨t.val,by
      rw [t.property]; funext x y; apply propext
      simp only [decide_eq_true_eq, testR,Predicate.eval]
      constructor
      · intro h; exact ⟨(h f).2 rfl,funext fun i => (h i).1⟩
      · rintro ⟨h,rfl⟩ i; exact ⟨rfl,by rintro rfl; exact h⟩⟩
  | .pNot p, b => do
    let t ← guard p (!b)
    return ⟨t.val,by rw [t.property]; funext x y; cases b <;> simp [testR,Predicate.eval]⟩
  | .pAnd p q, b => do
    let a ← guard p b
    let c ← guard q b
    let t ← combine b b a c
    return ⟨t.val,by
      rw [t.property]; funext x y; cases b <;>
        simp [testR,op,Predicate.eval,or_and_right,and_assoc]; cases hp : p.eval x <;> simp_all⟩
  | .pOr p q, b => do
    let a ← guard p b
    let c ← guard q b
    let t ← combine b (!b) a c
    return ⟨t.val,by
      rw [t.property]; funext x y; cases b <;>
        simp [testR,op,Predicate.eval,or_and_right,and_assoc]⟩

-- Propagate only packets admitted by the prefix of p ; q*.
def reachR (p q : Policy d n) (m : Nat) : R d n :=
  fun x y => ∃ z, Semantics p x z ∧ ReachableWithin q m z y

theorem reach_succ (p q : Policy d n) (m : Nat) :
    reachR p q (m+1) = op false (reachR p q m) (op true (reachR p q m) (Semantics q)) := by
  funext x y; apply propext
  simp only [reachR,op,if_true,Bool.false_eq_true,if_false,reachableWithin_succ_iff]
  constructor
  · rintro ⟨z,h,hz|⟨w,l,r⟩⟩
    · exact .inl ⟨z,h,hz⟩
    · exact .inr ⟨w,⟨z,h,l⟩,r⟩
  · rintro (⟨z,h,hz⟩|⟨w,⟨z,h,l⟩,r⟩)
    · exact ⟨z,h,.inl hz⟩
    · exact ⟨z,h,.inr ⟨w,l,r⟩⟩

theorem stable (p q : Policy d n) (m : Nat)
    (h : reachR p q m = reachR p q (m+1)) (i : Nat) :
    reachR p q m = reachR p q (m+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,reach_succ,← ih,← reach_succ,h]

def propagate (p q : Policy d n) (b : Cert (Semantics q)) :
    (fuel m : Nat) → Cert (reachR p q m) → M n (Cert (reachR p q (m+fuel)))
  | 0,_,a => pure a
  | fuel+1,m,a => do
    let u ← times d a.val b.val
    let v ← plus d a.val u.val
    have hv : eval d v.val = reachR p q (m+1) := by
      rw [v.property,u.property,a.property,b.property,reach_succ]
    if h : a.val = v.val then
      return ⟨a.val,by
        rw [a.property]
        exact stable p q m (by rw [← a.property,h,hv]) _⟩
    else
      let t ← propagate p q b fuel (m+1) ⟨v.val,hv⟩
      return ⟨t.val,by rw [t.property,show m+1+fuel = m+(fuel+1) by omega]⟩

def seqStar (p q : Policy d n) (a : Cert (Semantics p)) (b : Cert (Semantics q)) :
    M n (Cert (Semantics (.seq p (.star q)))) := do
  if d ≤ 2 then
    let t ← propagate p q b (n^d) 0 ⟨a.val,by
      rw [a.property]; funext x y; simp [reachR,reachableWithin_zero_iff]⟩
    return ⟨t.val,by
      rw [t.property,Nat.zero_add]; funext x y; rw [Semantics]
      apply propext; apply exists_congr; intro z
      apply and_congr_right; intro _
      rw [semantics_star_iff_reachableWithin,reachableWithin_iff_at_card]
      have e : Fintype.card (Pkt d n) = n^d := by simp [Pkt,Fintype.card_fun]
      rw [← e]; rfl⟩
  else
    let c ← star q b
    let t ← times d a.val c.val
    return ⟨t.val,by rw [t.property,a.property,c.property]; rfl⟩

/-- Syntactic hits reuse a certified compilation. Hash collisions still
    go through the map's equality check. -/
def memoCompile (p : Policy d n) (run : Unit → M n (Cert (Semantics p))) :
    M n (Cert (Semantics p)) := fun s =>
  let key : Σ d, Policy d n := ⟨d,p⟩
  match s.compiled.get? key with
  | some v => (v,s)
  | none =>
    let (v,s) := run () s
    (v,{s with compiled := s.compiled.insert key v})

theorem memoCompile_hit (p : Policy d n) (s : Arena n) (v : Cert (Semantics p))
    (h : s.compiled.get? ⟨d,p⟩ = some v) (run : Unit → M n (Cert (Semantics p))) :
    memoCompile p run s = (v,s) := by simp [memoCompile,h]

-- The accumulator avoids repeated append while flattening a union spine.
def unionTerms (p : Policy d n) (rest : List (Policy d n)) : List (Policy d n) :=
  match p with
  | .union p q => unionTerms p (unionTerms q rest)
  | p => p :: rest

theorem unionTerms_sem (p : Policy d n) (rest : List (Policy d n)) (x y : Pkt d n) :
    (∃ q ∈ unionTerms p rest, Semantics q x y) ↔
      Semantics p x y ∨ ∃ q ∈ rest, Semantics q x y := by
  induction p generalizing rest <;>
    simp_all [unionTerms,Semantics,List.mem_cons,or_and_right,exists_or,or_assoc]

theorem unionTerms_size (p : Policy d n) (rest : List (Policy d n)) (q : Policy d n)
    (h : q ∈ unionTerms p rest) : sizeOf q ≤ sizeOf p ∨ q ∈ rest := by
  induction p generalizing rest <;> simp only [unionTerms] at h
  all_goals try
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl le_rfl
    · exact Or.inr h
  case union p r hp hr =>
    rcases hp _ h with h|h
    · left; simp only [NetKAT.union.sizeOf_spec]; omega
    · rcases hr _ h with h|h
      · left; simp only [NetKAT.union.sizeOf_spec]; omega
      · exact Or.inr h

def unionRel (ds : List (D n k)) : R k n :=
  fun x y => ∃ a ∈ ds, eval k a x y

def balancedUnion (ds : List (D n k)) : M n (Cert (unionRel ds)) :=
  match ds with
  | [] => pure ⟨(empty n k).val,by rw [(empty n k).property]; funext x y; simp [unionRel]⟩
  | [a] => pure ⟨a,by funext x y; simp [unionRel]⟩
  | a :: b :: rest => do
    let inputs := a :: b :: rest
    let mid := inputs.length / 2
    let left ← balancedUnion (inputs.take mid)
    let right ← balancedUnion (inputs.drop mid)
    let result ← plus k left.val right.val
    return ⟨result.val,by
      rw [result.property,left.property,right.property]
      funext x y
      have h := congrArg (fun ds => unionRel ds x y) (List.take_append_drop mid inputs)
      change (_ ∨ _) = unionRel inputs x y
      exact (show (_ ∨ _) = unionRel (inputs.take mid ++ inputs.drop mid) x y by
        simp only [unionRel,List.mem_append,or_and_right,exists_or]).trans h⟩
termination_by ds.length
decreasing_by all_goals (simp [inputs,mid] <;> omega)

-- Collect just the live input rows of a union of rejecting-default diagrams.
private def supportedRows : (ds : List (D n (k+1))) → Option
    {es : List (Fin n × D n (k+1)) // ∀ i j x y,
      (∃ a ∈ ds, eval k (get j (view a i)) x y) ↔
      ∃ a, (i,a) ∈ es ∧ eval k (get j (view a i)) x y}
  | [] => some ⟨[],by simp⟩
  | .sparseNode tag .nil false tail exceptions find child :: ds => do
    let a := D.sparseNode tag .nil false tail exceptions find child
    let rest ← supportedRows ds
    return ⟨exceptions.map (fun i => (i,a)) ++ rest.val,by
      intro i j x y
      have head : eval k (get j (view a i)) x y ↔
          ∃ t, (i,t) ∈ exceptions.map (fun i => (i,a)) ∧ eval k (get j (view t i)) x y := by
        simp only [List.mem_map, Prod.mk.injEq]
        constructor
        · intro h
          have hi : i ∈ exceptions := by
            by_contra absent
            simp [a,view,absent,get] at h
          exact ⟨a,⟨i,hi,rfl,rfl⟩,h⟩
        · rintro ⟨t,⟨v,hv,e,rfl⟩,h⟩
          exact h
      simp only [List.mem_cons,List.mem_append,or_and_right,exists_or,exists_eq_left]
      rw [← head, ← rest.property]⟩
  | _ => none

private def unionInputRows (i : Fin n) : (ds : List (D n (k+1))) →
    M n {row : Row n k // ∀ j x y, eval k (get j row) x y ↔
      ∃ a ∈ ds, eval k (get j (view a i)) x y}
  | [] => pure ⟨.nil, by simp [get]⟩
  | [a] => pure ⟨view a i, by simp⟩
  | a :: b :: ds => do
    let rest ← unionInputRows i (b :: ds)
    let t ← mergeRow (view a i) rest.val (plus k)
    return ⟨t.val,by
      intro j x y
      rw [t.property,rest.property]
      simp only [List.mem_cons,or_and_right,exists_or]
      simp⟩

private def sparseUnionMany (ds : List (D n (k+1))) : Option (M n (Cert (unionRel ds))) := do
  let rows ← supportedRows ds
  let edges := rows.val
  let buckets := outputBuckets edges
  let inputs := outputSupport (edges.map Prod.fst)
  some (do
    let node ← buildSparse (fun i j x y => ∃ a ∈ ds, eval k (get j (view a i)) x y)
      .nil false (zero k) inputs (by
        intro i absent j x y
        simp only [defaultRow_const,get,eval_zero,false_iff]
        intro yes
        obtain ⟨a,ha,_⟩ := (rows.property i j x y).mp yes
        exact absent ((mem_outputSupport ..).mpr (List.mem_map.mpr ⟨(i,a),ha,rfl⟩)))
      (fun i => do
        let row ← unionInputRows i ((buckets[i]?).getD [])
        return ⟨row.val,by
          intro j x y
          simp only [row.property,buckets,mem_outputBuckets]
          exact (rows.property i j x y).symm⟩)
    return ⟨node.val,by
      funext x y
      rw [eval,propext (node.property ..)]
      rfl⟩)

-- Each constant-write branch contributes its single continuation to one
-- output bucket. Keeping the branch guard in that continuation preserves
-- correlations with all remaining fields.
private def constantWrites : (ds : List (D n (k+1))) → Option
    {es : List (Fin n × D n k) // ∀ i j x y,
      (∃ a ∈ ds, eval k (get j (view a i)) x y) ↔
      ∃ a, (j,a) ∈ es ∧ eval k a x y}
  | [] => some ⟨[],by simp⟩
  | .sparseNode _ (.cons j tail .nil) false _ [] _ _ :: ds => do
    let rest ← constantWrites ds
    return ⟨(j,tail) :: rest.val,by
      intro i v x y
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      rw [rest.property i v x y]
      have head :
          (∃ a, (v,a) = (j,tail) ∧ eval k a x y) ↔ v = j ∧ eval k tail x y := by
        simp [Prod.mk.injEq,and_assoc]
      simp [head,view,diagonal_get]⟩
  | _ => none

private def constantWriteUnion (ds : List (D n (k+1))) : Option (M n (Cert (unionRel ds))) := do
  let writes ← constantWrites ds
  let buckets := outputBuckets writes.val
  some (do
    let result ← sparse (fun j x y => ∃ t, (j,t) ∈ writes.val ∧ eval k t x y) (fun j => do
      let t ← balancedUnion ((buckets[j]?).getD [])
      return ⟨t.val,by rw [t.property]; funext x y; simp [unionRel,buckets,mem_outputBuckets]⟩)
      (outputSupport (writes.val.map Prod.fst))
    have sound (i j : Fin n) (x y : Pkt k n) :
        eval k (get j result.val) x y ↔ ∃ a ∈ ds, eval k (get j (view a i)) x y := by
      rw [result.property,writes.property]
      simp only [mem_outputSupport]
      exact and_iff_right_of_imp (fun ⟨a,h,_⟩ => List.mem_map.mpr ⟨(j,a),h,rfl⟩)
    let node ← buildSparse (fun i j x y => ∃ a ∈ ds, eval k (get j (view a i)) x y)
      result.val false (zero k) [] (fun i _ => sound i) (fun i => pure ⟨result.val,sound i⟩)
    return ⟨node.val,by
      funext x y
      rw [eval,propext (node.property ..)]
      rfl⟩)

private def compileDiagramUnion (ds : List (D n d)) : M n (Cert (unionRel ds)) :=
  match d with
  | 2 =>
    if n ≤ 3 then balancedUnion ds
    else
      match sparseUnionMany ds with
      | some run => run
      | none =>
        match constantWriteUnion ds with
        | some run => run
        | none => balancedUnion ds
  | _ => balancedUnion ds

def compileUnionTerms (ts : List (Policy d n))
    (f : ∀ p ∈ ts, M n (Cert (Semantics p))) :
    M n {ds : List (D n d) // unionRel ds = fun x y => ∃ p ∈ ts, Semantics p x y} :=
  match ts with
  | [] => pure ⟨[],by funext x y; simp [unionRel]⟩
  | p :: ps => do
    let a ← f p (by simp)
    let rest ← compileUnionTerms ps (fun q h => f q (List.mem_cons_of_mem p h))
    return ⟨a.val :: rest.val,by
      funext x y
      have left : unionRel (a.val :: rest.val) x y ↔
          eval d a.val x y ∨ unionRel rest.val x y := by
        simp [unionRel,List.mem_cons,or_and_right,exists_or]
      rw [propext left,a.property,rest.property]
      simp [List.mem_cons,or_and_right,exists_or]⟩

-- A test followed by a write to the same field needs one active node.
private def guardedWrite (f : Fin d) (input value : Fin n) :
    M n (Cert (Semantics
      (NetKAT.seq (.test (.pFieldEq ⟨f,input⟩)) (.assign1 f value) : Policy d n))) := do
  let t ← atomAt (n:=n) d f
    (fun i x y => if i = f then decide (x = input ∧ y = value) else decide (x = y))
    (fun m => do
      let node ← make (fun i => if i = input then Row.cons value (unitD m) .nil else .nil)
      return ⟨node.val,by
        intro i j x y
        have h := node.property (Fin.cons i x) (Fin.cons j y)
        simp only [eval,Fin.cons_zero,Fin.tail_cons] at h
        rw [h]
        simp only [if_pos rfl, decide_eq_true_eq]
        by_cases e : i = input <;> by_cases w : j = value <;> simp [e,w,get]⟩)
    (by intro i h x y; simp [h])
  return ⟨t.val,by
    rw [t.property]
    funext x y
    have sem :
        Semantics (NetKAT.seq (.test (.pFieldEq ⟨f,input⟩)) (.assign1 f value) : Policy d n) x y ↔
          x f = input ∧ y = Function.update x f value := by
      constructor
      · rintro ⟨z,⟨guard,rfl⟩,write⟩
        change decide ((x f : Fin n) = input) = true at guard
        exact ⟨of_decide_eq_true guard,write⟩
      · rintro ⟨guard,write⟩
        have yes : decide ((x f : Fin n) = input) = true := decide_eq_true guard
        exact ⟨x,⟨yes,rfl⟩,write⟩
    rw [propext sem]
    apply propext
    constructor
    · intro h
      have atField := h f
      simp only [if_pos rfl, ite_true, decide_eq_true_eq] at atField
      refine ⟨atField.1, funext fun i => ?_⟩
      by_cases e : i = f
      · subst i; simpa using atField.2
      · have same := h i
        simp only [if_neg e, decide_eq_true_eq] at same
        simpa [Function.update_apply,e] using same.symm
    · rintro ⟨h,rfl⟩ i
      by_cases e : i = f
      · subst i; simp [h]
      · simp [e,Function.update_apply]⟩

private def fusedGuardedWrite (p q : Policy d n) :
    Option (M n (Cert (Semantics (.seq p q)))) :=
  match p, q with
  | .test (.pFieldEq ⟨f,input⟩), .assign1 g value =>
    let source : Fin d := f
    let destination : Fin d := g
    if h : source = destination then
      some (by
        have eq : f = g := h
        subst g
        exact guardedWrite f input value)
    else none
  | _, _ => none

-- Conjoining two negative tests on the same field preserves the packet
-- and creates a single diagonal constraint.
private def fusedNegativeTests (f : Fin d) (a b : Fin n) :
    M n (Cert (Semantics (NetKAT.seq
      (.test (.pNot (.pFieldEq ⟨f,a⟩))) (.test (.pNot (.pFieldEq ⟨f,b⟩))) : Policy d n))) := do
  let t ← atomAt (n:=n) d f
    (fun i x y => decide (x = y ∧ (i = f → x ≠ a ∧ x ≠ b)))
    (fun m => do
      let node ← make (fun i => if i ≠ a ∧ i ≠ b then Row.cons i (unitD m) .nil else .nil)
      return ⟨node.val,by
        intro i j x y
        have h := node.property (Fin.cons i x) (Fin.cons j y)
        simp only [eval,Fin.cons_zero,Fin.tail_cons] at h
        rw [h]
        by_cases e : i ≠ a ∧ i ≠ b
        · rw [if_pos e,diagonal_get,unit_correct]
          simp only [decide_eq_true_eq,eq_self,true_implies]
          exact ⟨fun ⟨h,tail⟩ => ⟨⟨h.symm,e⟩,tail⟩,
            fun ⟨⟨h,_⟩,tail⟩ => ⟨h.symm,tail⟩⟩
        · simp [e,get]⟩)
    (by intro i h x y; simp [h])
  return ⟨t.val,by
    rw [t.property]
    funext x y
    apply propext
    constructor
    · intro h
      have same : x = y := funext fun i => (of_decide_eq_true (h i)).1
      have guards := (of_decide_eq_true (h f)).2 rfl
      subst y
      refine ⟨x,⟨?_,rfl⟩,⟨?_,rfl⟩⟩
      · change (!decide ((x f : Fin n) = a)) = true
        simp [guards.1]
      · change (!decide ((x f : Fin n) = b)) = true
        simp [guards.2]
    · rintro ⟨z,⟨ha,rfl⟩,⟨hb,rfl⟩⟩ i
      change (!decide ((x f : Fin n) = a)) = true at ha
      change (!decide ((x f : Fin n) = b)) = true at hb
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact decide_eq_true ⟨rfl,fun h => h ▸ ⟨ha,hb⟩⟩⟩

private def fusedSmallSequence (p q : Policy d n) :
    Option (M n (Cert (Semantics (.seq p q)))) :=
  match p, q with
  | .test (.pNot (.pFieldEq ⟨f,a⟩)), .test (.pNot (.pFieldEq ⟨g,b⟩)) =>
    let source : Fin d := f
    let destination : Fin d := g
    if h : source = destination then
      some (by
        have eq : f = g := h
        subst g
        exact fusedNegativeTests f a b)
    else none
  | p, q => fusedGuardedWrite p q

def compile (p : Policy d n) : M n (Cert (Semantics p)) :=
  memoCompile p fun _ =>
    match p with
    | .drop => pure (empty n d)
    | .id => ident n d
    | .test p => guard p true
    | .completeTest a => do
      let t ← atom (n:=n) d (fun i x y => decide (x = a i ∧ x = y))
        (fun _ x => x) (by intro i x y h; exact (of_decide_eq_true h).2.symm)
      return ⟨t.val,by rw [t.property]; funext x y
                       simp only [Semantics,holdsComplete,decide_eq_true_eq,forall_and]
                       exact propext ⟨fun h => ⟨fun i => (h.1 i).symm,funext h.2⟩,
                         fun h => ⟨fun i => (h.1 i).symm,congrFun h.2⟩⟩⟩
    | .assign1 f v => do
      let t ← atomAt (n:=n) d f (fun i x y => decide (y = if i = f then v else x))
        (fun m => by simpa using writeFieldNode m v)
        (by intro i h x y; simp [h,eq_comm])
      return ⟨t.val,by
        rw [t.property]; funext x y
        change _ = (y = Function.update x f v)
        simp [funext_iff,Function.update_apply]⟩
    | .union p q => do
      let terms := unionTerms p (unionTerms q [])
      let ds ← compileUnionTerms terms fun term member => do
        have smaller : sizeOf term < sizeOf (NetKAT.union p q) := by
          rcases unionTerms_size p (unionTerms q []) term member with h|h
          · simp only [NetKAT.union.sizeOf_spec]; omega
          · rcases unionTerms_size q [] term h with h|h
            · simp only [NetKAT.union.sizeOf_spec]; omega
            · simp at h
        compile term
      let t ← compileDiagramUnion ds.val
      return ⟨t.val,by
        rw [t.property,ds.property]
        funext x y; apply propext
        simp [terms,unionTerms_sem,Semantics]⟩
    | .seq p (.star q) => do seqStar p q (← compile p) (← compile q)
    | .seq p q =>
      match if n = 3 then fusedSmallSequence p q else none with
      | some fused => fused
      | none => do
        let a ← compile p
        let b ← compile q
        let t ← times d a.val b.val
        return ⟨t.val,by rw [t.property,a.property,b.property]; rfl⟩
    | .star p => do star p (← compile p)

termination_by sizeOf p
decreasing_by all_goals first | exact smaller | (simp only [NetKAT.seq.sizeOf_spec,NetKAT.star.sizeOf_spec]; omega)

-- An absent output key denotes rejection, so emptiness only needs to
-- visit the output keys actually stored in each input row.
def sparseEmpty : (k : Nat) → D n k → Bool
  | 0, .leaf b => !b
  | k+1, t =>
    if t = zero (k+1) then true
    else (List.finRange n).all fun i =>
      let row := view t i
      (keys row).all fun j => sparseEmpty k (get j row)

theorem sparseEmpty_iff (t : D n k) :
    sparseEmpty k t = true ↔ eval k t = eval k (zero k) := by
  have empty (t : D n k) : eval k t = eval k (zero k) ↔ ∀ x y, ¬ eval k t x y := by
    constructor
    · intro h x y
      rw [h]
      exact eval_zero x y
    · intro h
      funext x y
      exact propext ⟨fun ht => False.elim (h x y ht), fun ht => False.elim (eval_zero x y ht)⟩
  rw [empty]
  clear empty
  induction k with
  | zero =>
    cases t with
    | leaf b => cases b <;> simp [sparseEmpty,eval]
  | succ k ih =>
    rw [sparseEmpty]
    split
    · rename_i h
      subst t
      simp
    · simp only [List.all_eq_true, List.mem_finRange, forall_const, ih]
      constructor
      · intro h x y he
        have child : eval k (get (y 0) (view t (x 0))) (Fin.tail x) (Fin.tail y) := he
        exact h (x 0) (y 0) (present child) _ _ child
      · intro h i j _ x y child
        apply h (Fin.cons i x) (Fin.cons j y)
        simpa [eval] using child

def compareDD (p q : Policy d n) : Bool :=
  let (a,s) := compile p {}
  match q with
  | .drop => sparseEmpty d a.val
  | q =>
    let (b,_) := compile q s
    same d a.val b.val

theorem compareDD_correct (p q : Policy d n) :
    compareDD p q = true ↔ ∀ x y, Semantics p x y ↔ Semantics q x y := by
  unfold compareDD
  cases compile p {} with | mk a s =>
  dsimp only
  have general (q : Policy d n) :
      (let (b,_) := compile q s; same d a.val b.val) = true ↔
        ∀ x y, Semantics p x y ↔ Semantics q x y := by
    cases compile q s with | mk b _ =>
    dsimp only
    rw [same_iff,a.property,b.property]
    simp [funext_iff]
  split
  · rw [sparseEmpty_iff,a.property]
    simp [funext_iff, Semantics]
  · exact general _

-- A symbolic packet set uses an input-independent diagram. Its first
-- coordinate is immaterial, and its second coordinate is the set member.
def SetCert (s : Pkt k n → Prop) := Cert (fun _ y => s y)

def allPackets : (k : Nat) → M n (SetCert (fun _ : Pkt k n => True))
  | 0 => pure ⟨.leaf true,by funext x y; simp [eval]⟩
  | k+1 => do
    let tail ← allPackets k
    let row ← sparse (fun _ _ _ => True) (fun _ => pure tail) (List.finRange n)
    let t ← buildSparse (fun _ _ _ _ => True) row.val false (zero k) []
      (by intro i hi j x y; simp [row.property])
      (fun _ => pure ⟨row.val,by intro j x y; simp [row.property]⟩)
    return ⟨t.val,by
      funext x y
      exact propext (t.property ..)⟩

def forwardImage {s : Pkt k n → Prop} {r : R k n}
    (a : SetCert s) (b : Cert r) : M n (SetCert (fun y => ∃ x, s x ∧ r x y)) := do
  let t ← times k a.val b.val
  return ⟨t.val,by rw [t.property,a.property,b.property]; rfl⟩

def reachSet (p q : Policy d n) (m : Nat) (y : Pkt d n) : Prop :=
  ∃ x, reachR p q m x y

theorem reachSet_step (p q : Policy d n) (m : Nat) (y : Pkt d n) :
    reachSet p q (m+1) y ↔
      reachSet p q m y ∨ ∃ z, reachSet p q m z ∧ Semantics q z y := by
  simp only [reachSet, reach_succ, op, if_true, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨x,h|⟨z,a,b⟩⟩
    · exact .inl ⟨x,h⟩
    · exact .inr ⟨z,⟨x,a⟩,b⟩
  · rintro (⟨x,h⟩|⟨z,⟨x,a⟩,b⟩)
    · exact ⟨x,.inl h⟩
    · exact ⟨x,.inr ⟨z,a,b⟩⟩

theorem reachSet_stable (p q : Policy d n) (m : Nat)
    (h : reachSet p q m = reachSet p q (m+1)) (i : Nat) :
    reachSet p q m = reachSet p q (m+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext y
    rw [← Nat.add_assoc]
    apply propext
    rw [reachSet_step, ← ih, ← reachSet_step, ← h]

-- Forward sets have input-independent semantics. Compare the output
-- support at one fixed input, using only keys present in either row.
private def sameOutputSet : (k : Nat) → Pkt k n → D n k → D n k → Bool
  | 0, _, .leaf a, .leaf b => a == b
  | k+1, x, a, b =>
    if a = b then true
    else
      let left := view a (x 0)
      let right := view b (x 0)
      (keys left ++ keys right).all fun j =>
        sameOutputSet k (Fin.tail x) (get j left) (get j right)

private theorem sameOutputSet_iff (x : Pkt k n) (a b : D n k) :
    sameOutputSet k x a b = true ↔ eval k a x = eval k b x := by
  induction k with
  | zero =>
    cases a with | leaf a =>
    cases b with | leaf b =>
    cases a <;> cases b <;> simp [sameOutputSet,eval,funext_iff]
  | succ k ih =>
    rw [sameOutputSet]
    split
    · rename_i h; subst b; simp
    · simp only [List.all_eq_true, ih]
      constructor
      · intro h
        funext y; apply propext
        rw [eval,eval]
        constructor
        · intro ha
          have equal := h (y 0) (List.mem_append_left _ (present ha))
          exact (congrFun equal (Fin.tail y)).mp ha
        · intro hb
          have equal := h (y 0) (List.mem_append_right _ (present hb))
          exact (congrFun equal (Fin.tail y)).mpr hb
      · intro h j _
        funext y
        have eq := congrFun h (Fin.cons j y)
        simpa [eval] using eq

def forwardClosure (p q : Policy d n) (b : Cert (Semantics q)) (anchor : Pkt d n) :
    (fuel m : Nat) → SetCert (reachSet p q m) → M n (SetCert (reachSet p q (m+fuel)))
  | 0, _, a => pure a
  | fuel+1, m, a => do
    let image ← forwardImage a b
    let next ← plus d a.val image.val
    have hn : eval d next.val = fun _ y => reachSet p q (m+1) y := by
      rw [next.property, a.property, image.property]
      funext x y
      exact propext (reachSet_step p q m y).symm
    if e : sameOutputSet d anchor a.val next.val = true then
      return ⟨a.val,by
        rw [a.property]
        have fixed : reachSet p q m = reachSet p q (m+1) := by
          have eq := (sameOutputSet_iff anchor a.val next.val).mp e
          exact (congrFun a.property.symm anchor).trans (eq.trans (congrFun hn anchor))
        rw [← reachSet_stable p q m fixed]⟩
    else
      let t ← forwardClosure p q b anchor fuel (m+1) ⟨next.val,hn⟩
      return ⟨t.val,by rw [t.property,show m+1+fuel = m+(fuel+1) by omega]⟩

def pointCheck (p q target : Policy d n) (anchor : Pkt d n) : M n
    {answer : Bool // answer = true ↔
      ∀ x y, ¬ Semantics (.seq (.seq p (.star q)) target) x y} := do
  let all ← allPackets d
  let ingress ← compile p
  let body ← compile q
  let suffix ← compile target
  let seed ← forwardImage all ingress
  have seedSound : eval d seed.val = fun _ y => reachSet p q 0 y := by
    rw [seed.property]
    funext x y
    simp [reachSet,reachR,reachableWithin_zero_iff]
  let reached ← forwardClosure p q body anchor (n^d) 0 ⟨seed.val,seedSound⟩
  let final ← forwardImage reached suffix
  have full z : reachSet p q (0+n^d) z ↔ ∃ x, Semantics (.seq p (.star q)) x z := by
    have e : Fintype.card (Pkt d n) = n^d := by simp [Pkt,Fintype.card_fun]
    simp only [reachSet,reachR,Semantics, Nat.zero_add, ← e]
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    change _ ↔ Semantics p x y ∧ Semantics (.star q) y z
    rw [semantics_star_iff_reachableWithin,reachableWithin_iff_at_card]
    rfl
  return ⟨sparseEmpty d final.val,by
    rw [sparseEmpty_iff,final.property]
    constructor
    · intro h x y hxy
      obtain ⟨z,hz,hy⟩ := hxy
      have yes : (∃ z, reachSet p q (0+n^d) z ∧ Semantics target z y) := ⟨z,(full z).mpr ⟨x,hz⟩,hy⟩
      exact eval_zero anchor y ((congrFun (congrFun h anchor) y).mp yes)
    · intro h
      funext x y
      apply propext
      simp only [eval_zero,iff_false]
      rintro ⟨z,hz,hy⟩
      obtain ⟨original,hp⟩ := (full z).mp hz
      exact h original y ⟨z,hp,hy⟩⟩

-- Record set membership with a single shared output packet.
def InputSetCert (marker : Pkt k n) (s : Pkt k n → Prop) :=
  Cert (fun x y => s x ∧ y = marker)

private def packetMarker : (k : Nat) → (marker : Pkt k n) →
    M n (InputSetCert marker (fun _ => True))
  | 0, marker => pure ⟨.leaf true,by
      funext x y
      have : y = marker := Subsingleton.elim _ _
      simp [eval,this]⟩
  | k+1, marker => do
    let tail ← packetMarker k (Fin.tail marker)
    let row := Row.cons (marker 0) tail.val .nil
    have sound i j (x y : Pkt k n) :
        eval k (get j (defaultRow false (zero k) row i)) x y ↔
          j = marker 0 ∧ y = Fin.tail marker := by
      by_cases h : j = marker 0
      · simp [row,get,h,tail.property]
      · simp [row,get,h]
    let t ← buildSparse (fun _ j _ y => j = marker 0 ∧ y = Fin.tail marker)
      row false (zero k) [] (fun i _ => sound i) (fun i => pure ⟨row,sound i⟩)
    return ⟨t.val,by
      funext x y
      apply propext
      rw [eval,t.property,true_and]
      constructor
      · rintro ⟨first,rest⟩
        funext i
        refine Fin.cases first (fun j => congrFun rest j) i
      · rintro rfl
        exact ⟨rfl,rfl⟩⟩

def backwardPreimage {marker : Pkt k n} {s : Pkt k n → Prop} {r : R k n}
    (a : Cert r) (b : InputSetCert marker s) :
    M n (InputSetCert marker (fun x => ∃ y, r x y ∧ s y)) := do
  let t ← times k a.val b.val
  return ⟨t.val,by
    rw [t.property,a.property,b.property]
    funext x z
    apply propext
    constructor
    · rintro ⟨y,h,hs,e⟩
      exact ⟨⟨y,h,hs⟩,e⟩
    · rintro ⟨⟨y,h,hs⟩,e⟩
      exact ⟨y,h,hs,e⟩⟩

private theorem reachableWithin_prepend_iff (q : Policy d n) (m : Nat) (x y : Pkt d n) :
    ReachableWithin q (m+1) x y ↔
      ReachableWithin q m x y ∨ ∃ z, Semantics q x z ∧ ReachableWithin q m z y := by
  induction m generalizing x y with
  | zero =>
    simp only [reachableWithin_succ_iff q 0, reachableWithin_zero_iff]
    constructor
    · rintro (h|⟨z,rfl,h⟩)
      · exact .inl h
      · exact .inr ⟨y,h,rfl⟩
    · rintro (h|⟨z,h,rfl⟩)
      · exact .inl h
      · exact .inr ⟨x,rfl,h⟩
  | succ m ih =>
    rw [reachableWithin_succ_iff q (m+1)]
    constructor
    · rintro (h|⟨z,hz,hy⟩)
      · exact .inl h
      · rcases (ih x z).mp hz with h|⟨w,hx,hw⟩
        · exact .inl (.inr ⟨z,h,hy⟩)
        · exact .inr ⟨w,hx,.inr ⟨z,hw,hy⟩⟩
    · rintro (h|⟨z,hz,hy⟩)
      · exact .inl h
      · rcases hy with h|⟨w,hw,hy⟩
        · exact .inl ((ih x y).mpr (.inr ⟨z,hz,h⟩))
        · exact .inr ⟨w,(ih x w).mpr (.inr ⟨z,hz,hw⟩),hy⟩

def preSet (q target : Policy d n) (m : Nat) (x : Pkt d n) : Prop :=
  ∃ z y, ReachableWithin q m x z ∧ Semantics target z y

theorem preSet_step (q target : Policy d n) (m : Nat) (x : Pkt d n) :
    preSet q target (m+1) x ↔
      preSet q target m x ∨ ∃ z, Semantics q x z ∧ preSet q target m z := by
  simp only [preSet, reachableWithin_prepend_iff q m]
  constructor
  · rintro ⟨z,y,h|⟨w,hx,hw⟩,hy⟩
    · exact .inl ⟨z,y,h,hy⟩
    · exact .inr ⟨w,hx,z,y,hw,hy⟩
  · rintro (⟨z,y,h,hy⟩|⟨w,hx,z,y,hw,hy⟩)
    · exact ⟨z,y,.inl h,hy⟩
    · exact ⟨z,y,.inr ⟨w,hx,hw⟩,hy⟩

theorem preSet_stable (q target : Policy d n) (m : Nat)
    (h : preSet q target m = preSet q target (m+1)) (i : Nat) :
    preSet q target m = preSet q target (m+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [← Nat.add_assoc]
    apply propext
    rw [preSet_step, ← ih, ← preSet_step, ← h]

-- On a fixed output column, equal default entries can only differ
-- at an input explicitly overridden by at least one operand.
private def inputComparisonKeys (a b : D n (k+1)) (j : Fin n) :
    {xs : List (Fin n) // ∀ i, i ∉ xs → get j (view a i) = get j (view b i)} :=
  match sparseConstant a, sparseConstant b with
  | some left, some right =>
    if h : get j left.val.1 = get j right.val.1 then
      ⟨left.val.2 ++ right.val.2,by
        intro i hi
        simp only [List.mem_append, not_or] at hi
        rw [left.property i hi.1,right.property i hi.2,h]⟩
    else all
  | _, _ => all
where
  all := ⟨List.finRange n, fun i hi => False.elim (hi (List.mem_finRange i))⟩

private def sameInputSet : (k : Nat) → Pkt k n → D n k → D n k → Bool
  | 0, _, .leaf a, .leaf b => a == b
  | k+1, marker, a, b =>
    if a = b then true
    else
      let j := marker 0
      (inputComparisonKeys a b j).val.all fun i =>
        sameInputSet k (Fin.tail marker) (get j (view a i)) (get j (view b i))

private theorem sameInputSet_iff (marker : Pkt k n) (a b : D n k) :
    sameInputSet k marker a b = true ↔
      (fun x => eval k a x marker) = (fun x => eval k b x marker) := by
  induction k with
  | zero =>
    cases a with | leaf a =>
    cases b with | leaf b =>
    cases a <;> cases b <;> simp [sameInputSet,eval,funext_iff]
  | succ k ih =>
    rw [sameInputSet]
    split
    · rename_i h; subst b; simp
    · simp only [List.all_eq_true, ih]
      constructor
      · intro h
        funext x
        rw [eval,eval]
        by_cases hi : x 0 ∈ (inputComparisonKeys a b (marker 0)).val
        · exact congrFun (h _ hi) (Fin.tail x)
        · rw [(inputComparisonKeys a b (marker 0)).property _ hi]
      · intro h i _
        funext x
        have eq := congrFun h (Fin.cons i x)
        simpa [eval] using eq

def backwardClosure (q target : Policy d n) (body : Cert (Semantics q))
    (anchor : Pkt d n) :
    (fuel m : Nat) → InputSetCert anchor (preSet q target m) →
      M n (InputSetCert anchor (preSet q target (m+fuel)))
  | 0, _, a => pure a
  | fuel+1, m, a => do
    let pre ← backwardPreimage body a
    let next ← plus d a.val pre.val
    have hn : eval d next.val = fun x y => preSet q target (m+1) x ∧ y = anchor := by
      rw [next.property, a.property, pre.property]
      funext x y
      apply propext
      by_cases h : y = anchor <;> simp [op,h,preSet_step] <;> rfl
    if e : sameInputSet d anchor a.val next.val = true then
      return ⟨a.val,by
        rw [a.property]
        have fixed : preSet q target m = preSet q target (m+1) := by
          funext x
          have eq := congrFun ((sameInputSet_iff anchor a.val next.val).mp e) x
          have left := congrFun (congrFun a.property.symm x) anchor
          have right := congrFun (congrFun hn x) anchor
          simpa using left.trans (eq.trans right)
        rw [← preSet_stable q target m fixed]⟩
    else
      let t ← backwardClosure q target body anchor fuel (m+1) ⟨next.val,hn⟩
      return ⟨t.val,by rw [t.property,show m+1+fuel = m+(fuel+1) by omega]⟩

def backwardPointCheck (p q target : Policy d n) (anchor : Pkt d n) : M n
    {answer : Bool // answer = true ↔
      ∀ x y, ¬ Semantics (.seq (.seq p (.star q)) target) x y} := do
  let marker ← packetMarker d anchor
  let ingress ← compile p
  let body ← compile q
  let suffix ← compile target
  let seed ← backwardPreimage suffix marker
  have seedSound : eval d seed.val = fun x y => preSet q target 0 x ∧ y = anchor := by
    rw [seed.property]
    funext x y
    simp [preSet,reachableWithin_zero_iff]
    intro _
    rfl
  let reached ← backwardClosure q target body anchor (n^d) 0 ⟨seed.val,seedSound⟩
  let final ← backwardPreimage ingress reached
  have full x : preSet q target (0+n^d) x ↔ ∃ z y, Semantics (.star q) x z ∧ Semantics target z y := by
    have e : Fintype.card (Pkt d n) = n^d := by simp [Pkt,Fintype.card_fun]
    simp only [preSet,Nat.zero_add, ← e,semantics_star_iff_reachableWithin,
      reachableWithin_iff_at_card]
    rfl
  return ⟨sparseEmpty d final.val,by
    rw [sparseEmpty_iff,final.property]
    constructor
    · intro h x y hxy
      obtain ⟨z,⟨w,hp,hq⟩,ht⟩ := hxy
      have yes : (∃ w, Semantics p x w ∧ preSet q target (0+n^d) w) :=
        ⟨w,hp,(full w).mpr ⟨z,y,hq,ht⟩⟩
      exact eval_zero x anchor ((congrFun (congrFun h x) anchor).mp ⟨yes,rfl⟩)
    · intro h
      funext x y
      apply propext
      simp only [eval_zero,iff_false]
      rintro ⟨⟨w,hp,hw⟩,_⟩
      obtain ⟨z,out,hq,ht⟩ := (full w).mp hw
      exact h x out ⟨z,⟨w,hp,hq⟩,ht⟩⟩

/-- Equality tests select a single value of a destination field. -/
def selectiveDestination (p : Policy d n) : Bool :=
  match p with
  | .test (.pFieldEq _) => true
  | _ => false

/-- Allow profiling the previous forward path with the same executable. -/
def checkWithDirection (backward : Bool) (p q : Policy d n) : Bool :=
  match p, q with
  | .seq (.seq ingress (.star body)) target, .drop =>
    if h : 0 < n ∧ d ≤ 2 then
      let anchor : Pkt d n := fun _ => ⟨0,h.1⟩
      if backward && selectiveDestination target then
        ((backwardPointCheck ingress body target anchor) {}).1.val
      else ((pointCheck ingress body target anchor) {}).1.val
    else FieldDD.certified p q || compareDD p q
  | p, q => FieldDD.certified p q || compareDD p q

theorem checkWithDirection_correct (backward : Bool) (p q : Policy d n) :
    checkWithDirection backward p q = true ↔ ∀ x y, Semantics p x y ↔ Semantics q x y := by
  unfold checkWithDirection
  split
  · split
    · split
      · rw [((backwardPointCheck _ _ _ _) {}).1.property]
        simp [Semantics]
      · rw [((pointCheck _ _ _ _) {}).1.property]
        simp [Semantics]
    · rw [Bool.or_eq_true,compareDD_correct]
      exact or_iff_right_of_imp (FieldDD.certified_sound _ _)
  · rw [Bool.or_eq_true,compareDD_correct]
    exact or_iff_right_of_imp (FieldDD.certified_sound _ _)

-- In a two-field routing query, the non-switch field is never written.
-- Record an optional equality constraint on it on each projected edge.
private abbrev RouteState (n : Nat) := Fin n × Option (Fin n)
private abbrev RouteAdj (n : Nat) := Std.HashMap (Fin n) (List (RouteState n))

private structure RouteGraph (n : Nat) where
  outgoing : RouteAdj n := {}
  incoming : RouteAdj n := {}

private def routeGraph (field : Fin d) (source : Option (Fin n))
    (guardValue : Option (Fin n)) : Policy d n → RouteGraph n → Option (RouteGraph n)
  | .drop, graph => some graph
  | .union p q, graph => do
    let graph ← routeGraph field source guardValue p graph
    routeGraph field source guardValue q graph
  | .seq (.test (.pFieldEq guard)) rest, graph =>
    let tested : Fin d := guard.field
    let value : Fin n := guard.value
    if tested = field then
      if source.isNone then routeGraph field (some value) guardValue rest graph else none
    else
      match guardValue with
      | none => routeGraph field source (some value) rest graph
      | some previous =>
        if value = previous then routeGraph field source guardValue rest graph else some graph
  | .assign1 written value, graph => do
    let written : Fin d := written
    let destination : Fin n := value
    let origin ← source
    if written = field then
      some {
        outgoing := graph.outgoing.insert origin
          ((destination, guardValue) :: graph.outgoing[origin]?.getD [])
        incoming := graph.incoming.insert destination
          ((origin, guardValue) :: graph.incoming[destination]?.getD [])
      }
    else none
  | _, _ => none

-- Both searches start with an unconstrained class. Traversing a rule
-- intersects the current class constraint with that rule's guard.
private def routeProbe (edges : RouteAdj n) (seed : Fin n) : Nat := Id.run do
  let budget := 256
  let initial : RouteState n := (seed, none)
  let mut cost := 0
  let mut queue := #[initial]
  let mut visited : Std.HashSet (RouteState n) := ({} : Std.HashSet (RouteState n)).insert initial
  for cursor in [:budget] do
    let some (vertex, current) := queue[cursor]? | break
    cost := cost + 1
    if cost ≥ budget then return budget
    for (neighbor, required) in edges[vertex]?.getD [] do
      cost := cost + 1
      if cost ≥ budget then return budget
      if let (some actual, some expected) := (current, required) then
        if actual != expected then continue
      let next := (neighbor, current.or required)
      if !visited.contains next then
        visited := visited.insert next
        queue := queue.push next
  return cost

/-- Select the cheaper guard-aware probe, with forward as the tie-break.
The probes estimate cost independently from the two endpoints. -/
def preferBackward (p q : Policy d n) : Bool :=
  match p, q with
  | .seq (.seq (.test (.pFieldEq src)) (.star body)) (.test (.pFieldEq dst)), .drop =>
    let field : Fin d := src.field
    if 0 < n ∧ d ≤ 2 ∧ field = (dst.field : Fin d) then
      match routeGraph field none none body {} with
      | some graph =>
        routeProbe graph.incoming dst.value < routeProbe graph.outgoing src.value
      | none => false
    else false
  | _, _ => false

def check (p q : Policy d n) : Bool := checkWithDirection (preferBackward p q) p q

theorem check_correct (p q : Policy d n) :
    check p q = true ↔ ∀ x y, Semantics p x y ↔ Semantics q x y :=
  checkWithDirection_correct (preferBackward p q) p q

end DyNetKAT.NetKAT.SPP
