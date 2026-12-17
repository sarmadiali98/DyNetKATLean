import NetKATLean.Full.Automaton
import NetKATLean.Core.SPPRegions

namespace DyNetKAT.NetKAT.Full.RegionSearch

open KATLean.Native
open FieldDD (Pkt)

variable {Key : Type} [DecidableEq Key] {d n : Nat}

abbrev Store (Key : Type) (d n : Nat) := List (Key × SPP.D n d)

def combine (subtract : Bool) (a b : SPP.D n d) : SPP.D n d :=
  (SPP.regionCombine subtract d a b {}).1.val

theorem eval_combine (subtract : Bool) (a b : SPP.D n d) (x y : Pkt d n) :
    SPP.eval d (combine subtract a b) x y ↔
      SPP.eval d a x y ∧ (if subtract then ¬ SPP.eval d b x y else SPP.eval d b x y) :=
  SPP.regionCombine_correct subtract a b x y

def union (ts : List (SPP.D n d)) : SPP.D n d :=
  (SPP.balancedUnion ts {}).1.val

theorem eval_union (ts : List (SPP.D n d)) (x y : Pkt d n) :
    SPP.eval d (union ts) x y ↔ ∃ t ∈ ts, SPP.eval d t x y := by
  rw [union, (SPP.balancedUnion ts {}).1.property]
  rfl

def image (a b : SPP.D n d) : SPP.D n d :=
  (SPP.times d a b {}).1.val

theorem eval_image (a b : SPP.D n d) (x y : Pkt d n) :
    SPP.eval d (image a b) x y ↔ ∃ z, SPP.eval d a x z ∧ SPP.eval d b z y := by
  rw [image, (SPP.times d a b {}).1.property]
  rfl

noncomputable def decode (anchor : Pkt d n) (xs : Store Key d n) :
    Finset (Key × Pkt d n) := by
  classical
  exact xs.toFinset.biUnion fun (c,t) =>
    (Finset.univ.filter fun y => SPP.eval d t anchor y).image (c, ·)

theorem mem_decode (anchor : Pkt d n) (xs : Store Key d n) (c : Key) (y : Pkt d n) :
    (c,y) ∈ decode anchor xs ↔ ∃ t, (c,t) ∈ xs ∧ SPP.eval d t anchor y := by
  classical
  unfold decode
  simp only [Finset.mem_biUnion, List.mem_toFinset, Prod.exists, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨k,t,h,z,ev,rfl,rfl⟩
    exact ⟨t,h,ev⟩
  · rintro ⟨t,h,ev⟩
    exact ⟨c,t,h,y,ev,rfl,rfl⟩

def step (transitions : Key → Store Key d n) (xs : Store Key d n) : Store Key d n :=
  xs.flatMap fun (key,t) => (transitions key).map fun (next,r) => (next, image t r)

theorem decode_step (transitions : Key → Store Key d n) (anchor : Pkt d n)
    (xs : Store Key d n) (key : Key) (y : Pkt d n) :
    (key,y) ∈ decode anchor (step transitions xs) ↔
      ∃ parent x, (parent,x) ∈ decode anchor xs ∧ (key,y) ∈ decode x (transitions parent) := by
  rw [mem_decode]
  constructor
  · rintro ⟨t,h,ev⟩
    obtain ⟨⟨parent,seed⟩, hm, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨next,r⟩, hn, he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨x,hx,hy⟩ := (eval_image ..).mp ev
    exact ⟨parent,x,(mem_decode ..).mpr ⟨seed,hm,hx⟩,(mem_decode ..).mpr ⟨r,hn,hy⟩⟩
  · rintro ⟨parent,x,hx,hy⟩
    obtain ⟨seed,hs,ex⟩ := (mem_decode ..).mp hx
    obtain ⟨r,hr,ey⟩ := (mem_decode ..).mp hy
    exact ⟨image seed r,List.mem_flatMap.mpr ⟨(parent,seed),hs,
      List.mem_map.mpr ⟨(key,r),hr,rfl⟩⟩,(eval_image ..).mpr ⟨x,ex,ey⟩⟩

def atKey (xs : Store Key d n) (key : Key) : SPP.D n d :=
  union ((xs.filter fun entry => decide (entry.1 = key)).map Prod.snd)

theorem eval_atKey (anchor : Pkt d n) (xs : Store Key d n) (key : Key) (y : Pkt d n) :
    SPP.eval d (atKey xs key) anchor y ↔ (key,y) ∈ decode anchor xs := by
  rw [mem_decode, atKey, eval_union]
  constructor
  · rintro ⟨t,ht,ev⟩
    obtain ⟨⟨c,r⟩,hm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hm,he⟩ := List.mem_filter.mp hm
    exact ⟨r,(of_decide_eq_true he) ▸ hm,ev⟩
  · rintro ⟨t,ht,ev⟩
    exact ⟨t,List.mem_map.mpr ⟨(key,t),by simp [ht],rfl⟩,ev⟩

def novelty (seen xs : Store Key d n) : Store Key d n :=
  xs.filterMap fun (key,t) =>
    let r := combine true t (atKey seen key)
    if SPP.sparseEmpty d r then none else some (key,r)

theorem decode_novelty (anchor : Pkt d n) (seen xs : Store Key d n) :
    decode anchor (novelty seen xs) = decode anchor xs \ decode anchor seen := by
  ext ⟨key,y⟩
  rw [Finset.mem_sdiff, mem_decode, mem_decode (xs := xs)]
  constructor
  · rintro ⟨t,ht,ev⟩
    obtain ⟨⟨c,s⟩,hm,h⟩ := List.mem_filterMap.mp ht
    by_cases empty : SPP.sparseEmpty d (combine true s (atKey seen c)) = true
    · simp [empty] at h
    · simp only [empty, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [eval_combine] at ev
      exact ⟨⟨s,hm,ev.1⟩,fun hs => ev.2 ((eval_atKey ..).mpr hs)⟩
  · rintro ⟨⟨t,hm,ev⟩,hn⟩
    have h : SPP.eval d (combine true t (atKey seen key)) anchor y :=
      (eval_combine ..).mpr ⟨ev,fun hs => hn ((eval_atKey ..).mp hs)⟩
    have nonempty : SPP.sparseEmpty d (combine true t (atKey seen key)) ≠ true :=
      fun he => (SPP.sparseEmpty_eq_true _).mp he _ _ h
    exact ⟨_,List.mem_filterMap.mpr ⟨(key,t),hm,by simp [nonempty]⟩,h⟩

theorem decode_append (anchor : Pkt d n) (xs ys : Store Key d n) :
    decode anchor (xs ++ ys) = decode anchor xs ∪ decode anchor ys := by
  ext ⟨key,y⟩
  simp only [mem_decode, Finset.mem_union, List.mem_append, or_and_right, exists_or]

def exploreGrouped (transitions : Key → Store Key d n)
    (group : Store Key d n → Store Key d n) : Nat → Store Key d n → Store Key d n →
    Store Key d n
  | 0, seen, _ => seen
  | fuel+1, seen, frontier =>
    let fresh := novelty seen (group (step transitions frontier))
    if fresh.isEmpty then seen else exploreGrouped transitions group fuel (seen ++ fresh) fresh

theorem decode_exploreGrouped (transitions : Key → Store Key d n) (anchor : Pkt d n)
    (group : Store Key d n → Store Key d n) (hgroup : ∀ xs, decode anchor (group xs) = decode anchor xs)
    (fuel : Nat) (seen frontier : Store Key d n) :
    decode anchor (exploreGrouped transitions group fuel seen frontier) =
      frontierSaturate (fun (key,x) => decode x (transitions key)) fuel
        (decode anchor seen) (decode anchor frontier) := by
  induction fuel generalizing seen frontier with
  | zero => rfl
  | succ fuel ih =>
    let fresh := novelty seen (group (step transitions frontier))
    have freshEq : decode anchor fresh =
        (decode anchor frontier).biUnion (fun (key,x) => decode x (transitions key)) \
          decode anchor seen := by
      rw [show fresh = novelty seen (group (step transitions frontier)) from rfl, decode_novelty, hgroup]
      congr 1
      ext ⟨key,y⟩
      rw [decode_step, Finset.mem_biUnion]
      simp [Prod.exists]
    change decode anchor (if fresh.isEmpty then seen else
      exploreGrouped transitions group fuel (seen ++ fresh) fresh) =
      frontierSaturate (fun (key,x) => decode x (transitions key)) (fuel+1)
        (decode anchor seen) (decode anchor frontier)
    rw [frontierSaturate, ← freshEq]
    by_cases done : fresh.isEmpty = true
    · simp only [done, if_true]
      have nil : fresh = [] := List.isEmpty_iff.mp done
      have empty : decode anchor fresh = ∅ := by rw [nil]; ext ⟨k,y⟩; simp [mem_decode]
      rw [if_pos empty]
    · rw [if_neg done, ih, decode_append]
      split
      · rename_i empty
        rw [empty, Finset.union_empty]
        induction fuel with
        | zero => rfl
        | succ i _ => simp [frontierSaturate]
      · rfl

def explore (transitions : Key → Store Key d n) :
    Nat → Store Key d n → Store Key d n → Store Key d n :=
  exploreGrouped transitions id

theorem decode_explore (transitions : Key → Store Key d n) (anchor : Pkt d n)
    (fuel : Nat) (seen frontier : Store Key d n) :
    decode anchor (explore transitions fuel seen frontier) =
      frontierSaturate (fun (key,x) => decode x (transitions key)) fuel
        (decode anchor seen) (decode anchor frontier) :=
  decode_exploreGrouped transitions anchor id (fun _ => rfl) fuel seen frontier

/-- Cache entries carry their defining equation. The cache can only return
the value computed for the requested residual key. -/
abbrev Cache {Value : Type} (build : Key → Value) :=
  List ((key : Key) × {v : Value // v = build key})

def findCached {Value : Type} {build : Key → Value} (key : Key) :
    Cache build → Option {v : Value // v = build key}
  | [] => none
  | ⟨found,value⟩ :: rest =>
    if eq : found = key then some (eq ▸ value) else findCached key rest

def fetch {Value : Type} (build : Key → Value) (key : Key) (cache : Cache build) :
    {v : Value // v = build key} × Cache build :=
  match findCached key cache with
  | some hit => (hit,cache)
  | none =>
      let value : {v : Value // v = build key} := ⟨build key,rfl⟩
      (value,⟨key,value⟩ :: cache)

private def cachedStep {Value : Type} (build : Key → Value)
    (edges : Value → Store Key d n) :
    Store Key d n → Cache build → Store Key d n × Cache build
  | [], cache => ([],cache)
  | (key,r) :: rest, cache =>
      let (value,cache) := fetch build key cache
      let next := (edges value.val).map fun (target,t) => (target,image r t)
      let (others,cache) := cachedStep build edges rest cache
      (next ++ others,cache)

private theorem cachedStep_eq {Value : Type} (build : Key → Value)
    (edges : Value → Store Key d n) (xs : Store Key d n) (cache : Cache build) :
    (cachedStep build edges xs cache).1 = step (fun key => edges (build key)) xs := by
  induction xs generalizing cache with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key,r⟩ := entry
    change ((edges (fetch build key cache).1.val).map fun (target,t) => (target,image r t)) ++
      (cachedStep build edges rest (fetch build key cache).2).1 = _
    rw [(fetch build key cache).1.property, ih]
    rfl

def exploreCached {Value : Type} (build : Key → Value) (edges : Value → Store Key d n) :
    Nat → Store Key d n → Store Key d n → Cache build → Store Key d n × Cache build
  | 0, seen, _, cache => (seen,cache)
  | fuel+1, seen, frontier, cache =>
    let (next,cache) := cachedStep build edges frontier cache
    let fresh := novelty seen next
    if fresh.isEmpty then (seen,cache) else exploreCached build edges fuel (seen ++ fresh) fresh cache

theorem exploreCached_eq {Value : Type} (build : Key → Value) (edges : Value → Store Key d n)
    (fuel : Nat) (seen frontier : Store Key d n) (cache : Cache build) :
    (exploreCached build edges fuel seen frontier cache).1 =
      explore (fun key => edges (build key)) fuel seen frontier := by
  induction fuel generalizing seen frontier cache with
  | zero => rfl
  | succ fuel ih =>
    simp only [exploreCached, explore, exploreGrouped, id_eq, cachedStep_eq]
    split
    · rfl
    · exact ih _ _ _

end DyNetKAT.NetKAT.Full.RegionSearch
