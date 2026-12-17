import NetKATLean.Full.TerminalSnapshot
import NetKATLean.Full.RegionSearch

namespace DyNetKAT.NetKAT.Full

open KATLean KATLean.Native
open FieldDD (Pkt)
open RegionSearch (combine eval_combine)

attribute [local irreducible] RegionSearch.decode silentRelations

variable {d n : Nat}
local instance : DecidableEq (Pkt d n) := (FieldDD.schema d n).packetEq
local instance : DecidableEq (FieldDD.schema d n).Packet := (FieldDD.schema d n).packetEq
local instance : Fintype (FieldDD.schema d n).Packet := inferInstanceAs (Fintype (Pkt d n))

private abbrev Ctrl (d n : Nat) := Control (FieldDD.schema d n)
private abbrev Key (d n : Nat) := Finset (Ctrl d n) × Finset (Ctrl d n)
private abbrev Label (d n : Nat) := Sum (Ctrl d n) (Ctrl d n)
private abbrev Diagram (d n : Nat) := SPP.D n d
private abbrev RelStore (d n : Nat) := RegionSearch.Store (Ctrl d n) d n
private abbrev Obligations (d n : Nat) := RegionSearch.Store (Key d n) d n

private def tag (k : Key d n) : Label d n → Key d n
  | .inl c => (insert c k.1,k.2)
  | .inr c => (k.1,insert c k.2)

private def whole : Diagram d n := (SPP.allPackets d {}).1.val

private theorem eval_whole (x y : Pkt d n) : SPP.eval d whole x y :=
  (congrFun (congrFun (SPP.allPackets d (n := n) {}).1.property x) y).mpr trivial

private def regions : List (Label d n × Diagram d n) → Diagram d n → Key d n →
    Obligations d n
  | [], r, key => [(key,r)]
  | (label,t) :: rest, r, key =>
    let matching := combine false r t
    let other := combine true r t
    let yes := if SPP.sparseEmpty d matching then [] else regions rest matching (tag key label)
    let no := if SPP.sparseEmpty d other then [] else regions rest other key
    yes ++ no

private noncomputable def chooseKey (x y : Pkt d n) :
    List (Label d n × Diagram d n) → Key d n → Key d n
  | [], key => key
  | (label,t) :: rest, key =>
    @ite _ (SPP.eval d t x y) (Classical.propDecidable _)
      (chooseKey x y rest (tag key label)) (chooseKey x y rest key)

private theorem mem_regions (x y : Pkt d n) (es : List (Label d n × Diagram d n))
    (r : Diagram d n) (start key : Key d n) :
    (key,y) ∈ RegionSearch.decode x (regions es r start) ↔
      SPP.eval d r x y ∧ key = chooseKey x y es start := by
  classical
  induction es generalizing r start with
  | nil =>
    simp [regions, RegionSearch.mem_decode, chooseKey, and_comm]
  | cons entry rest ih =>
    obtain ⟨label,t⟩ := entry
    rw [regions, RegionSearch.decode_append, Finset.mem_union]
    have cut (r : Diagram d n) (k : Key d n) :
        (key,y) ∈ RegionSearch.decode x (if SPP.sparseEmpty d r then [] else regions rest r k) ↔
          SPP.eval d r x y ∧ key = chooseKey x y rest k := by
      split
      · rename_i h
        have no := (SPP.sparseEmpty_eq_true _).mp h x y
        simp [RegionSearch.mem_decode,no]
      · exact ih r k
    rw [cut, cut, eval_combine, eval_combine]
    by_cases h : SPP.eval d t x y <;> simp [chooseKey,h]

private theorem mem_chooseKey (x y : Pkt d n) (es : List (Label d n × Diagram d n))
    (key : Key d n) (c : Ctrl d n) :
    (c ∈ (chooseKey x y es key).1 ↔
      c ∈ key.1 ∨ ∃ t, (Sum.inl c,t) ∈ es ∧ SPP.eval d t x y) ∧
    (c ∈ (chooseKey x y es key).2 ↔
      c ∈ key.2 ∨ ∃ t, (Sum.inr c,t) ∈ es ∧ SPP.eval d t x y) := by
  classical
  induction es generalizing key with
  | nil => simp [chooseKey]
  | cons entry rest ih =>
    obtain ⟨label,t⟩ := entry
    change (_ ∈ (if SPP.eval d t x y then chooseKey x y rest (tag key label)
        else chooseKey x y rest key).1 ↔ _) ∧
      (_ ∈ (if SPP.eval d t x y then chooseKey x y rest (tag key label)
        else chooseKey x y rest key).2 ↔ _)
    by_cases h : SPP.eval d t x y
    · simp only [if_pos h, (ih _).1, (ih _).2, List.mem_cons, Prod.mk.injEq, or_and_right,
        exists_or]
      cases label <;> simp [tag, Finset.mem_insert,h] <;> tauto
    · simp only [if_neg h, (ih _).1, (ih _).2, List.mem_cons, Prod.mk.injEq, or_and_right,
        exists_or]
      simp [h, and_assoc]

private def rawDupRelations (xs : RelStore d n) : RelStore d n :=
  xs.flatMap fun (c,t) => (controlEdges c).filterMap fun (op,next) =>
    match op with
    | .dup => some (next,t)
    | _ => none

private def dupRelations (xs : RelStore d n) : RelStore d n :=
  groupRelations (rawDupRelations xs)

private theorem mem_dupRelations (e : Ctrl d n) (cs : Finset (Ctrl d n))
    (hcs : cs ⊆ support e) (x y : Pkt d n) (c : Ctrl d n) :
    (∃ t, (c,t) ∈ dupRelations (silentRelations e cs) ∧ SPP.eval d t x y) ↔
      (c,y) ∈ advance e (cs.image (·, x)) y := by
  change _ ↔ (c,y) ∈ move (closeSilent e (cs.image (·, x))) (some y)
  rw [← RegionSearch.mem_decode, dupRelations, decode_groupRelations, RegionSearch.mem_decode,
    move_eq_dupFilter, Finset.mem_filter]
  constructor
  · rintro ⟨t,h,ev⟩
    obtain ⟨⟨r,u⟩,hm,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨op,next⟩,ho,he⟩ := List.mem_filterMap.mp h
    have hd : op = .dup ∧ next = c ∧ u = t := by
      cases op <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at he
      exact ⟨rfl,he⟩
    obtain ⟨hop,hn,hu⟩ := hd
    subst op; subst next; subst u
    refine ⟨Finset.mem_biUnion.mpr ⟨(r,y), (silentRelations_correct e cs hcs x y r).mp
      ⟨t,hm,ev⟩,?_⟩,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨(.dup,c),ho,rfl⟩)
  · rintro ⟨h,_⟩
    obtain ⟨⟨r,z⟩,hm,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨op,next⟩,ho,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp h)
    have hd : op = .dup ∧ next = c ∧ z = y := by
      cases op <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at he
      exact ⟨rfl,he⟩
    obtain ⟨hop,hn,hz⟩ := hd
    subst op; subst next; subst z
    obtain ⟨t,ht,ev⟩ := (silentRelations_correct e cs hcs x y r).mpr hm
    exact ⟨t,List.mem_flatMap.mpr ⟨(r,t),ht,List.mem_filterMap.mpr ⟨(.dup,c),ho,rfl⟩⟩,ev⟩

private def partitionTransitions (left right : RelStore d n) : Obligations d n :=
  regions ((left.map fun (c,t) => (Sum.inl c,t)) ++
    (right.map fun (c,t) => (Sum.inr c,t))) whole (∅,∅)

private def transitions (p q : Ctrl d n) (key : Key d n) : Obligations d n :=
  partitionTransitions (dupRelations (silentRelations p key.1))
    (dupRelations (silentRelations q key.2))

private def nextKey (p q : Ctrl d n) (key : Key d n) (x y : Pkt d n) : Key d n :=
  ((advance p (key.1.image (·,x)) y).image Prod.fst,
   (advance q (key.2.image (·,x)) y).image Prod.fst)

private theorem advance_packet (e : Ctrl d n) (cs : Finset (Ctrl d n)) (x y : Pkt d n)
    (c : Ctrl d n) (z : Pkt d n) (h : (c,z) ∈ advance e (cs.image (·,x)) y) : z = y := by
  unfold advance at h
  rw [move_eq_dupFilter] at h
  exact (Finset.mem_filter.mp h).2

private theorem mem_advance_image (e : Ctrl d n) (cs : Finset (Ctrl d n))
    (x y : Pkt d n) (c : Ctrl d n) :
    c ∈ (advance e (cs.image (·,x)) y).image Prod.fst ↔
      (c,y) ∈ advance e (cs.image (·,x)) y := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨r,z⟩,hm,he⟩
    change r = c at he
    have eq := advance_packet e cs x y r z hm
    subst r; subst z
    exact hm
  · intro h; exact ⟨(c,y),h,rfl⟩

private theorem advance_is_image (e : Ctrl d n) (cs : Finset (Ctrl d n)) (x y : Pkt d n) :
    ((advance e (cs.image (·,x)) y).image Prod.fst).image (·, y) =
      advance e (cs.image (·,x)) y := by
  ext ⟨c,z⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r,hr,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (mem_advance_image e cs x y _).mp hr
  · intro h
    have eq := advance_packet e cs x y c z h
    subst z
    exact ⟨c,(mem_advance_image e cs x y c).mpr h,rfl⟩

private theorem transitions_correct (p q : Ctrl d n) (key k : Key d n)
    (hp : key.1 ⊆ support p) (hq : key.2 ⊆ support q) (x y : Pkt d n) :
    (k,y) ∈ RegionSearch.decode x (transitions p q key) ↔ k = nextKey p q key x y := by
  unfold transitions partitionTransitions
  rw [mem_regions]
  simp only [eval_whole, true_and]
  let es : List (Label d n × Diagram d n) :=
    ((dupRelations (silentRelations p key.1)).map fun (c,t) => (Sum.inl c,t)) ++
    ((dupRelations (silentRelations q key.2)).map fun (c,t) => (Sum.inr c,t))
  change k = chooseKey x y es (∅,∅) ↔ k = nextKey p q key x y
  suffices eq : chooseKey x y es (∅,∅) = nextKey p q key x y by rw [eq]
  apply Prod.ext
  · ext c
    change c ∈ (chooseKey x y es (∅,∅)).1 ↔ c ∈ (advance p (key.1.image (·,x)) y).image Prod.fst
    rw [(mem_chooseKey x y es (∅,∅) c).1, mem_advance_image, ← mem_dupRelations p _ hp]
    simp [es, List.mem_map, List.mem_append]
  · ext c
    change c ∈ (chooseKey x y es (∅,∅)).2 ↔ c ∈ (advance q (key.2.image (·,x)) y).image Prod.fst
    rw [(mem_chooseKey x y es (∅,∅) c).2, mem_advance_image, ← mem_dupRelations q _ hq]
    simp [es, List.mem_map, List.mem_append]

private def acceptingRelation (xs : RelStore d n) : Diagram d n :=
  RegionSearch.union (xs.filter (fun (c,_) => (nullable c).eval atom) |>.map Prod.snd)

private def endings (e : Ctrl d n) (cs : Finset (Ctrl d n)) : Diagram d n :=
  acceptingRelation (silentRelations e cs)

private theorem endings_correct (e : Ctrl d n) (cs : Finset (Ctrl d n))
    (hc : cs ⊆ support e) (x y : Pkt d n) :
    SPP.eval d (endings e cs) x y ↔ y ∈ outputs e (cs.image (·,x)) := by
  rw [endings, acceptingRelation, RegionSearch.eval_union]
  constructor
  · rintro ⟨t,ht,ev⟩
    obtain ⟨⟨c,u⟩,hu,he⟩ := List.mem_map.mp ht
    change u = t at he
    subst u
    obtain ⟨hm,ok⟩ := List.mem_filter.mp hu
    exact Finset.mem_image.mpr ⟨(c,y),Finset.mem_filter.mpr
      ⟨(silentRelations_correct e cs hc x y c).mp ⟨t,hm,ev⟩,ok⟩,rfl⟩
  · intro hy
    obtain ⟨⟨c,z⟩,hz,he⟩ := Finset.mem_image.mp hy
    change z = y at he
    subst z
    obtain ⟨hm,ok⟩ := Finset.mem_filter.mp hz
    obtain ⟨t,ht,ev⟩ := (silentRelations_correct e cs hc x y c).mpr hm
    exact ⟨t,List.mem_map.mpr ⟨(c,t),List.mem_filter.mpr ⟨ht,ok⟩,rfl⟩,ev⟩

private def agreesAt (anchor : Pkt d n) (seed a b : Diagram d n) : Bool :=
  let r := (SPP.diagonalRegion d anchor seed {}).1.val
  SPP.same d (RegionSearch.image r a) (RegionSearch.image r b)

private theorem agreesAt_correct (anchor : Pkt d n) (seed a b : Diagram d n) :
    agreesAt anchor seed a b = true ↔
      ∀ x y, SPP.eval d seed anchor x → (SPP.eval d a x y ↔ SPP.eval d b x y) := by
  have diag := (SPP.diagonalRegion d anchor seed {}).1.property
  have restrict (t : Diagram d n) (x y : Pkt d n) :
      SPP.eval d (RegionSearch.image (SPP.diagonalRegion d anchor seed {}).1.val t) x y ↔
      SPP.eval d seed anchor x ∧ SPP.eval d t x y := by
    rw [RegionSearch.eval_image, diag]
    constructor
    · rintro ⟨z, ⟨rfl,hr⟩, ht⟩; exact ⟨hr,ht⟩
    · rintro ⟨hr,ht⟩; exact ⟨x,⟨rfl,hr⟩,ht⟩
  rw [agreesAt, SPP.same_iff]
  constructor
  · intro h x y seedHas
    have eq := congrFun (congrFun h x) y
    simpa only [restrict,seedHas,true_and] using Iff.of_eq eq
  · intro h
    funext x y
    apply propext
    rw [restrict, restrict]
    exact and_congr_right (h x y)

private abbrev Point (d n : Nat) := Key d n × Pkt d n

private def bound (p q : Ctrl d n) : Nat :=
  2 ^ ((support p).card + (support q).card) * n ^ d + 1

private def starts (p q : Ctrl d n) : Obligations d n := [(({p},{q}),whole)]

private def search (p q : Ctrl d n) : Obligations d n :=
  RegionSearch.explore (transitions p q) (bound p q) (starts p q) (starts p q)

private structure Plan (d n : Nat) where
  next : Obligations d n
  left : Diagram d n
  right : Diagram d n

private def buildPlan (p q : Ctrl d n) (key : Key d n) : Plan d n :=
  let left := silentRelations p key.1
  let right := silentRelations q key.2
  ⟨partitionTransitions (dupRelations left) (dupRelations right),
    acceptingRelation left, acceptingRelation right⟩

private def preparePlan (p q : Ctrl d n) : {f : Key d n → Plan d n // f = buildPlan p q} :=
  let left := prepareSilentRelations p
  let right := prepareSilentRelations q
  ⟨fun key =>
    let l := left.val key.1
    let r := right.val key.2
    ⟨partitionTransitions (dupRelations l) (dupRelations r),
      acceptingRelation l, acceptingRelation r⟩,
    by rw [left.property, right.property]; rfl⟩

private def cachedSearch (p q : Ctrl d n) (build : Key d n → Plan d n) :
    Obligations d n × RegionSearch.Cache build :=
  RegionSearch.exploreCached build Plan.next (bound p q) (starts p q) (starts p q) []

private theorem cachedSearch_eq (p q : Ctrl d n) :
    (cachedSearch p q (buildPlan p q)).1 = search p q := by
  rw [cachedSearch, RegionSearch.exploreCached_eq]
  rfl

private def checkPlan (p q : Ctrl d n) (anchor : Pkt d n) (build : Key d n → Plan d n) : Bool :=
  let (seen,cache) := cachedSearch p q build
  seen.all fun (key,seed) =>
    let plan := (RegionSearch.fetch build key cache).1.val
    agreesAt anchor seed plan.left plan.right

private def regionControlCheck (p q : Ctrl d n) (anchor : Pkt d n) : Bool :=
  checkPlan p q anchor (preparePlan p q).val

private theorem regionControlCheck_eq (p q : Ctrl d n) (anchor : Pkt d n) :
    regionControlCheck p q anchor =
      (search p q).all fun (key,seed) => agreesAt anchor seed (endings p key.1) (endings q key.2) := by
  rw [regionControlCheck, (preparePlan p q).property]
  let cached := cachedSearch p q (buildPlan p q)
  change cached.1.all _ = _
  rw [show cached.1 = search p q from cachedSearch_eq p q]
  apply congrArg (fun predicate => (search p q).all predicate)
  funext entry
  obtain ⟨key, seed⟩ := entry
  change agreesAt anchor seed
    (RegionSearch.fetch (buildPlan p q) key cached.2).1.val.left
    (RegionSearch.fetch (buildPlan p q) key cached.2).1.val.right = _
  rw [(RegionSearch.fetch (buildPlan p q) key cached.2).1.property]
  rfl

private theorem regionObligations_correct (p q : Ctrl d n) (anchor : Pkt d n) (xs : Obligations d n) :
    (xs.all fun (key,seed) => agreesAt anchor seed (endings p key.1) (endings q key.2)) = true ↔
      ∀ key x, (key,x) ∈ RegionSearch.decode anchor xs →
        ∀ y, SPP.eval d (endings p key.1) x y ↔ SPP.eval d (endings q key.2) x y := by
  rw [List.all_eq_true]
  constructor
  · intro h key x hm y
    obtain ⟨t,ht,ev⟩ := (RegionSearch.mem_decode anchor xs key x).mp hm
    exact (agreesAt_correct anchor t (endings p key.1) (endings q key.2)).mp
      (h (key,t) ht) x y ev
  · rintro h ⟨key,t⟩ ht
    apply (agreesAt_correct anchor t (endings p key.1) (endings q key.2)).mpr
    intro x y ev
    exact h key x ((RegionSearch.mem_decode anchor xs key x).mpr ⟨t,ht,ev⟩) y

private def allowed (p q : Ctrl d n) : Finset (Point d n) :=
  ((support p).powerset ×ˢ (support q).powerset) ×ˢ Finset.univ

private theorem mem_allowed (p q : Ctrl d n) (key : Key d n) (x : Pkt d n) :
    (key,x) ∈ allowed p q ↔ key.1 ⊆ support p ∧ key.2 ⊆ support q := by
  simp [allowed]

private noncomputable def expand (p q : Ctrl d n) (S : Finset (Point d n)) : Finset (Point d n) :=
  S ∪ S.biUnion fun (key,x) => RegionSearch.decode x (transitions p q key)

private theorem image_supported {e : Ctrl d n} {cs : Finset (Ctrl d n)}
    (h : cs ⊆ support e) (x : Pkt d n) : cs.image (·, x) ⊆ carrier e := by
  intro c hc
  unfold carrier
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_product.mpr ⟨h ha, Finset.mem_univ _⟩

private theorem next_supported {e : Ctrl d n} {cs : Finset (Ctrl d n)}
    (h : cs ⊆ support e) (x y : Pkt d n) :
    (advance e (cs.image (·,x)) y).image Prod.fst ⊆ support e := by
  intro c hc
  have step := (mem_advance_image e cs x y c).mp hc
  have valid : (c,y) ∈ carrier e :=
    move_supported (closeSilent_supported (image_supported h x)) (some y) step
  exact (Finset.mem_product.mp valid).1

private theorem expand_supported (p q : Ctrl d n) {S : Finset (Point d n)}
    (h : S ⊆ allowed p q) : expand p q S ⊆ allowed p q := by
  rintro ⟨key,y⟩ hm
  unfold expand at hm
  rcases Finset.mem_union.mp hm with old | fresh
  · exact h old
  · obtain ⟨⟨parent,x⟩,hs,step⟩ := Finset.mem_biUnion.mp fresh
    obtain ⟨hp,hq⟩ := (mem_allowed p q parent x).mp (h hs)
    obtain rfl := (transitions_correct p q parent key hp hq x y).mp step
    exact (mem_allowed p q _ y).mpr ⟨next_supported hp x y,next_supported hq x y⟩

private theorem mem_starts (p q : Ctrl d n) (anchor x : Pkt d n) (key : Key d n) :
    (key,x) ∈ RegionSearch.decode anchor (starts p q) ↔ key = ({p},{q}) := by
  simp [starts, RegionSearch.mem_decode, eval_whole]

private theorem starts_supported (p q : Ctrl d n) (anchor : Pkt d n) :
    RegionSearch.decode anchor (starts p q) ⊆ allowed p q := by
  rintro ⟨key,x⟩ h
  obtain rfl := (mem_starts p q anchor x key).mp h
  exact (mem_allowed p q ({p},{q}) x).mpr
    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩

private theorem decode_search (p q : Ctrl d n) (anchor : Pkt d n) :
    RegionSearch.decode anchor (search p q) =
      saturate (expand p q) (bound p q) (RegionSearch.decode anchor (starts p q)) := by
  rw [search, RegionSearch.decode_explore]
  exact frontierSaturate_eq (fun (key,x) => RegionSearch.decode x (transitions p q key))
    (bound p q) _ _ Finset.Subset.rfl
    (fun _ hm hn => (hn hm).elim)

attribute [local irreducible] search

private theorem search_supported (p q : Ctrl d n) (anchor : Pkt d n) :
    RegionSearch.decode anchor (search p q) ⊆ allowed p q := by
  rw [decode_search]
  exact saturate_invariant (expand p q) (· ⊆ allowed p q)
    (fun _ => expand_supported p q) _ _ (starts_supported p q anchor)

private theorem search_closed (p q : Ctrl d n) (anchor : Pkt d n) :
    expand p q (RegionSearch.decode anchor (search p q)) = RegionSearch.decode anchor (search p q) := by
  rw [decode_search]
  apply saturate_closed _ (allowed p q) (fun _ => Finset.subset_union_left)
    (fun _ => expand_supported p q) _ _ (starts_supported p q anchor)
  have size : (Finset.univ : Finset (Pkt d n)).card = n ^ d := by
    change Fintype.card (Fin d → Fin n) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [allowed, Finset.card_product, Finset.card_powerset, bound, pow_add, size]
  omega

private theorem starts_in_search (p q : Ctrl d n) (anchor x : Pkt d n) :
    (({p},{q}),x) ∈ RegionSearch.decode anchor (search p q) := by
  rw [decode_search]
  exact subset_saturate _ (fun _ => Finset.subset_union_left) _ _
    ((mem_starts p q anchor x ({p},{q})).mpr rfl)

private theorem next_in_search (p q : Ctrl d n) (anchor x y : Pkt d n) (key : Key d n)
    (h : (key,x) ∈ RegionSearch.decode anchor (search p q)) :
    (nextKey p q key x y,y) ∈ RegionSearch.decode anchor (search p q) := by
  obtain ⟨hp,hq⟩ := (mem_allowed p q key x).mp (search_supported p q anchor h)
  rw [← search_closed p q anchor]
  unfold expand
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨(key,x),h,(transitions_correct p q key _ hp hq x y).mpr rfl⟩)

private def language (key : Finset (Ctrl d n)) (x : Pkt d n) (s : List (Pkt d n)) (y : Pkt d n) :
    Prop := StateLanguage (schema := FieldDD.schema d n) (key.image (·,x)) s y

private theorem language_next (p q : Ctrl d n) (key : Key d n)
    (hp : key.1 ⊆ support p) (hq : key.2 ⊆ support q) (x a : Pkt d n)
    (s : List (Pkt d n)) (y : Pkt d n) :
    (language (nextKey p q key x a).1 a s y ↔ language key.1 x (a :: s) y) ∧
    (language (nextKey p q key x a).2 a s y ↔ language key.2 x (a :: s) y) := by
  constructor
  · unfold language nextKey
    rw [advance_is_image]
    exact advance_language (image_supported hp x) a s y
  · unfold language nextKey
    rw [advance_is_image]
    exact advance_language (image_supported hq x) a s y

private theorem language_end (p : Ctrl d n) (key : Finset (Ctrl d n))
    (hp : key ⊆ support p) (x y : Pkt d n) :
    SPP.eval d (endings p key) x y ↔ language key x [] y :=
  (endings_correct p key hp x y).trans (mem_outputs (image_supported hp x) y)

private theorem language_start (p : Ctrl d n) (x y : Pkt d n) (s : List (Pkt d n)) :
    language {p} x s y ↔ Recognizes (p,x) s y := by
  rw [language, Finset.image_singleton, StateLanguage]
  simp

private theorem regionControlCheck_correct (p q : Ctrl d n) (anchor : Pkt d n) :
    regionControlCheck p q anchor = true ↔
      ∀ x s y, Recognizes (p,x) s y ↔ Recognizes (q,x) s y := by
  rw [regionControlCheck_eq, regionObligations_correct]
  constructor
  · intro h x s y
    have run (key : Key d n) (x : Pkt d n) (hm : (key,x) ∈ RegionSearch.decode anchor (search p q)) :
        language key.1 x s y ↔ language key.2 x s y := by
      induction s generalizing key x with
      | nil =>
        obtain ⟨hp,hq⟩ := (mem_allowed p q key x).mp (search_supported p q anchor hm)
        rw [← language_end p _ hp, ← language_end q _ hq]
        exact h key x hm y
      | cons a rest ih =>
        obtain ⟨hp,hq⟩ := (mem_allowed p q key x).mp (search_supported p q anchor hm)
        obtain ⟨lp,lq⟩ := language_next p q key hp hq x a rest y
        exact lp.symm.trans ((ih _ _ (next_in_search p q anchor x a key hm)).trans lq)
    exact (language_start p x y s).symm.trans
      ((run ({p},{q}) x (starts_in_search p q anchor x)).trans (language_start q x y s))
  · intro h
    have inv : ∀ key x, (key,x) ∈ RegionSearch.decode anchor (search p q) →
        ∀ s y, language key.1 x s y ↔ language key.2 x s y := by
      rw [decode_search]
      have both := saturate_invariant (expand p q)
        (fun S => S ⊆ allowed p q ∧ ∀ key x, (key,x) ∈ S →
          ∀ s y, language key.1 x s y ↔ language key.2 x s y)
        (by
          intro S hs
          refine ⟨expand_supported p q hs.1, ?_⟩
          intro key y hm s z
          rcases Finset.mem_union.mp hm with old | new
          · exact hs.2 key y old s z
          · obtain ⟨⟨parent,x⟩,parentMem,he⟩ := Finset.mem_biUnion.mp new
            obtain ⟨hp,hq⟩ := (mem_allowed p q parent x).mp (hs.1 parentMem)
            have stateEq := (transitions_correct p q parent key hp hq x y).mp he
            subst key
            obtain ⟨lp,lq⟩ := language_next p q parent hp hq x y s z
            exact lp.trans ((hs.2 parent x parentMem (y :: s) z).trans lq.symm))
        (bound p q) (RegionSearch.decode anchor (starts p q))
        (by
          refine ⟨starts_supported p q anchor, ?_⟩
          intro key x hm s y
          obtain rfl := (mem_starts p q anchor x key).mp hm
          simpa only [language_start] using h x s y)
      exact both.2
    intro key x hm y
    obtain ⟨hp,hq⟩ := (mem_allowed p q key x).mp (search_supported p q anchor hm)
    rw [language_end p _ hp, language_end q _ hq]
    exact inv key x hm [] y

/-- Full NetKAT equivalence with SPP regions for the initial packets, snapshot
partitions, and the packet sets already visited at each control pair. -/
def regionCheck (p q : SPPProgram d n) : Bool :=
  match terminalSnapshotCheck p q with
  | some result => result.val
  | none =>
    if h : 0 < n then regionControlCheck (control p) (control q) (fun _ => ⟨0,h⟩)
    else if hd : d = 0 then
      regionControlCheck (control p) (control q) (fun i => Fin.elim0 (hd ▸ i))
    else true

theorem regionCheck_eq_check (p q : SPPProgram d n) : regionCheck p q = check p q := by
  have agree (anchor : Pkt d n) : regionControlCheck (control p) (control q) anchor = check p q := by
    apply Bool.eq_iff_iff.mpr
    rw [regionControlCheck_correct, check_correct, denote_eq_iff_emits]
    simp only [recognizes_control]
  unfold regionCheck
  split
  · rename_i result _
    exact result.property
  · split
    · exact agree _
    · rename_i hn
      split
      · exact agree _
      · rename_i hd
        symm
        rw [check_correct, denote_eq_iff_emits]
        intro x
        have empty : n = 0 := Nat.eq_zero_of_not_pos hn
        have impossible : Fin 0 := empty ▸ x ⟨0,Nat.pos_of_ne_zero hd⟩
        exact impossible.elim0

theorem regionCheck_correct (p q : SPPProgram d n) :
    regionCheck p q = true ↔ denote p = denote q := by
  rw [regionCheck_eq_check, check_correct]

end DyNetKAT.NetKAT.Full
