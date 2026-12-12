import StacKATLean.PushPop.ZipAutomaton

namespace StacKATLean.PushPop

variable {Q Symbol : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Symbol]

namespace ZipAutomaton

/-- The left witness ends at the current left component, so following
the zipper outwards prepends values in reverse traversal order. -/
private def LeftPath (A : TraceNFA (TraceOp Symbol) Q) : Option Q → List Symbol → Prop
  | none, as => as = []
  | some p, as => ∃ i ∈ A.start, A.toTraceGraph.Path i (as.reverse.map TraceOp.pop) p

private def RightPath (A : TraceNFA (TraceOp Symbol) Q) : Option Q → List Symbol → Prop
  | none, bs => bs = []
  | some q, bs => ∃ f ∈ A.accept, A.toTraceGraph.Path q (bs.map TraceOp.push) f

omit [DecidableEq Symbol] in
private theorem left_cons (A : TraceNFA (TraceOp Symbol) Q) {p q : Q} {a : Symbol}
    {as : List Symbol} (old : LeftPath A (some p) as) (edge : (p,.pop a,q) ∈ A.labeled) :
    LeftPath A (some q) (a :: as) := by
  obtain ⟨i,hi,path⟩ := old
  exact ⟨i,hi,by simpa using path.append (TraceGraph.once edge)⟩

omit [DecidableEq Symbol] in
private theorem right_cons (A : TraceNFA (TraceOp Symbol) Q) {p q : Q} {a : Symbol}
    {bs : List Symbol} (old : RightPath A (some q) bs) (edge : (p,.push a,q) ∈ A.labeled) :
    RightPath A (some p) (a :: bs) := by
  obtain ⟨f,hf,path⟩ := old
  exact ⟨f,hf,.letter edge path⟩

omit [DecidableEq Symbol] in
private theorem left_silent (A : TraceNFA (TraceOp Symbol) Q) {p q : Q} {as : List Symbol}
    (old : LeftPath A (some p) as) (edge : (p,q) ∈ A.epsilon) : LeftPath A (some q) as := by
  obtain ⟨i,hi,path⟩ := old
  exact ⟨i,hi,by simpa using path.append (TraceGraph.skip edge)⟩

omit [DecidableEq Symbol] in
private theorem right_silent (A : TraceNFA (TraceOp Symbol) Q) {p q : Q} {bs : List Symbol}
    (old : RightPath A (some q) bs) (edge : (p,q) ∈ A.epsilon) : RightPath A (some p) bs := by
  obtain ⟨f,hf,path⟩ := old
  exact ⟨f,hf,.silent edge path⟩

/-- Decompose an accepting zipped suffix into its two original paths. -/
private theorem unzip_path (A : TraceNFA (TraceOp Symbol) Q) {s : ZipState Q} {z : ZipWord Symbol}
    (path : (zipAutomaton A).toTraceGraph.Path s z (none,none)) :
    ∃ as bs, LeftPath A s.1 as ∧ RightPath A s.2 bs ∧ zipHalves as bs = z := by
  generalize eq : ((none,none) : ZipState Q) = target at path
  induction path with
  | nil p =>
    subst p
    exact ⟨[],[],rfl,rfl,rfl⟩
  | @silent p q r w edge _ ih =>
    obtain ⟨as,bs,left,right,shape⟩ := ih eq
    cases (mem_epsilon A p q).mp edge with
    | start s initial =>
      have empty : as = [] := left
      subst as
      exact ⟨[],bs,⟨_,initial,.nil _⟩,right,shape⟩
    | finish s final =>
      have empty : bs = [] := right
      subst bs
      exact ⟨as,[],left,⟨_,final,.nil _⟩,shape⟩
    | backward s h => exact ⟨as,bs,left_silent A left h,right,shape⟩
    | forward s h => exact ⟨as,bs,left,right_silent A right h,shape⟩
  | @letter p q r a w edge _ ih =>
    obtain ⟨as,bs,left,right,shape⟩ := ih eq
    cases (mem_labeled A p a q).mp edge with
    | @pair _ _ _ _ a b pop push =>
      exact ⟨a :: as,b :: bs,left_cons A left pop,right_cons A right push,
        congrArg (ZipLetter.paired a b :: ·) shape⟩
    | @pop _ _ a pop =>
      have empty : bs = [] := right
      subst bs
      exact ⟨a :: as,[],left_cons A left pop,rfl,by simpa using congrArg (ZipLetter.popOnly a :: ·) shape⟩
    | @push _ _ a push =>
      have empty : as = [] := left
      subst as
      exact ⟨[],a :: bs,rfl,right_cons A right push,by simpa using congrArg (ZipLetter.pushOnly a :: ·) shape⟩

private theorem epsilon_left (A : TraceNFA (TraceOp Symbol) Q) {p q : Q}
    (path : A.toTraceGraph.Path p [] q) (s : Option Q) :
    (zipAutomaton A).toTraceGraph.Path (some q,s) [] (some p,s) := by
  generalize eq : ([] : Word Symbol) = w at path
  induction path with
  | nil => exact .nil _
  | silent edge _ ih =>
    exact (ih eq).append (TraceGraph.skip ((mem_epsilon A _ _).mpr (.backward s edge)))
  | letter => contradiction

private theorem epsilon_right (A : TraceNFA (TraceOp Symbol) Q) {p q : Q}
    (path : A.toTraceGraph.Path p [] q) (s : Option Q) :
    (zipAutomaton A).toTraceGraph.Path (s,some p) [] (s,some q) := by
  generalize eq : ([] : Word Symbol) = w at path
  induction path with
  | nil => exact .nil _
  | silent edge _ ih => exact .silent ((mem_epsilon A _ _).mpr (.forward s edge)) (ih eq)
  | letter => contradiction

private theorem done_left (A : TraceNFA (TraceOp Symbol) Q) {p : Option Q}
    (left : LeftPath A p []) (s : Option Q) :
    (zipAutomaton A).toTraceGraph.Path (p,s) [] (none,s) := by
  cases p with
  | none => exact .nil _
  | some p =>
    obtain ⟨i,hi,path⟩ := left
    exact (epsilon_left A path s).append (TraceGraph.skip ((mem_epsilon A _ _).mpr (.start s hi)))

private theorem done_right (A : TraceNFA (TraceOp Symbol) Q) {q : Option Q}
    (right : RightPath A q []) (s : Option Q) :
    (zipAutomaton A).toTraceGraph.Path (s,q) [] (s,none) := by
  cases q with
  | none => exact .nil _
  | some q =>
    obtain ⟨f,hf,path⟩ := right
    exact (epsilon_right A path s).append (TraceGraph.skip ((mem_epsilon A _ _).mpr (.finish s hf)))

omit [DecidableEq Symbol] in
private theorem peel_left (A : TraceNFA (TraceOp Symbol) Q) {p : Option Q} {a : Symbol}
    {as : List Symbol} (left : LeftPath A p (a :: as)) :
    ∃ q r s : Q, p = some s ∧ A.toTraceGraph.Path r [] s ∧
      (q,.pop a,r) ∈ A.labeled ∧ LeftPath A (some q) as := by
  cases p with
  | none => contradiction
  | some p =>
    obtain ⟨i,hi,path⟩ := left
    have splitWord : A.toTraceGraph.Path i (as.reverse.map TraceOp.pop ++ [.pop a]) p := by
      simpa using path
    obtain ⟨m,first,last⟩ := splitWord.split
    obtain ⟨q,r,before,edge,after⟩ := last.singleton
    exact ⟨q,r,p,rfl,after,edge,i,hi,by simpa using first.append before⟩

omit [DecidableEq Symbol] in
private theorem peel_right (A : TraceNFA (TraceOp Symbol) Q) {p : Option Q} {a : Symbol}
    {bs : List Symbol} (right : RightPath A p (a :: bs)) :
    ∃ q r s : Q, p = some s ∧ A.toTraceGraph.Path s [] q ∧
      (q,.push a,r) ∈ A.labeled ∧ RightPath A (some r) bs := by
  cases p with
  | none => contradiction
  | some p =>
    obtain ⟨f,hf,path⟩ := right
    have splitWord : A.toTraceGraph.Path p ([.push a] ++ bs.map TraceOp.push) f := path
    obtain ⟨m,first,last⟩ := splitWord.split
    obtain ⟨q,r,before,edge,after⟩ := first.singleton
    exact ⟨q,r,p,rfl,before,edge,f,hf,after.append last⟩

private theorem zip_right_after_done (A : TraceNFA (TraceOp Symbol) Q) (bs : List Symbol)
    {q : Option Q} (right : RightPath A q bs) :
    (zipAutomaton A).toTraceGraph.Path (none,q) (zipHalves [] bs) (none,none) := by
  induction bs generalizing q with
  | nil => exact done_right A right none
  | cons b bs ih =>
    obtain ⟨j,k,s,rfl,before,edge,rest⟩ := peel_right A right
    exact (epsilon_right A before none).append
      (.letter ((mem_labeled A _ _ _).mpr (.push edge)) (ih rest))

/-- Interleave the two traversals, retaining all original silent steps. -/
private theorem zip_paths (A : TraceNFA (TraceOp Symbol) Q) (as bs : List Symbol)
    {p q : Option Q} (left : LeftPath A p as) (right : RightPath A q bs) :
    (zipAutomaton A).toTraceGraph.Path (p,q) (zipHalves as bs) (none,none) := by
  induction as generalizing p q bs with
  | nil => exact (done_left A left q).append (zip_right_after_done A bs right)
  | cons a as ih =>
    obtain ⟨i,j,s,rfl,after,pop,leftRest⟩ := peel_left A left
    cases bs with
    | nil =>
      have advance := (done_right A right (some s)).append (epsilon_left A after none)
      have next := ih [] (q := none) leftRest (rfl : RightPath A none [])
      rw [zipHalves_nil_right]
      exact advance.append (.letter ((mem_labeled A _ _ _).mpr (.pop pop))
        (zipHalves_nil_right as ▸ next))
    | cons b bs =>
      obtain ⟨k,l,t,rfl,before,push,rightRest⟩ := peel_right A right
      have advance := (epsilon_left A after (some t)).append (epsilon_right A before (some j))
      exact advance.append (.letter ((mem_labeled A _ _ _).mpr (.pair pop push))
        (ih bs leftRest rightRest))

end ZipAutomaton

/-- StacKAT Lemma 3.5, with arbitrary finite epsilon paths on both sides. -/
theorem zipAutomaton_correct (A : TraceNFA (TraceOp Symbol) Q) :
    (zipAutomaton A).language = zipLanguage A.language := by
  apply Language.ext
  intro z
  constructor
  · intro mem
    obtain ⟨s,hs,t,ht,path⟩ := (TraceNFA.mem_language _).mp mem
    obtain ⟨q,rfl⟩ := (ZipAutomaton.mem_start A s).mp hs
    obtain rfl := (ZipAutomaton.mem_accept A t).mp ht
    obtain ⟨as,bs,⟨i,hi,left⟩,⟨f,hf,right⟩,shape⟩ := ZipAutomaton.unzip_path A path
    refine ⟨_, A.mem_language.mpr ⟨i,hi,f,hf,left.append right⟩, ?_⟩
    rw [zipWord_blocks, List.reverse_reverse, shape]
  · rintro ⟨w,mem,zip⟩
    obtain ⟨ps,qs,rfl,rfl⟩ := zipWord_eq_some_iff.mp zip
    obtain ⟨i,hi,f,hf,path⟩ := A.mem_language.mp mem
    obtain ⟨q,left,right⟩ := path.split
    exact (TraceNFA.mem_language _).mpr ⟨_,(ZipAutomaton.mem_start A _).mpr ⟨q,rfl⟩,
      _,(ZipAutomaton.mem_accept A _).mpr rfl,
      ZipAutomaton.zip_paths A ps.reverse qs ⟨i,hi,by simpa using left⟩ ⟨f,hf,right⟩⟩

theorem lemma_3_5 (A : TraceNFA (TraceOp Symbol) Q) :
    (zipAutomaton A).language = zipLanguage A.language := zipAutomaton_correct A

def zippedCanonicalAutomaton (A : TraceNFA (TraceOp Symbol) Q) :
    TraceNFA (ZipLetter Symbol) (ZipState (Q × Phase)) :=
  zipAutomaton (canonicalFilterAutomaton A)

theorem zippedCanonicalAutomaton_correct (A : TraceNFA (TraceOp Symbol) Q) :
    (zippedCanonicalAutomaton A).language = zipLanguage (filterLanguage (pushpop A.language)) := by
  rw [zippedCanonicalAutomaton, zipAutomaton_correct, canonicalFilterAutomaton_correct]
  rfl

theorem compileNFA_zippedCanonical_correct (p : Program Symbol) :
    (zippedCanonicalAutomaton (compileNFA p)).language = zipLanguage (pushpop (traceLanguage p)) := by
  rw [zippedCanonicalAutomaton_correct, compileNFA_correct, lemma_3_2]

end StacKATLean.PushPop
