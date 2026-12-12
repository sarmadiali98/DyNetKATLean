import StacKATLean.PushPop.ExactStack
import StacKATLean.PushPop.PopPushAutomaton

/-! StacKAT §3.4, Lemmas 3.9–3.11 and Theorem 3.7. -/

namespace StacKATLean.PushPop

open DyNetKAT.NetKAT

variable {Symbol : Type} {schema : PacketSchema}

/-- The paper's canonical language, prior to changing the alphabet by zipping. -/
def canonicalLanguage (L : Language (TraceOp Symbol)) : Language (TraceOp Symbol) :=
  poppush (filterLanguage (pushpop L))

theorem canonicalLanguage_filtered (L : Language (TraceOp Symbol)) :
    canonicalLanguage L ≤ PopPushWords :=
  poppush_subset_popPushWords (fun _ h => h.2)

theorem canonicalLanguage_poppush_closed (L : Language (TraceOp Symbol)) :
    poppush (canonicalLanguage L) = canonicalLanguage L :=
  poppush_idem _

theorem lemma_3_9 (L : Language (TraceOp Symbol)) :
    languageSem (schema := schema) L = languageSem (canonicalLanguage L) := by
  rw [canonicalLanguage, languageSem_poppush, languageSem_filter_pushpop]

theorem lemma_3_10 (L : Language (TraceOp Symbol)) :
    languageSem (schema := schema) (canonicalLanguage L) = exactStateSem (canonicalLanguage L) :=
  languageSem_eq_exactStateSem _ (canonicalLanguage_filtered L) (canonicalLanguage_poppush_closed L)

theorem languageSem_eq_iff_canonical (header : schema.Packet) (L M : Language (TraceOp Symbol)) :
    languageSem (schema := schema) L = languageSem M ↔ canonicalLanguage L = canonicalLanguage M := by
  rw [lemma_3_9 L, lemma_3_9 M, lemma_3_10 L, lemma_3_10 M, exactStateSem_eq_iff header,
    lemma_3_11 _ _ (canonicalLanguage_filtered L) (canonicalLanguage_filtered M)]

/-- The paper uses the unique empty header. More generally, an actual
header is needed to observe stack behavior in the lifted relation. -/
theorem theorem_3_7 [Nonempty schema.Packet] (e f : Program Symbol) :
    denote (embedPushPop (schema := schema) e) = denote (embedPushPop f) ↔
      canonicalLanguage (traceLanguage e) = canonicalLanguage (traceLanguage f) := by
  obtain ⟨header⟩ := ‹Nonempty schema.Packet›
  rw [lemma_3_8 e, lemma_3_8 f, languageSem_eq_iff_canonical header]

/-- A packet with no fields models the paper's empty header. -/
def emptyHeaderSchema : PacketSchema := PacketSchema.ofFields Empty (fun _ => Unit)

def emptyHeader : emptyHeaderSchema.Packet := fun f => nomatch f

instance : Nonempty emptyHeaderSchema.Packet := ⟨emptyHeader⟩

theorem emptyHeader_unique (h : emptyHeaderSchema.Packet) : h = emptyHeader := by
  funext f
  exact nomatch f

theorem exactStateSem_emptyHeader (L : Language (TraceOp Symbol)) (s t : List Symbol) :
    (exactStateSem L).holds (emptyHeader,s) (emptyHeader,t) ↔ (exactStackSem L).holds s t :=
  ⟨And.right, fun h => ⟨rfl,h⟩⟩

theorem theorem_3_7_empty_header (e f : Program Symbol) :
    denote (embedPushPop (schema := emptyHeaderSchema) e) = denote (embedPushPop f) ↔
      canonicalLanguage (traceLanguage e) = canonicalLanguage (traceLanguage f) :=
  theorem_3_7 e f

/-- On inhabited schemas, changing the headers does not change pure
program equivalence. In particular, we can use the paper's empty header. -/
theorem equivalence_iff_empty_header [Nonempty schema.Packet] (e f : Program Symbol) :
    Equivalent (embedPushPop (schema := schema) e) (embedPushPop f) ↔
      Equivalent (embedPushPop (schema := emptyHeaderSchema) e) (embedPushPop f) :=
  (theorem_3_7 (schema := schema) e f).trans (theorem_3_7_empty_header e f).symm

theorem equivalent_iff_zippedCanonical [Nonempty schema.Packet] (e f : Program Symbol) :
    Equivalent (embedPushPop (schema := schema) e) (embedPushPop f) ↔
      zipLanguage (canonicalLanguage (traceLanguage e)) =
        zipLanguage (canonicalLanguage (traceLanguage f)) :=
  (theorem_3_7 e f).trans
    (lemma_3_3 _ _ (canonicalLanguage_filtered _) (canonicalLanguage_filtered _)).symm

/-- Equality of accepted languages is the implementation-facing
specification. This theorem does not decide the equality. -/
theorem equivalent_iff_canonicalAutomata [Nonempty schema.Packet]
    [Fintype Symbol] [DecidableEq Symbol] (e f : Program Symbol) :
    Equivalent (embedPushPop (schema := schema) e) (embedPushPop f) ↔
      (poppushCanonicalAutomaton (compileNFA e)).language =
        (poppushCanonicalAutomaton (compileNFA f)).language := by
  rw [lemma_3_6 e, lemma_3_6 f]
  exact equivalent_iff_zippedCanonical e f

end StacKATLean.PushPop
