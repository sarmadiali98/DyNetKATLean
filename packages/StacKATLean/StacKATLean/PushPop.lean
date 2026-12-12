import StacKATLean.PushPop.Correspondence

/-! Opt-in pure push-pop trace semantics and StacKAT Lemma 3.8.

A future automata construction can use `PushPop.toRegex` as its input,
`PushPop.traceLanguage` as its acceptance specification, and
`PushPop.languageSem` to state semantic preservation by canonicalization.
-/
