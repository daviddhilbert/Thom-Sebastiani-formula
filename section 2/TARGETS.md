# Section 2 targets

Section 2 (Preliminaries) of the paper `paper/all-exponent.tex`. The ground, integration and the motivic volume, Milnor fibers, the operators `R_m`, angular classes and convolution.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

| Paper | Lean (namespace `AllExponent.Section2`) | Status |
| --- | --- | --- |
| (2.1): monomial evaluation of `E_b` | `eq_2_1` | open |
| (2.2): values of `χ_b`; invariance under rational affine injections | `eq_2_2` | open |
| (2.3): the Kummer description of `Θ` | `eq_2_3` | open |
| (2.4): `Vol` from a monomial decomposition | `eq_2_4` | open |
| §2.3: the motivic Milnor fiber of a polynomial as a volume (Forey–Yin, Remark 8.15) | `milnorClass_eq_volume_rv_eq_rv_t` | proved, for `𝔸^d` (from diamond-integral) |
| §2.3: the Milnor fiber operator `S_h([D])` | — | open |
| §2.4: the operators `R_m`, Lemma 2.1 (a), (b); `P_m`, `P_1 = 1` | `rmObject`, `Rm`, `Rm_dcClass`, `lemma_2_1_a`, `lemma_2_1_b`, `P`, `P_one` | stated (`Rm.lean`, not imported yet) |
| §2.5: the angular category `RV^ac_ϑ[*]` over `ℂ ∪ ℚ`, `Π̇_ϑ`, `Π̈_ϑ`, `ev_t`, `Vol_t`, `Ψ_ϑ` | — | open |
| Remark 2.2: `Vol_t`, `Ψ̇_ϑ`, `Ψ̈_ϑ` depend only on underlying sets and labels | `remark_2_2` | open |
