# Section 3 targets

Section 3 (Uniform preparation) of the paper `paper/all-exponent.tex`: three preparation statements
in `ACVF` over `ℂ`, possibly with rational values, that replace an embedded resolution.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026).

All declarations are in the namespace `AllExponent.Section3`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| The base `ℂ`; `rv`; complex polynomials evaluated in `VF(𝕌)` | `C_base`, `rvU`, `cEval` | `Basic` | proved (definitions) |
| Lemma 3.1 (elimination), over `ℂ`, with `RV₀`-variables | `lemma_3_1` | `Elimination` | proved |
| Lemma 3.1, with `RV`- and `Γ`-parameters (in particular rational values) | `lemma_3_1_params`, `lemma_3_1_S0` | `Elimination` | proved |
| Lemma 3.1, with `Γ`-variables | `lemma_3_1_gamma`, `lemma_3_1_gamma_params`, `lemma_3_1_gamma_S0` | `Elimination` | proved |
| Lemma 3.2 (lifts retaining the labels), over `𝕊₀`, families in `VF^n` | `RVFamily`, `RVFamily.liftCarrier`, `LabelledLiftPiece`, `lemma_3_2` | `Lifting` | proved |
| Lemma 3.2, families in `VF^n × RV₀^r` with finite fibers | `lemma_3_2_finite_fibres` | `Lifting` | proved |
| Lemma 3.2 over `ℂ`, and over any base with real part `ℂ` | `lemma_3_2_C`, `lemma_3_2_C_finite_fibres`, `lemma_3_2_finite_fibres_params` | `Lifting` | proved |
| Lemma 3.3 (homogeneous decomposition), over `ℂ`, with cones | `monomial`, `residueTorus`, `sharp`, `IsRelOpenRatCone`, `SpansCharacters`, `HomogeneousPiece`, `graphSet`, `lemma_3_3` | `Homogeneous` | proved |
| Lemma 3.3 with rational value parameters, with rational polyhedra | `IsRelOpenRatPolyhedron`, `lemma_3_3_rational` | `Homogeneous` | proved |
| Remark after Lemma 3.3: `D` spans `ℚ^k`; a monomial of value `0` on a piece has no `u`-part | `HomogeneousPiece.D_spans`, `lemma_3_3_value_zero` | `Homogeneous` | proved |

## Notes

1. **Formulas as sets.** A formula `ξ(a, w)` over `ℂ` is represented by the set
   `A ⊆ VF^n × RV₀^m` it defines (definable over `C_base`, the complex numbers with no
   `Γ`-parameters), and `ξ(a, 𝕌)` by the fiber `{w | (a, w) ∈ A}`.
2. **Families.** A family with `VF`-parameters `a ∈ VF^p` is represented by its total space
   `{(a, x)}`; "definable over `𝕊₀` with the parameters `a`" means that the total space or the graph
   is definable over `𝕊₀ = ℂ ∪ ℚ`, which is the uniformity in `a` used later (Sections 4 and 7).
   The bijection `A_a → ⨆_ν 𝕃 U_{ν,a}` is given by a finite partition of `A` into parts `A'_ν` and
   fiberwise bijections `A'_{ν,a} → 𝕃 U_{ν,a}`.
3. **Lemma 3.3 (b).** Each coordinate is a monomial `z^α u^a` in the new coordinates; the paper's
   `h(z)` is the monomial `z^α`, a nonvanishing function on `Z` defined over `ℂ`. The residue factor
   `Z` is a subset of the residue torus definable over `ℂ`, also with rational value parameters (as
   the prepared pieces of Section 4 need); that such a set is constructible over `ℂ` (quantifier
   elimination for the residue field) is not restated.
4. **The remark after Lemma 3.3** ("`D` spans `ℚ^k`") is part of the conclusion (`D_spans`). Over
   `ℂ` it makes the cone `D` open; with rational parameters `D` may be lower-dimensional, for
   instance a point.
5. **Sets in `RV₀^n`.** Lemma 3.3 is stated for `U ⊆ (RV^×)^n` and maps into `RV^×`; the reduction of
   sets in `RV₀^n` by the partition according to the vanishing coordinates is not restated (the
   sections that combine Lemmas 3.2 and 3.3 need it).
6. **Lemma 3.2 over `ℂ`.** The paper states Lemma 3.2 over `𝕊₀`, but Sections 5–7 and 11 apply it to
   data over `ℂ` and then Lemma 3.3 over `ℂ` (cones); `lemma_3_2_C` keeps the presentation definable
   over `ℂ`. The general form `lemma_3_2_finite_fibres_params` allows any `Γ`-parameters with real
   part `ℂ`.
