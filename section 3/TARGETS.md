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
| Lemma 3.2, the same for definable subsets of `VF^n × RV₀^{e′}` with finite fibers over `VF^n` (in Lean `RV₀^r`, the last factor of `paramMixedSpace p n r`, so `r = e′`) | `lemma_3_2_finite_fibres` | `Lifting` | proved |
| Lemma 3.2, last sentence: if `(A_a)_a` and `(ρ_a)_a` are definable over `ℂ` with the parameters `a`, then so are the objects, maps and bijections; also over any base with real part `ℂ` | `lemma_3_2_C` (with finite fibers: `lemma_3_2_C_finite_fibres`); `lemma_3_2_finite_fibres_params` | `Lifting` | proved |
| Lemma 3.3 (homogeneous decomposition), over `ℂ`, with cones | `monomial`, `residueTorus`, `sharp`, `IsRelOpenRatCone`, `SpansCharacters`, `HomogeneousPiece`, `graphSet`, `lemma_3_3` | `Homogeneous` | proved |
| Lemma 3.3 with rational value parameters, with rational polyhedra | `IsRelOpenRatPolyhedron`, `lemma_3_3_rational` | `Homogeneous` | proved |
| Remark after Lemma 3.3: `D` spans `ℚ^k`; a map `h(z) u^a` whose value is `0` on the piece has `a = 0` (for every function `h` on `Z` of value `0`, that is residue-valued, not only for monomials) | `HomogeneousPiece.D_spans`, `lemma_3_3_value_zero` | `Homogeneous` | proved |
| Lemma 3.3 (a): the residue factor `Z` is a constructible subset of the residue torus defined over `ℂ` | `cRes`, `residueRV_cRes`, `IsConstructibleOverC`, `lemma_3_3_constructible`, `HomogeneousPiece.Z_constructible` | `Constructible` | proved |
| Lemma 3.3, last sentence: sets in `RV₀^n`, by the partition according to the vanishing coordinates, over `ℂ` and with rational values | `zeroExtend`, `graphSet0`, `lemma_3_3_RV0`, `lemma_3_3_RV0_rational` | `ZeroCoordinates` | proved |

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
   the prepared pieces of Section 4 need). Such a set is constructible over `ℂ`
   (`lemma_3_3_constructible`, `HomogeneousPiece.Z_constructible`): "constructible over `ℂ`" is
   written in normal form, as the set of points `x ∈ (𝕂^×)^m` at which the zero pattern of finitely
   many complex polynomials `F_j` (evaluated through the residue map `cRes : ℂ → 𝕂`) lies in a given
   family.
4. **The remark after Lemma 3.3** ("`D` spans `ℚ^k`") is part of the conclusion (`D_spans`). Over
   `ℂ` it makes the cone `D` open; with rational parameters `D` may be lower-dimensional, for
   instance a point.
5. **Sets in `RV₀^n`.** `lemma_3_3` is stated for `U ⊆ (RV^×)^n` and maps into `RV^×`. For
   `U ⊆ RV₀^n` and `f : U → RV₀^r`, `lemma_3_3_RV0` writes the graph of `f` as a finite disjoint
   union of definable sets `zeroExtend e '' P`: the coordinates outside the image of the order
   embedding `e` vanish, and the others form a piece `P` of Lemma 3.3 in `(RV^×)^K`. Several pieces
   may have the same vanishing coordinates.
6. **Lemma 3.2 over `ℂ`.** The last sentence of Lemma 3.2 (data definable over `ℂ` with the
   parameters `a` give objects, maps and bijections definable over `ℂ`) is `lemma_3_2_C`, and
   `lemma_3_2_C_finite_fibres` for subsets of `VF^n × RV₀^{e′}` with finite fibers. Sections 5–7
   and 11 apply it to data over `ℂ` and then Lemma 3.3 over `ℂ` (cones). The general form
   `lemma_3_2_finite_fibres_params` allows any `Γ`-parameters with real part `ℂ`.
