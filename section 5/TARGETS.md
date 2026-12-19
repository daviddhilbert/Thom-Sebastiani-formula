# Section 5 targets

Section 5 (Walls and exceptional pairs) of the paper `paper/all-exponent.tex`: the slice functions,
their walls and jumps, uniform exact presentations, and the exceptional pairs.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026), except the remark on walls from an embedded resolution, which
is not formalized (note 8).

All declarations are in the namespace `AllExponent.Section5`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Rational points, `𝒮_h([v(φ) ∈ I])`, data over `ℂ` regarded over `𝕊₀` | `ratPoint`, `isRationalPolyhedralSet_ratPoint`, `milnorOnValues`, `setCToS0`, `mapCToS0` | `Basic` | proved |
| The slice functions (5.1) | `sliceG`, `sliceF`, `sliceFTilde`, `sliceFTilde_eq_sliceF_inv` | `Walls` | proved |
| Step functions and their integrals | `ConstantOffWalls`, `cellMid`, `cellReps`, `posCell`, `stepIntegral` | `Walls` | proved (definitions) |
| Proposition 5.1 (the walls of the slice functions), (a), (b), and both together | `IsSliceWallSet`, `proposition_5_1_a`, `proposition_5_1_b`, `proposition_5_1` | `Walls` | proved |
| The jumps (5.5); they vanish off `W_sl` | `leftLimit`, `rightLimit`, `leftLimit_eq`, `rightLimit_eq`, `jumpG`, `jumpF`, `jumpG_eq_zero_of_not_mem`, `jumpF_eq_zero_of_not_mem` | `Walls` | proved |
| The points where `A_g` or `A_f` is not locally constant are intrinsic and lie in `W_sl` | `nonLocallyConstant`, `nonLocallyConstant_subset` | `Walls` | proved |
| Slices of open orthants (the computation (5.3)–(5.4) in the paper's proof of Proposition 5.1) | `orthantSlice`, `orthantWalls`, `orthantSlice_chi_constant`, `orthantSlice_inv_chi_constant` | `OrthantChi` | proved |
| Remark on walls from an embedded resolution (Remark 5.2 of an earlier version; removed from the paper) | — | — | not formalized: a remark the paper did not use (it assumed an embedded resolution of `gf`) |
| `(RV^{∘∘})²`, `Ω_{q,c}`; leading terms of polynomials off the `Ω_{q,c}` (proof of Proposition 5.3) | `rvPosSq`, `omegaSet`, `leadingTerm_off_omega` | `NewtonFaces` | proved |
| Definition 5.2 (uniform exact presentations); saturation of the image | `exactFibres`, `noLabels`, `UniformExactPresentation`, `AdmitsUniformExactPresentation`, `UniformExactPresentation.fibre_nonempty_iff` | `Exceptional` | proved |
| Proposition 5.3 (exceptional pairs) | `omegaOffE`, `omegaOffEDef`, `proposition_5_3` | `Exceptional` | proved |
| After Proposition 5.3: disjointness, `Ω_q`, restriction; `W_ex`, `W`, `ρ(g, f)` (5.6); the intrinsic set of exceptional pairs is contained in `E` | `omegaSet_disjoint`, `omegaSlope`, `omegaSet_subset_omegaSlope`, `admitsUniformExactPresentation_mono`, `admits_omegaSet_of_not_mem`, `admits_omegaSlope_of_not_mem`, `wallsEx`, `wallsAll`, `rhoGF`, `wallData_exists`, `exceptionalPairs`, `exceptionalPairs_subset`, `exceptionalPairs_finite` | `Exceptional` | proved |

## Notes

1. **Generality.** Proposition 5.1 is stated for every `A ⊆ VF^n` and
   `g, f : A → VF` definable over `𝕊₀`; Definition 5.2 and Proposition 5.3 for every `A`, `g`, `f`
   definable over `ℂ` (the paper: the tube `𝒳` and regular functions, all defined over `ℂ`). Data over
   `ℂ` are regarded over `𝕊₀` by `setCToS0`, `mapCToS0` (same carrier and function).
2. **Components of `ℚ⁺ ∖ W_sl`.** `ℚ⁺` is totally disconnected; "constant on each connected component
   of `ℚ⁺ ∖ W_sl`" is read as constancy on the open intervals between consecutive points of
   `{0} ∪ W_sl ∪ {∞}` (`ConstantOffWalls`).
3. **The integral in Proposition 5.1 (b).** The paper does not define `∫_I A_g(s) dχ_b(s)` for a step
   function with values in `K^μ̂ Var_ℂ` defined at rational points. It is `stepIntegral W A_g I`,
   `∑_C χ_b(I ∩ C) A_g(r_C)` over the cells `C` of `Γ_{>0}` cut out by the walls (the walls themselves
   and the open intervals between them), with a rational point `r_C ∈ C`; "`I ⊆ ℚ⁺`" is read as
   `I ⊆ Γ_{>0}` (`∀ s ∈ I, 1 < s 0`), as Section 6 needs (`I = (q, ∞)`, `(0, 1/q]`). `proposition_5_1_b`
   holds for every finite `W ⊆ ℚ⁺` on whose components the slice function is constant, so the integral
   does not depend on the walls chosen; `proposition_5_1` has the paper's form.
4. **`W_sl`.** The paper's `W_sl` is the set (5.4) built in the proof; here a set of walls is any `W`
   with `IsSliceWallSet A g f W`, and `nonLocallyConstant_subset` shows that the intrinsic set of
   points where `A_g` or `A_f` is not locally constant lies in each.
5. **Jumps (5.5).** `A(w⁻)`, `A(w⁺)` are eventual values on rational points (`leftLimit`, `rightLimit`,
   `0` if there is none; by Proposition 5.1 there always is one for `w > 0`). `leftLimit_eq` and
   `rightLimit_eq` compute them from any set of walls.
6. **Definition 5.2.** The families `U_{ν,u,w}` are written with the `VF`-parameters `(a, b)`, as in
   Lemma 3.2 (`Section3.LabelledLiftPiece` with the empty labels `noLabels`), with the requirement that
   their fibers (underlying set and designated map) only depend on `(rv(a), rv(b)) ∈ Ω`
   (`uniform_domain`, `uniform_volume`); this is equivalent to families indexed by `(u, w) ∈ Ω` (`rv` is
   surjective and definable). The bijection onto `⨆_ν 𝕃 U_{ν,u,w}` is a partition of the total space of
   the exact fibers over `Ω` (`exactFibres`) into parts with fiberwise bijections onto the lifts.
7. **`Ω_{q,c}`.** `omegaSet q c` uses `p = |q.num|`, `r = q.den`, and the scalar `c` acts on `RV` through
   `rv(c)`; it is meant for `q > 0` (all statements assume it) and is empty for `c = 0`. `Ω` is a subset
   of `RV₀²` definable over `ℂ`. The proof of Proposition 5.3 is the paper's: Lemma 3.2 over `ℂ` on the
   exact fibers, Lemma 3.1 on the families, and `leadingTerm_off_omega` (Newton polygon faces of
   positive slope and the roots of the face polynomials; a root in the residue field of a complex
   polynomial is complex).
8. **The remark on walls from an embedded resolution.** Not formalized: a remark the paper did not use
   (it assumed an embedded resolution of `gf`, which the Lean libraries this formalization builds on do
   not provide). It was Remark 5.2 of an earlier version of the paper and has since been removed from
   it, so Definition 5.2 and Proposition 5.3 are now numbered as in the Lean names.
9. **(5.6).** `W_ex`, `W` and `ρ(g, f)` depend on the choices of `W_sl` and `E` and are defined from
   them (`wallsEx`, `wallsAll`, `rhoGF`); `wallData_exists` gives such choices. The set of exceptional
   pairs (`exceptionalPairs`) is defined without choices and lies in every `E`.
