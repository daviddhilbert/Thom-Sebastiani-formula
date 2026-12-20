# Section 5 targets

Section 5 (Walls and exceptional pairs) of the paper `paper/all-exponent.tex`: the slice functions,
their walls and jumps, uniform exact presentations, and the exceptional pairs.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026). The records follow the paper's revised Section 5 of
20 December 2026.

All declarations are in the namespace `AllExponent.Section5`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Rational points, `𝒮_h([v(φ) ∈ I])`, data over `ℂ` regarded over `𝕊₀` | `ratPoint`, `isRationalPolyhedralSet_ratPoint`, `milnorOnValues`, `setCToS0`, `mapCToS0` | `Basic` | proved |
| The slice functions (5.1) | `sliceG`, `sliceF`, `sliceFTilde`, `sliceFTilde_eq_sliceF_inv` | `Walls` | proved |
| `Γ_{>0}`, the cells of a finite `W ⊆ ℚ⁺`, and `∫_I A(s) dχ_b(s) = ∑_C χ_b(I ∩ C) A(C)` (before Proposition 5.1) | `ConstantOffWalls`, `cellMid`, `cellReps`, `posCell`, `stepIntegral` | `Walls` | proved (definitions) |
| Proposition 5.1 (the walls of the slice functions), (a), (b), and both together | `IsSliceWallSet`, `proposition_5_1_a`, `proposition_5_1_b`, `proposition_5_1` | `Walls` | proved |
| The jumps (5.5); they vanish off `W_sl` | `leftLimit`, `rightLimit`, `leftLimit_eq`, `rightLimit_eq`, `jumpG`, `jumpF`, `jumpG_eq_zero_of_not_mem`, `jumpF_eq_zero_of_not_mem` | `Walls` | proved |
| The points where `A_g` or `A_f` is not locally constant are intrinsic and lie in `W_sl` | `nonLocallyConstant`, `nonLocallyConstant_subset` | `Walls` | proved |
| Slices of one open orthant: `χ_b` of the slice is constant off the column slopes. Proposition 5.1 is proved through Lemma 4.5 instead of the cone computation of the paper's proof: (5.2) is not formalized, and (5.3) appears only in a private helper for rank 2 (note 10) | `orthantSlice`, `orthantWalls`, `orthantSlice_chi_constant`, `orthantSlice_inv_chi_constant` | `OrthantChi` | proved |
| `(RV^{∘∘})²`, `Ω_{q,c}`; leading terms of polynomials off the `Ω_{q,c}` (proof of Proposition 5.3) | `rvPosSq`, `omegaSet`, `leadingTerm_off_omega` | `NewtonFaces` | proved |
| Definition 5.2 (uniform exact presentations); saturation of the image | `exactFibres`, `noLabels`, `UniformExactPresentation`, `AdmitsUniformExactPresentation`, `UniformExactPresentation.fibre_nonempty_iff` | `Exceptional` | proved |
| Proposition 5.3 (exceptional pairs); `Ω_{q,c}` and `(RV^{∘∘})² ∖ ⋃_{(q,c) ∈ E} Ω_{q,c}`, also as sets definable over `ℂ` | `omegaSetDef`, `omegaOffE`, `omegaOffEDef`, `proposition_5_3` | `Exceptional` | proved |
| After Proposition 5.3: disjointness, `Ω_q` (also as a set definable over `ℂ`), restriction; `W_ex`, `W`, `ρ(g, f)` (5.6); the intrinsic set of exceptional pairs is contained in `E` | `omegaSet_disjoint`, `omegaSlope`, `omegaSlopeDef`, `omegaSet_subset_omegaSlope`, `admitsUniformExactPresentation_mono`, `admits_omegaSet_of_not_mem`, `admits_omegaSlope_of_not_mem`, `wallsEx`, `wallsAll`, `rhoGF`, `wallData_exists`, `exceptionalPairs`, `exceptionalPairs_subset`, `exceptionalPairs_finite` | `Exceptional` | proved |

## Notes

1. **Generality.** Proposition 5.1 is stated for every `A ⊆ VF^n` and
   `g, f : A → VF` definable over `𝕊₀`; Definition 5.2 and Proposition 5.3 for every `A`, `g`, `f`
   definable over `ℂ` (the paper: the tube `𝒳` and regular functions, all defined over `ℂ`). Data over
   `ℂ` are regarded over `𝕊₀` by `setCToS0`, `mapCToS0` (same carrier and function).
2. **Constancy off the walls.** As in the paper, Proposition 5.1 (a) says that `A_g` and `A_f` are
   constant on the rational points of each open interval between consecutive points of
   `{0} ∪ W_sl ∪ {∞}` (`ConstantOffWalls`).
3. **The integral in Proposition 5.1 (b).** The paper defines, before Proposition 5.1, the cells of a
   finite `W ⊆ ℚ⁺` (the open intervals between consecutive points of `{0} ∪ W ∪ {∞}`, as subsets of
   `Γ_{>0}`, and the points of `W`) and `∫_I A(s) dχ_b(s) = ∑_C χ_b(I ∩ C) A(C)` for a rational
   polyhedral `I ⊆ Γ_{>0}`. This is `stepIntegral W A I`, with `A(C)` the value at a rational point
   `r_C ∈ C` (`cellReps`, `posCell`); `I ⊆ Γ_{>0}` is `∀ s ∈ I, 1 < s 0`. The paper notes that the
   integral does not depend on `W`: `proposition_5_1_b` holds for every finite `W ⊆ ℚ⁺` off which the
   slice function is constant, and `proposition_5_1` has the paper's form.
4. **`W_sl`.** The paper's `W_sl` is the set (5.4) built in the proof; here a set of walls is any `W`
   with `IsSliceWallSet A g f W`, and `nonLocallyConstant_subset` shows that the intrinsic set of
   points where `A_g` or `A_f` is not locally constant lies in each.
5. **Jumps (5.5).** As in the paper, they are defined for every `w ∈ ℚ⁺`. `A(w⁻)`, `A(w⁺)` are
   eventual values on rational points (`leftLimit`, `rightLimit`, `0` if there is none; by
   Proposition 5.1 there always is one for `w > 0`). `leftLimit_eq` and `rightLimit_eq` compute them
   from any set of walls.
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
8. **Remark 5.2 (walls from an embedded resolution of `gf`).** Removed from the paper on 19 December
   2026; not formalized. Definition 5.2 and Proposition 5.3 are numbered as in the paper after the
   removal.
9. **(5.6).** `W_ex`, `W` and `ρ(g, f)` depend on the choices of `W_sl` and `E` and are defined from
   them (`wallsEx`, `wallsAll`, `rhoGF`); `wallData_exists` gives such choices. The set of exceptional
   pairs (`exceptionalPairs`) is defined without choices and lies in every `E`.
10. **The proof of Proposition 5.1.** Both assertions are proved through Lemma 4.5 (`lemma_4_5_ab`),
    applied to `A ∩ {f ≠ 0}` with `(g, f)` and to `A ∩ {g ≠ 0}` with `(f, g)`: the slice functions are
    finite sums `∑_ν χ_b(D_{ν,s}) E_ν`, constant off the rational points of Lemma 4.5 (b), which is
    the paper's proof of (b). The paper's cone computation for (a) is not used. Of it, equation (5.2)
    is not formalized, the sign (5.3) appears only as a private helper of `OrthantChi` for a slice of
    rank 2, and `OrthantChi` proves that `χ_b` of the slices of one open orthant is constant off the
    column slopes (5.4).
