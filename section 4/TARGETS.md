# Section 4 targets

Section 4 (Motivic volumes of prepared sets) of the paper `paper/all-exponent.tex`: polyhedral Fubini,
the evaluation of motivic volumes on prepared pieces, scalar invariance, integration over a value
coordinate, and the angular classes `∫^ac[A, ρ]` of definable sets.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026).

All declarations are in the namespace `AllExponent.Section4`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Rational polyhedral sets, piecewise rational affine maps, `χ_b` over small bases and of fibers, constructible functions and their integrals | `ratHalfspace`, `IsRationalPolyhedralSet`, `IsPiecewiseRationalAffine`, `chiOf`, `chiOf_S`, `fibreSet`, `intChi` | `Basic` | proved (definitions) |
| `λ rv(t)`, the slices `{rv(h) = λ rv(t)}`, sets and maps over `𝕊₀` regarded over `𝕊` | `cVF`, `rvScalarT`, `scalarSlice`, `scalarSlice_one`, `mixedToS`, `vfMapToS` | `Basic` | proved |
| Lemma 4.1 (polyhedral Fubini), (a) and (b) | `chiFibreFun`, `lemma_4_1_a`, `lemma_4_1_b` | `Polyhedral` | proved |
| Prepared pieces, the saturation `L`, adapted bases, the constant value `ω` | `PreparedPiece`, `PreparedPiece.saturation`, `AdaptedBasis`, `adaptedBasis_exists`, `AdaptedBasis.exists_const_value` | `Prepared` | proved |
| Lemma 4.2 (evaluation on prepared pieces), (a) and (b) | `lemma_4_2_a`, `lemma_4_2_b` | `Prepared` | proved |
| Corollary 4.3 (one function), with the existence of `X_{h,e}` and the independence of `λ` | `IsPrimitiveVector`, `kummerSingleDomain`, `corollary_4_3`, `corollary_4_3_exists`, `corollary_4_3_indep` | `Prepared` | proved |
| Lemma 4.4 (scalar invariance) | `lemma_4_4` | `Scalar` | proved |
| Lemma 4.5 (integration over a value coordinate), (a) and (b); (c) | `valueRestrict`, `polyFibre`, `polyOver`, `polyFibreChi`, `PiecewiseConstantChi`, `lemma_4_5_ab`, `lemma_4_5_c` | `ValueFubini` | proved |
| Leading-term maps, cases (i) and (ii) | `LeadingTermMap`, `LeadingTermMap.ρ`, `leadingTermMap_case_i_iff`, `leadingTermMap_case_ii` | `Presentation` | proved |
| Presentations (4.1) and their existence; the class `∫^ac[A, ρ]` | `labelledLift`, `Presentation`, `Presentation.cls`, `presentation_exists`, `intAc` | `Presentation` | proved |
| Lemma 4.6 (independence of the presentation), cases (i) and (ii), and for every label space of the two cases; `∫^ac[A, ρ]` is the class of every presentation | `lemma_4_6_i`, `lemma_4_6_ii`, `lemma_4_6_of_paperLabels`, `intAc_eq_i`, `intAc_eq_ii` | `Independence` | proved (note 7) |
| Lemma 4.7 (convolutions as volumes), (a) and (b) | `pairLeadingTermMap`, `sumMap`, `antidiagonalLocus`, `lemma_4_7_a`, `lemma_4_7_b` | `Convolution` | proved |

## Notes

1. **Polyhedral Fubini.** `χ_b(φ⁻¹(s))` is computed over `𝕊` with the `Γ`-parameters `s` adjoined
   (`GammaBaseExtension.withGamma`), over which the fiber is definable; "constructible function" is
   `IntegerFamilyDefinable` (finitely many values, level sets definable over `𝕊`), and
   `∫_{Γ^m} f dχ_b` is the iterated Euler integral of the Fubini formalization. `chiOf` and `intChi`
   take the value `0` on sets and functions that are not definable over a small base; Lemma 4.1 (a)
   and the definability of rational polyhedral sets show that this never happens in the statements.
2. **Designated maps.** In Lemma 4.2 and Corollary 4.3, "a designated map `p` making `(V, p)` an
   object of `RV[*]`" is any object `X` of `RV[d]` whose underlying set is in definable bijection
   with `V`; this is more general than the paper, since `𝔼_b` only depends on the underlying set.
3. **Kummer coordinates.** Lemma 4.2 (b) is written through the Kummer frame `finiteFrame n` of the
   Puiseux field, exactly as (2.3) (`eq_2_3`). As in the paper, only (b) takes the integer `n` with
   `nω ∈ ℤ^κ`: `lemma_4_2_b` holds for every such `n`. Corollary 4.3 is stated for every diagonal
   constructible object with the weights and domain of `X_{h,e}`, and `corollary_4_3_exists` says
   that such an object exists.
4. **The sets `A`.** Lemmas 4.4–4.7, with `𝒮_H([A])` and `∫^ac[A, ρ]` defined by the same
   formulas, are stated for every `A ⊆ VF^n` definable over `𝕊₀`, as the paper says at the start of
   Section 4. `PreparedPiece.Z` is definable over `ℂ`; it is then constructible over `ℂ` by
   Section 3 (`lemma_3_3_constructible`).
5. **Lemma 4.5.** (a) and (b) refer to the same classes `E_ν` and families `D_{ν,s}`, so they form one
   declaration, `lemma_4_5_ab`. A family `(D_{ν,s})_s` is given by its total space `𝒟_ν`, a rational
   polyhedral set. In (b) the finite set `W ⊆ ℚ` is `pts` in `PiecewiseConstantChi`: the numbers
   `χ_b(D_{ν,s})` are constant on each open interval of `Γ` between consecutive points of
   `{−∞} ∪ W ∪ {∞}` (constancy at the points of `W` is trivial). Section 5 uses that the walls are
   rational. The `K^μ̂ Var_ℂ`-valued integral `∫_I ∑_ν χ_b(D_{ν,s}) E_ν dχ_b(s)` is
   `∑_ν (∫_I χ_b(D_{ν,s}) dχ_b(s)) E_ν`.
6. **Leading-term maps and presentations.** A leading-term map with labels in `Λ` is `ρ = rv ∘ h` with
   `h` definable over `𝕊₀` and values of `ρ` in `Λ`. Case (i) is `Λ = 1^♯` (equivalent to `v(h) = 1`,
   `leadingTermMap_case_i_iff`); case (ii) is `Λ = ϑ₁^♯ × (1/λ)^♯` for a weight sequence `ϑ`
   (`leadingTermMap_case_ii`: the value conditions of the paper with `ϑ₁ = kβ`, `1/λ = β` give such
   a map; conversely `β = 1/λ`, `k = λ ϑ₁`). A presentation (4.1) has objects of `RV[*]` (the field
   `p_finite`: each `p_ν` is finite-to-one on all of `U_ν`) with label maps, a partition of `A`, and
   bijections onto the lifts transforming the labels. `intAc` is defined from one presentation chosen
   by `Classical.choice`.
7. **Lemma 4.6.** Proved in Lean, at the generality of the paper (every `A`, every leading-term map of
   case (i) or (ii), every two presentations), with no hypothesis and no axiom. The proof follows the
   paper's: fiber by fiber over the base generated by `ℂ(T, Z)`, then gluing over the labels by germs
   of classes at a label:
   * `AngularGerms`: restriction of `K RV^ac_ϑ[*] / (P − 1)` to a definable set of labels, the germ
     quotient at a label `r`, and the joint detection of zero by the germs (saturation,
     `gammaGround_definable_finite_subcover`);
   * `AngularGround`: the integral of Hrushovski–Kazhdan over `𝕊₀` with `r` and VF representatives
     `a` of `r` adjoined (`completed18OriginalLiftInput` over the generated closure, transported);
   * `AngularRepresentatives`: good representatives (`a = T` in case (i); `a = (Z T^k, T)` in case
     (ii), with `Z` complex or a unit whose residue is not complex), on whose stable locus the leading
     terms of all complex polynomials are constant, and the descent of `RV`-sets definable over
     `𝕊₀ ∪ {r} ∪ {a}` to `𝕊₀ ∪ {r}` by Lemma 3.1 (`GoodRep.descend`);
   * `AngularSpreading`: fibers of labelled objects at `r`, and the spreading of objects, subsets and
     bijections over `𝕊₀ ∪ {r}` to labelled families on a definable neighborhood of `r` (upstream
     promotion lemmas);
   * `AngularGermInvariant`: an additive map from `K RV[*]` over `𝕊₀ ∪ {r} ∪ {a}` to the germs at `r`,
     sending the fiber of a labelled object to its germ and killing every multiple of `P − 1`;
   * `Independence`: for each `r`, the fibers of two presentations have the same integral, so the two
     classes have the same germ at `r`; hence they are equal. `AngularBases` holds the shared
     definitions (`PaperLabels`, the bases `Br`, `W`, `Vr`).
