# Section 4 hand-over

## Conventions (all sections)

* Library `AllExponentSection4` in this folder, root module `AllExponentSection4`, namespace
  `AllExponent.Section4`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection4.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 4

* `Basic`: `cVF c` (a complex number in `VF`), `rvScalarT c` (`c rv(t)`), `mixedToS`, `vfMapToS`
  (sets and maps over `𝕊₀` regarded over `𝕊`), `scalarSlice D h c` (`{rv(h) = c rv(t)}`;
  `scalarSlice_one`: the Milnor slice), `chiOf B I` (`χ_b` over a small base, `chiOf_S`), `intChi B f`
  (`∫ f dχ_b` of a constructible function), `fibreSet`, `ratHalfspace`, `IsRationalPolyhedralSet`,
  `IsPiecewiseRationalAffine`.
* `Polyhedral`: `chiFibreFun D φ` (`s ↦ χ_b(φ⁻¹(s))`), `lemma_4_1_a`, `lemma_4_1_b`.
* `Prepared`: `PreparedPiece` (fields `m`, `k`, `Z`, `E`, `J`, `h`, `a`; `carrier`, `zPart`, `uPart`,
  `H`, `saturation`), `AdaptedBasis` (`κ`, `k''`, `b`; `w`, `u''`), `adaptedBasis_exists`,
  `AdaptedBasis.exists_const_value`, `lemma_4_2_a`, `lemma_4_2_b`, `IsPrimitiveVector`,
  `kummerSingleDomain` (the domain of `X_{h,e}`), `corollary_4_3`, `corollary_4_3_exists`,
  `corollary_4_3_indep`. The designated map of an object of `RV[*]` is arbitrary: the statements take
  any `X : RVObjectOver S_base d` with a definable bijection `X.domain ≃ V`.
* `Scalar`: `lemma_4_4` (`Vol({rv(H) = λ rv(t)}) = 𝒮_H([A])` for `A`, `H` over `𝕊₀`).
* `ValueFubini`: `valueRestrict A φ I hI` (`A ∩ {v(φ) ∈ I}`), `polyFibre`, `polyOver`,
  `polyFibreChi`, `PiecewiseConstantChi` (a finite set `W ⊆ ℚ`, `pts`, such that the numbers
  `χ_b(D_{ν,s})` are constant on each open interval between consecutive points of
  `{−∞} ∪ W ∪ {∞}`, as in Lemma 4.5 (b)), `lemma_4_5_ab`, `lemma_4_5_c`. The walls of Section 5 are
  the points of this set `W`.
* `Presentation`: `LeadingTermMap A Λ` (`h`, `mem`; `ρ`), `leadingTermMap_case_i_iff`,
  `leadingTermMap_case_ii`, `labelledLift`, `Presentation` (`N`, `deg`, `obj`, `p_finite`, `part`,
  `part_subset`, `disjoint`, `cover`, `bij`, `label`), `Presentation.cls`, `presentation_exists`,
  `intAc` (`∫^ac[A, ρ]`).
* `Independence`: `lemma_4_6_i`, `lemma_4_6_ii` (Lemma 4.6), `lemma_4_6_of_paperLabels` (its
  general form), `intAc_eq_i`, `intAc_eq_ii`
  (`∫^ac[A, ρ]` is the class of every presentation: use these to compute `∫^ac` from any presentation,
  for instance one restricted to an antidiagonal locus, as in Sections 7, 9, 10).
* `Convolution`: `pairMap`, `pairLeadingTermMap h₁ h₂ hv₁ hv₂` (the leading-term map
  `(rv ∘ h₁, rv ∘ h₂)` with labels in `1^♯ × 1^♯`), `sumMap`, `antidiagonalLocus`, `lemma_4_7_a`
  (`Ψ̇(B) = 𝒮_{h₁ + h₂}([A])`), `lemma_4_7_b` (`Ψ̈(B) = Vol(antidiagonal locus)`).
* The proof of Lemma 4.6 (`AngularBases`, `AngularGerms`, `AngularGround`, `AngularRepresentatives`,
  `AngularSpreading`, `AngularGermInvariant`) contains reusable tools: restriction of labelled classes
  to a definable set of labels (`cut`, `cutObj`) and the germs at a label (`germ`,
  `germ_detects_zero`); the integral over `𝕊₀` with an `RV`-tuple and VF representatives adjoined
  (`liftInput`, `integral_lift`); the fiber of a labelled object at a label (`row`, `rowV`);
  spreading of objects, subsets and bijections from a fiber to labelled families (`spread_object`,
  `spread_cut`, `spread_iso`); `PaperLabels`, `paper_one`, `paper_theta`.

## Notes for later sections

* Lemma 4.6 holds for every label space with `PaperLabels` (subsets of `1^♯`, and of every
  `(kβ)^♯ × β^♯`, also when it is not `labelSpace ϑ`): `lemma_4_6_of_paperLabels`.
* Lemmas 4.4–4.7 are stated for every `A ⊆ VF^n` definable over `𝕊₀`, as the paper says at the
  start of Section 4.
* Lemma 4.2: only (b) takes the integer `n` with `nω ∈ ℤ^κ`, as in the paper (`lemma_4_2_b`).
* `chiOf` and `intChi` are `0` on sets that are not definable over a small base; for rational
  polyhedral sets and their fibers over parameters they are the Euler characteristics (Lemma 4.1).
* The Section 4 modules import the Section 2 and Section 3 roots.
