# Section 3 hand-over

## Conventions (all sections)

* Library `AllExponentSection3` in this folder, root module `AllExponentSection3`, namespace
  `AllExponent.Section3`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection3.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 3

* `Basic`: `C_base` (the base `ℂ`: `⟨Remark815.CC ambient, ∅⟩`), `rvU` (`rv : VF → RV₀`),
  `cEval F a` (a complex polynomial evaluated at a tuple of `VF(𝕌)`). The base `𝕊₀ = ℂ ∪ ℚ` is
  Section 2's `S0_base`.
* `Elimination`: `lemma_3_1` (over `ℂ`), `lemma_3_1_S0`, `lemma_3_1_params` (any base whose
  `VF`-elements are complex numbers), and the `_gamma` versions for sets in
  `VF^n × RV₀^m × Γ^k`. The conclusion is `∀ a a', (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →`
  equality of the fibers over `a` and `a'`.
* `Lifting`: `paramMixedSpace p n r` (`VF^p × (VF^n × RV₀^r)`), `RVFamily B p e` (a family of
  `RV[k]`-objects with labels, with total space `domain`, designated map `volume`, labels `label`),
  `RVFamily.liftCarrier`, `LabelledLiftPiece B A ρ` (a part of `A`, a family `family`, a fiberwise
  bijection `map` onto the lifts that preserves the parameters and the labels). `lemma_3_2`,
  `lemma_3_2_finite_fibres` (over `𝕊₀`), `lemma_3_2_C`, `lemma_3_2_C_finite_fibres` (over `ℂ`, to
  be followed by `lemma_3_3`), `lemma_3_2_finite_fibres_params` (real part `ℂ`, any `Γ`-parameters).
  For data without parameters take `p = 0`.
* `Homogeneous`: `monomial`, `RVU` (`RV^×`), `vrv`, `residueTorus`, `sharp` (`D^♯`),
  `IsRelOpenRatCone`, `IsRelOpenRatPolyhedron`, `SpansCharacters`, `HomogeneousPiece B N` (fields
  `carrier`, `basis` (the monomial change, a `ℤ`-basis indexed by `Fin resArity ⊕ Fin valArity`), `Z`
  (over `C_base`), `D`, `image`, `coord`), `graphSet`, `lemma_3_3` (over `ℂ`, cones),
  `lemma_3_3_rational` (over `𝕊₀`, polyhedra), `lemma_3_3_value_zero`.

## Notes for later sections

* The `RVFamily.domain` of Lemma 3.2 lives in `RV₀^m`, while Lemma 3.3 takes sets in `(RV^×)^n`:
  the partition by the vanishing coordinates that connects them (the last sentence of Lemma 3.3)
  is not formalized; Sections 4–7 and 11, which apply Lemma 3.2 and then Lemma 3.3, need it.
* `Homogeneous.lean` contains private lemmas that may be useful later and can be made public:
  `residueTorus_definable_C_base` (a subset of a residue torus definable over `𝕊₀` is definable
  over `ℂ`), `halfspaceBoolean_cone_partition` and `halfspaceBoolean_polyhedron_partition`
  (partitions of `Γ`-sets over `ℂ` into relatively open cones, over `𝕊₀` into relatively open
  rational polyhedra), `finite_gamma_C_subset_one` (a finite `Γ`-set definable over `ℂ` is `{0}`),
  `exists_saturated_basis_extension`.
* The upstream module `IntegrationSection6.GammaMixedSetPresentations` has no built `.olean` in
  `.lake` (it is not in the build closure of diamond-integral); importing it would compile it.
  `Lifting.lean` redefines the one helper it needs (`gammaMixedUniversalDefSet`) from built modules.
  Before importing an upstream module, check it with `lake build --no-build +<Module>`.
* Lemma 3.1 is proved from the quantifier elimination of the `RV` language
  (`DefinableOver.quantifier_free`), not from the ring-language elimination: in a well-sorted
  quantifier-free formula every `VF`-term is a polynomial in the `VF`-variables, so no perturbation
  argument is needed.
