# Section 5 hand-over

## Conventions (all sections)

* Library `AllExponentSection5` in this folder, root module `AllExponentSection5`, namespace
  `AllExponent.Section5`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection5.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 5

* `Basic`: `setCToS0 A`, `mapCToS0 h` (data over `ℂ` regarded over `𝕊₀`; `mapCToS0_apply`),
  `ratPoint q` (`{q} ⊆ Γ`, `isRationalPolyhedralSet_ratPoint`), `milnorOnValues A h φ I hI`
  (`𝒮_h([v(φ) ∈ I])`).
* `Walls` (for `A`, `g`, `f` over `𝕊₀`):
  * the slice functions `sliceG A g f s = A_g(s)`, `sliceF A g f s = A_f(s)`,
    `sliceFTilde A g f t = Ã_f(t)`, `sliceFTilde_eq_sliceF_inv`;
  * step functions: `ConstantOffWalls W F` (constant on the rational points of each open interval
    between consecutive points of `{0} ∪ W ∪ {∞}`; for any value type), `cellReps W`, `posCell W r`,
    `stepIntegral W F I` (`∫_I F dχ_b = ∑_C χ_b(I ∩ C) F(C)`, as defined before Proposition 5.1);
  * `IsSliceWallSet A g f W` (a set `W_sl`), `proposition_5_1_a` (one exists), `proposition_5_1_b`
    (`𝒮_g([v(f) ∈ I]) = stepIntegral W A_g I` and `𝒮_f([v(g) ∈ I]) = stepIntegral W⁻¹ Ã_f I` for every
    rational polyhedral `I ⊆ Γ_{>0}` and every such `W`), `proposition_5_1` (both together);
  * the jumps: `leftLimit F w = F(w⁻)`, `rightLimit F w = F(w⁺)`, `leftLimit_eq`, `rightLimit_eq`
    (their values from any set of walls), `jumpG A g f w = J_g(w)`, `jumpF A g f w = J_f(w)`,
    `jumpG_eq_zero_of_not_mem`, `jumpF_eq_zero_of_not_mem`; `nonLocallyConstant`,
    `nonLocallyConstant_subset`. Section 6 writes `stepIntegral` over `(q, ∞)` and `(0, t₀]` as sums
    of jumps.
* `OrthantChi`: `orthantSlice α β x y` (`{t ∈ Γ_{>0}^k : α·t = x, β·t = y}`), `orthantWalls`,
  `orthantSlice_chi_constant`, `orthantSlice_inv_chi_constant` (one open orthant; not used by the
  proof of Proposition 5.1, which goes through Lemma 4.5).
* `NewtonFaces`: `rvPosSq` (`(RV^{∘∘})²`), `omegaSet q c` (`Ω_{q,c}`), `leadingTerm_off_omega` (for
  `P ∈ ℂ[A, B]`, `rv(P(a, b))` only depends on `(rv(a), rv(b))` off finitely many `Ω_{q,c}`).
* `Exceptional` (for `A`, `g`, `f` over `ℂ`):
  * `omegaOffE E` (`(RV^{∘∘})² ∖ ⋃_{(q,c) ∈ E} Ω_{q,c}`), `omegaSlope q` (`Ω_q`), with the definable
    versions `omegaSetDef`, `omegaOffEDef`, `omegaSlopeDef`;
  * `exactFibres A g f` (`{((a, b), x) : g(x) = a, f(x) = b}`), `UniformExactPresentation A g f Ω`
    (Definition 5.2; fields `N`, `P ν : LabelledLiftPiece`, `disjoint`, `cover`, `uniform_domain`,
    `uniform_volume`), `AdmitsUniformExactPresentation`, `UniformExactPresentation.fibre_nonempty_iff`;
  * `proposition_5_3`; `omegaSet_disjoint`, `omegaSet_subset_omegaSlope`,
    `admitsUniformExactPresentation_mono`, `admits_omegaSet_of_not_mem` (a presentation on `Ω_{q,c}`
    for `(q, c) ∉ E`), `admits_omegaSlope_of_not_mem` (on `Ω_q` for `q ∉ pr₁ E`: the input of the
    equal-order region of Section 7 off the exceptional slopes);
  * (5.6): `wallsEx E = W_ex`, `wallsAll Wsl E = W`, `rhoGF Wsl E = ρ(g, f)`; `wallData_exists` (a set
    `W_sl` for `A`, `g`, `f` regarded over `𝕊₀` and a set `E` of Proposition 5.3 together);
    `exceptionalPairs`, `exceptionalPairs_subset`, `exceptionalPairs_finite`.
* Remark 5.2 (walls from an embedded resolution): removed from the paper on 19 December 2026; not
  formalized.

## Notes for later sections

* Proposition 5.1 is over `𝕊₀`, Proposition 5.3 over `ℂ`: for the tube and polynomial functions (over
  `ℂ`), apply Proposition 5.1 to `setCToS0 A`, `mapCToS0 g`, `mapCToS0 f`, as `wallData_exists` does.
* `W_sl`, `E`, `W` and `ρ(g, f)` are not single objects: theorems should take any `Wsl` with
  `IsSliceWallSet` and any `E` with the property of Proposition 5.3 (as hypotheses), as the paper's
  statements do ("depend on the choices in the proofs"). The jumps and `exceptionalPairs` are intrinsic.
* Refinement invariance of `stepIntegral` (equal for walls `W ⊆ W'` when the function is constant off
  both; the paper's "the integral does not depend on `W`") is a private lemma of `Walls.lean`
  (`stepIntegral_refine`); removing `private` would change no statement.
