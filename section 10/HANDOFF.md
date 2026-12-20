# Section 10 hand-over

## Conventions (all sections)

* Library `AllExponentSection10` in this folder, root module `AllExponentSection10`, namespace
  `AllExponent.Section10`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection10.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What Section 10 provides

Data over `ℂ` as in Sections 6–9: `A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace n 0)`,
maps `g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace 1))`.

* `FYObjects` (the objects of Fichou and Yin, over `𝕊₀ = ℂ ∪ ℚ`): `xSharp D h γ`
  ([FY, Notation 5.29], `𝒳^♯_{h,γ}`); for a leading-term map `L : LeadingTermMap S (labelSpace ϑ)`
  (a definable `h : S → ϑ₁^♯♯ × (1/λ)^♯♯`): `fyFibres L`, `FYSaturated L`, `FYFibrePresentation L`,
  `FYConditions L` ([FY, Definition 5.23]); `FYFibrePresentation.obj`, `fyClass`, `fyIntAc L`
  ([FY, Remark 5.27], `∫^ac_ϑ[h]`).
* `FYClass`: `psi_fyClass`, `psi_fyIntAc` (`Ψ̇_ϑ`, `Ψ̈_ϑ` of `∫^ac_ϑ[h]` are those of
  `∫^ac[S, rv ∘ h]`, for every presentation of the fibers).
* `Admissible`: `proposition_10_1_a`, `proposition_10_1_b`.
* `Inputs` (Remark 10.2): `fyDomain`, `fyInput` (`g_i^N ⊕ f_i^{b'_i}`, labels in the label space of
  `ϑ^{(i)}`), `fyDomainTwo`, `fyInputTwo` (`g_2^N ⊕ f_2^M`, labels in `1^♯ × 1^♯`);
  `remark_10_2_a` (`∫^ac` of the input is `B_i`), `remark_10_2_b` (at `i = 2`, `B_{N,M}`),
  `remark_10_2_c`, `remark_10_2_d` (the conditions of [FY, Definition 5.23] and the convolutions,
  for `q ∉ W_ex`), `remark_10_2_coprime`.
* `Comparison`: `psiFY`, `theorem_10_3`.
* `Tube`: `hMap_polyMapC`, `milnorOpC_hMap_tubeC`, `theorem_10_3_tube`, `main_theorem_d_fy`.

## Notes for later sections

* The second condition of [FY, Definition 5.23] is formalized in the uniform form used by
  [FY, Remark 5.27] and by the proof of Proposition 10.1 (see `TARGETS.md`, note 2): the fibers of
  `h` are presented, uniformly in the target value and definably over `𝕊₀`, by lifts of objects of
  `RV[*]` that only depend on its leading terms.
* `fyIntAc` is defined from one chosen presentation; only its convolutions `Ψ̇_ϑ`, `Ψ̈_ϑ` are shown to
  be independent of the choice (`psi_fyClass`, for every presentation, with no hypothesis on `g`,
  `f`).
* Proposition 10.1 takes the set `S` through its carrier (`hS`) and the map `h = (g^N, f^b)` as a
  leading-term map `L` with `hL`, so that it applies to any presentation of the same set
  (`remark_10_2_c` applies it to `fyDomain`, `remark_10_2_d` to `fyDomainTwo`).
* `main_theorem_d_fy` takes `W = W_sl ∪ W_ex` of (5.6) explicitly, since the identification with
  [FY] needs `q ∉ W_ex`, which the properties of `W` in the Main Theorem (c) alone do not give.
* Reusable private tools: Hensel lifts of `N`-th roots inside a leading-term class and the
  construction of a uniform presentation of the fibers of `(g^N, f^b)` from a uniform exact
  presentation on `Ω_q` (`Admissible.lean`); the presentation (4.1) obtained from a uniform fiber
  presentation by adjoining the target values (`FYClass.lean`, `fyPresentation`); valuations of
  powers and the transport of `intAc` across equal sets (`Inputs.lean`).

## Sentence for the README (to be added by the coordinating session)

Section 10 (comparison with the formula of Fichou and Yin) is formalized in full, except Remarks
10.4 and 10.5: the objects of Fichou and Yin that the section uses (the notation `𝒳^♯_{h,γ}` of
[FY, Notation 5.29], the two conditions of [FY, Definition 5.23], with the second in the uniform form
used by [FY, Remark 5.27], and the angular integral `∫^ac_ϑ` of [FY, Remark 5.27]), Proposition 10.1
(a), (b), Remark 10.2 (the inputs `g_i^N ⊕ f_i^{b'_i}` of [FY, Theorem 5.37] and their angular
classes `B_i`, with `B_{N,M}` at `i = 2`), Theorem 10.3 (the formula of [FY, Theorem 5.37] for every
`m_2 < … < m_ℓ` and `N/m_2 > ρ(g, f)`, without [FY, Hypothesis 5.35]), and the closed statements on
the tube of the origin for complex polynomials: Theorem 10.3 (with `g(0) = f(0) = 0`) and the
identification of the Main Theorem (d) with [FY, Theorem 5.37] for `ℓ = 2` (with `g(0) = 0`).
Remark 10.4 (the dictionary with the twistback) is outside the formalization, and Remark 10.5 is not
used by the paper.
