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

* `FYObjects` (the objects of Fichou and Yin, over `𝕊₀ = ℂ ∪ ℚ`):
  * `xSharp D h γ`, the scalar case of [FY, Notation 5.29] (`𝒳^♯_{h,γ}` for `h : D → VF`,
    `γ ∈ ℚ`);
  * for a leading-term map `L : LeadingTermMap S (labelSpace ϑ)` (a definable
    `h : S → ϑ₁^♯♯ × (1/λ)^♯♯`): `fyFibres L`, `FYSaturated L` (the first condition of
    [FY, Definition 5.23]), `FYFibrePresentation L` (a sufficient strengthening of the second
    condition: the uniform form of [FY, Remark 5.27], not the literal form), `FYConditions L`;
  * `FYFibrePresentation.obj`, `fyClass`, and `fyIntAc L` (`∫^ac_ϑ[h]` of [FY, Remark 5.27], built
    from a chosen uniform presentation).
* `FYClass`: `psi_fyClass`, `psi_fyIntAc` (`Ψ̇_ϑ`, `Ψ̈_ϑ` of `∫^ac_ϑ[h]` are those of
  `∫^ac[S, rv ∘ h]`, for every presentation of the fibers; so the convolutions of `fyIntAc`, and
  only they, are shown not to depend on the choice).
* `Admissible`: `proposition_10_1_a`, `proposition_10_1_b`.
* `Inputs` (Remark 10.2):
  * `fyDomain`, `fyInput` (the input `g_i^N ⊕ f_i` of [FY, Theorem 5.37] read as
    `g_i^N ⊕ f_i^{b'_i}`, labels in the label space of `ϑ^{(i)}`), `fyDomainTwo`, `fyInputTwo` (at
    `i = 2`, `g_2^N ⊕ f_2^{m_2}` with `m_2 = M`, labels in `1^♯ × 1^♯`);
  * `remark_10_2_a`, `remark_10_2_b`: the angular class `∫^ac[S, rv ∘ h]` of Section 4 of these maps
    is `B_i`, and `B_{N,M}` at `i = 2`;
  * `remark_10_2_c`, `remark_10_2_d`: for `q ∉ W_ex`, the conditions of [FY, Definition 5.23], and
    the convolutions of `B_i` (of `B_{N,M}`) are those of `∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}]` (of
    `∫^ac_{ϑ^{(2)}}[g_2^N ⊕ f_2^{m_2}]`); only convolutions are identified;
  * `remark_10_2_coprime`: `b'_i = 1` and `λ_i = m_i` for `i > 2` under coprimality.
* `Comparison`: `psiFY`, `theorem_10_3` (the section-free form of [FY, Theorem 5.37], with the
  inputs corrected as in Remark 10.2, for `A`, `g`, `f` definable over `ℂ`).
* `Tube`: `hMap_polyMapC`, `milnorOpC_hMap_tubeC`, `theorem_10_3_tube`, `main_theorem_d_fy` (the
  data `W_sl`, `E(g, f)` and `W = wallsAll Wsl E` and the five properties of Section 8's
  `main_theorem_d`, then, for `q = N/M` above `W`, its vanishings, the conditions of
  [FY, Definition 5.23] for `g_2^N ⊕ f_2^M`, the equality of convolutions, and the reduced formula
  with `fyIntAc`).

## Notes for later sections

* The second condition of [FY, Definition 5.23] is formalized in a sufficient strengthening, the
  uniform form used by [FY, Remark 5.27] and by the proof of Proposition 10.1, not in its literal
  form (see `TARGETS.md`, note 2): the fibers of `h` are presented, by one presentation uniform in
  the target value and definable over `𝕊₀`, by lifts of objects of `RV[*]` that only depend on its
  leading terms.
* `fyIntAc` is defined from one chosen uniform presentation; only its convolutions `Ψ̇_ϑ`, `Ψ̈_ϑ` are
  shown to be independent of the choice (`psi_fyClass`, for every presentation, with no hypothesis
  on `g`, `f`).
* Proposition 10.1 takes the set `S` through its carrier (`hS`) and the map `h = (g^N, f^b)` as a
  leading-term map `L` with `hL`, so that it applies to any presentation of the same set
  (`remark_10_2_c` applies it to `fyDomain`, `remark_10_2_d` to `fyDomainTwo`).
* `main_theorem_d_fy` is proved from Section 8's `main_theorem_d` and `remark_10_2_d`: the
  identification with [FY] needs `q ∉ W_ex`, which holds for `q` above `W = W_sl ∪ W_ex`.
* Reusable private tools: Hensel lifts of `N`-th roots inside a leading-term class and the
  construction of a uniform presentation of the fibers of `(g^N, f^b)` from a uniform exact
  presentation on `Ω_q` (`Admissible.lean`); the presentation (4.1) obtained from a uniform fiber
  presentation by adjoining the target values (`FYClass.lean`, `fyPresentation`); valuations of
  powers and the transport of `intAc` across equal sets (`Inputs.lean`).
