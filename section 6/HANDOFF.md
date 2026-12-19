# Section 6 hand-over

## Conventions (all sections)

* Library `AllExponentSection6` in this folder, root module `AllExponentSection6`, namespace
  `AllExponent.Section6`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection6.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 6

Data over `ℂ`: `A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace n 0)` (the tube `𝒳`, or any
set definable over `ℂ`), maps `g f h : GammaGroundMap A (univ C_base (rawVFSpace 1))`. Section 5's
slice functions, walls and jumps are applied to `setCToS0 A`, `mapCToS0 g`, `mapCToS0 f`.

* `Basic`:
  * sets of values: `ratIoi q = (q, ∞)`, `ratIoc a b = (a, b]`, `scaleSet m I = mI` (with
    `isRationalPolyhedralSet_*`, `scaleSet_ratIoi`, `scaleSet_ratIoc`);
  * `valueRestrictTuple`, `milnorOnValuesTuple` (`𝒮_h([A ∩ {v(φ) ∈ I}])` for `φ : A → VF^s`);
  * `powMap h m = h^m` (over `ℂ`), `milnorOpC A h = 𝒮_h([A])`, `zeroLocusC A φ = Z_φ` (over `ℂ`),
    `milnorOpZero A h φ = 𝒮_h([Z_φ])`;
  * `regionLt A h₁ h₂ a b = {v(h₁^a) < v(h₂^b)}` (`a, b : ℕ+`, `v(0) = ∞`), the region
    `a v(h₁) < b v(h₂)`; `sumPowMap g f N M = g^N + f^M` (Section 4's `sumMap` over `𝕊₀`),
    `milnorSumPow A g f N M = 𝒮_{g^N + f^M}`;
  * the tails `tailG A g f N M = T_g`, `tailF A g f N M = T_f` (`N M : ℕ+`): `Vol` of the Milnor slice
    of `g^N + f^M` on `regionLt A g f N M` and on `regionLt A f g M N`.
* `Rescaling`: `lemma_6_1` (`𝒮_{h^m}([D₀ ∩ {v(φ) ∈ I}]) = R_m 𝒮_h([D₀ ∩ {v(φ) ∈ mI}])` for data over
  `ℂ`, `φ : D₀ → VF^s`), `lemma_6_1_one` (the case `s = 1` with Section 5's `milnorOnValues`).
* `StepIntegrals` (for any `F : ℚ → K^μ̂ Var_ℂ` constant off finitely many positive walls `W`):
  `stepIntegral_ratIoi` (`∫_{(q,∞)} F dχ_b = ∑_{w ∈ W, w > q} (F(w) − F(w⁻))`, `q ≥ 0`),
  `stepIntegral_ratIoc` (`∫_{(0,t₀]} F dχ_b = ∑_{w ∈ W, w ≤ t₀} (F(w) − F(w⁻))`), `leftLimit_comp_inv`
  (`F̃(t'⁻) = F(w⁺)` for `F̃(t') = F(1/t')`).
* `Tails`:
  * `tailG_eq_milnor` (`T_g = 𝒮_{g^N}([Z_f]) + 𝒮_{g^N}([v(f) ∈ (1/M, ∞)])`), `tailF_eq_milnor`
    (`T_f = 𝒮_{f^M}([Z_g]) + 𝒮_{f^M}([v(g) ∈ (1/N, ∞)])`), both without hypotheses;
    `tailF_eq_sub` (under `v(g) > 0`); `tailG_eq_stepIntegral`, `tailF_eq_stepIntegral`;
  * **Proposition 6.2**: `proposition_6_2_a_g`, `proposition_6_2_a_f`, `proposition_6_2_a`,
    `proposition_6_2_b_g`, `proposition_6_2_b_f`, `proposition_6_2_b`, `proposition_6_2`. The sums
    run over any `W` with `IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W`; the hypotheses
    `hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)` (`v(g) > 0`, zeros allowed) and `hf` hold on
    the tube and are used only for `T_f` and the attaching identities.

## Notes for later sections

* Section 8 decomposes the Milnor fiber of `g^N + f^M` by comparing `v(g^N)` and `v(f^M)` (a linear
  order with `v(0) = ∞` on top): `regionLt A g f N M`, `regionLt A f g M N` and `{v(g^N) = v(f^M)}`;
  the first two contribute `tailG`, `tailF`, and `{g = f = 0}` lies in the third, off the Milnor
  slice. The partition itself is left to Section 8.
* Section 9 (`g^N + P(f)`): on `N v(g) < M v(f)` the Milnor slice reduces to the right-hand side of
  `tailG_eq_milnor`; on `M v(f) < N v(g)`, `rv(P(f)) = c₂ rv(f^M)`, and Lemma 4.4 (`lemma_4_4`, over
  `𝕊₀`) reduces it to the right-hand side of `tailF_eq_milnor`; `zeroLocusC` keeps `Z_g` over `ℂ` for
  that purpose.
* Lemma 6.1 is false for data over `𝕊₀` with rational values (it needs cone value sets): keep `D₀`,
  `h`, `φ` over `ℂ`.

## Sentence for the README (to be added by the coordinating session)

Section 6 (the two tails) is formalized in full: Lemma 6.1 (rescaling, for every tuple `φ` of
functions over `ℂ`; the paper's hypothesis that the `φ_i` have no zeros is not needed) and
Proposition 6.2 (both tails and both attaching identities), for any set `A` and functions `g`, `f`
definable over `ℂ`, with `v(g) > 0` and `v(f) > 0` on `A` as hypotheses where the paper uses them
(they hold on the tube).
