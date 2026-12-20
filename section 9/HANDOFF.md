# Section 9 hand-over

## Conventions (all sections)

* Library `AllExponentSection9` in this folder, root module `AllExponentSection9`, namespace
  `AllExponent.Section9`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection9.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 9

Data over `ℂ` as in Sections 6-8: `A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace n 0)`,
maps `g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace 1))`, `N : ℕ+`.

* `Basic` (a polynomial `P` in `f`): `polyEval P x = P(x)` (`P : Polynomial ℂ`, through
  `ℂ ⊆ VF`), `polyCompMap h P = P ∘ h`, `sumPolyMap g f N P = g^N + P(f)` (maps over `ℂ`),
  `milnorSumPoly A g f N P = 𝒮_{g^N + P(f)}`, `polyPart` (its part on a subset over `𝕊₀`);
  `polyQ P M = Q`; `angularInputBc A g f N M c hc = B^c_{N,M}` (`angularInputBc_one`:
  `B^1_{N,M} = B_{N,M}`); `negOneRootsScaled d c₂ = {c₂ c^d = −1}` (`negOneRootsScaled_one`);
  `contactMapP` (`g^N B^*`), `contactClassP A g f N M P c = C_{q,P}(c; N)`,
  `contactTermP A g f N M P = K_{q,P}`. The polynomial is any `P` with
  `hM : P.natTrailingDegree = M` (`M : ℕ+`); `c_2 = P.trailingCoeff` (`trailingCoeff_ne_zero hM`).
  Valuation lemmas: `polyQ_eval_sub_one_value`, `polyEval_sub_lead_value`.
* `PolyFormula`: `proposition_9_1_a` (hypotheses `hg`, `hf`: `v(g) > 0`, `v(f) > 0` on `A`; sums
  over any `W` with `IsSliceWallSet`), `proposition_9_1_b` (hypothesis `hg`; `c` with
  `c_2 c^d = −1`). Supporting: `milnorSumPoly_decomposition`, `polyPart_regionLt_gf`,
  `polyPart_regionLt_fg`, `polyPart_equalSlice` (`PolyTails`), `polyPart_cancelRegion`
  (`PolyCancel`), `psiDdot_angularInputBc` (`PolyRadial`), `contactClassP_eq_neg_dq`
  (`PolyContact`).
* `Arrangement` (the arrangement of Fichou and Yin; `m : ℕ → ℕ+`,
  `hm : StrictMonoOn m (Set.Icc 2 ℓ)`): `powSumPoly m i = ∑_{2 ≤ j ≤ i} Y^{m_j}`
  (`natTrailingDegree_powSumPoly`, `trailingCoeff_powSumPoly`), `hMap g f N m i = H_i`
  (`hMap_apply`), `bPrime m i = b'_i`, `lClass A g f N m i = L_i`, `antidiagSet`,
  `aClass A g f N m i = A_i`, `thetaSeq m ℓ hm i hi hiℓ = ϑ^{(i)}` (a `WeightSeq` of length `i`;
  `lam_thetaSeq`: `λ_i = m_i / b'_i`), `sliceS A g f N m i = S_i` (over `𝕊₀`),
  `bLeadingTermMap`, `bClass A g f N m ℓ hm i hi hiℓ = B_i`, `thetaSeq_two`, `bClass_two` (`HEq`
  with `angularInputB A g f N (m 2)`), `psi_bClass_two`, `psiB` (`Ψ_{ϑ^{(i)}}(B_i)` for
  `2 ≤ i ≤ ℓ`, `0` otherwise).
* `Iterated`: `lemma_9_2_a`, `lemma_9_2_b`; `Replace`: `lemma_9_3`.
* `SeveralPowers`: `theorem_9_4_a` (hypotheses `hg`, `hf`, `hℓ : 2 ≤ ℓ`, `hm`; `𝒮_{H_ℓ}` is
  `milnorOpC A (hMap g f N m ℓ)`), `theorem_9_4_b` (hypothesis `hg`; `W_sl`, `E`, `ρ(g, f)` as in
  Section 8's `theorem_8_1_d`).

## Notes for later sections

* Section 10 (comparison with Fichou–Yin, Theorem 5.37, for several powers): Theorem 9.4 is stated
  for any `A` and `g`, `f` over `ℂ` with `v(g) > 0` and `v(f) > 0`; no tube versions were added. On
  the tube `tubeC F` of Section 8, both hypotheses come from Section 8's `polyMapC_value_pos`
  (`g(0) = 0` and `f(0) = 0`; unlike the Main Theorem of Section 8, Section 9 needs `f(0) = 0`), and
  `milnorOpC (tubeC F) (hMap (polyMapC _ g) (polyMapC _ f) N m ℓ)` must be identified with Section 2's
  `milnorOp` of the polynomial `g^N + ∑_j f^{m_j}` on the tube, as Section 8's
  `milnorSumPow_polyMapC`, `milnorSumPow_tubeC` do for `g^N + f^M`. The terms to compare with
  Fichou–Yin are `L_i` (`lClass`), `Ψ_{ϑ^{(i)}}(B_i)` (`psiB`, `bClass`, with the weight sequences
  `thetaSeq`), and `B_2 = B_{N,M}` (`bClass_two`, `psi_bClass_two`). The set of walls `W` is
  supplied, for (b), by Section 5's `wallData_exists`.
* Theorem 9.4 (b) needs only `v(g) > 0`; Proposition 9.1 (b) is stated for `c` with
  `c_2 c^d = −1` (the paper's (b) needs this precision).
* Upstream modules imported by Section 9 beyond the earlier sections (all prebuilt):
  `Section7.GeneralizedHensel` (special-transformations), `«section 2».Henselianity`
  (diamond-integral), `FubiniTheorems.Fubini.NativeVFPullbackValues`,
  `FubiniTheorems.Prerequisites.Grothendieck.GammaGroundConstants`.
* Reusable private tools (removing `private` changes no statement): the free-first-label induction
  through the steps of Fichou–Yin (5.7) in `Iterated.lean` (`FreeFirst`, `FreeFirst.step`,
  `iterated_freeFirst_values`, `iterated_antidiagonal_values`), the volume of a set presented by a
  uniform exact presentation (`volume_presentation`, and `volume_eq_of_drop_first` for a set where
  the first exact coordinate is determined by the second, in `Replace.lean`; the analogue for the
  Milnor slice of `g^N B^*` in `PolyContact.lean`), and the residue roots of `Y^d + c₂⁻¹` (`exists_scaledRoot_of_value_pos` in
  `PolyCancel.lean`).

## Sentence for the README (to be added by the coordinating session)

Section 9 (several powers) is formalized in full: Proposition 9.1 (the formula for `g^N + P(f)`
for every complex polynomial `P` without constant term, with the contact classes `C_{q,P}(c; N)` and
their cancellation for `c_2 c^d = −1` off the exceptional pairs), the arrangement of Fichou and Yin
(the weight sequences `ϑ^{(i)}`, the classes `B_i` with `B_2 = B_{N,M}`), Lemma 9.2 (the iterated
convolutions `Ψ_{ϑ^{(i)}}(B_i) = A_i`), Lemma 9.3 (`A_i = L_i` under uniform exact presentations)
and Theorem 9.4 (a), (b), for any set `A` and functions `g`, `f` definable over `ℂ` with
`v(g) > 0` and `v(f) > 0` on `A` (true on the tube) where the proofs use them.
