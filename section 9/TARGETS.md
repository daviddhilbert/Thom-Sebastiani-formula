# Section 9 targets

Section 9 (Several powers) of the paper `paper/all-exponent.tex`: the formula for `g^N + P(f)`
(Proposition 9.1) and for the arrangement `g^N + ∑_{2 ≤ i ≤ ℓ} f^{m_i}` of Fichou and Yin
(Lemmas 9.2, 9.3, Theorem 9.4).

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026).

All declarations are in the namespace `AllExponent.Section9`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Proposition 9.1 (i): `P(Y) = ∑ c_i Y^{m_i}`, `M = m_2 < …`; `c_2 ≠ 0`, `P(0) = 0` | `trailingCoeff_ne_zero`, `coeff_zero_eq_zero` | `Basic` | proved |
| Proposition 9.1 (iii): `Q = P / (c_2 Y^M)`, `P = c_2 Y^M Q`, `Q(0) = 1`; `v(Q(x) − 1) > 0` for `v(x) > 0`, and `v(P(x) − c_2 x^M) > v(x^M)` for `v(x) > 0`, `x ≠ 0` | `polyQ`, `eq_C_mul_X_pow_mul_polyQ`, `polyQ_eval_zero`, `polyQ_eval_sub_one_value`, `polyEval_sub_lead_value` | `Basic` | proved |
| `P(f)`, `g^N + P(f)`, `𝒮_{g^N + P(f)}` and its parts | `polyEval`, `polyCompMap`, `polyCompMap_graph_definable`, `sumPolyMap`, `sumPolyMap_graph_definable`, `milnorSumPoly`, `polyPart` | `Basic` | proved |
| Proposition 9.1 (iv): `B^{c_2}_{N,M}`; `B^1_{N,M} = B_{N,M}` | `fPowSliceScaled`, `fPowSliceScaled_value`, `angularInputBc`, `angularInputBc_one` | `Basic` | proved |
| Proposition 9.1 (iii): `B^* = 1 + c_2 U^d Q(f)`; `g^N B^* = g^N + P(f)` on `g ≠ 0`; `C_{q,P}(c; N)`, `{c_2 c^d = −1}`, `K_{q,P}` | `contactMapP`, `contactMapP_graph_definable`, `contactMapP_apply_of_ne_zero`, `contactClassP`, `negOneRootsScaled`, `mem_negOneRootsScaled`, `negOneRootsScaled_one`, `contactTermP` | `Basic` | proved |
| Proof of Proposition 9.1: the decomposition; unequal orders (`T_g`, `T_f`); common order one (`Ψ̇(B^{c_2}_{N,M})`) | `milnorSumPoly_decomposition`, `polyPart_regionLt_gf`, `polyPart_regionLt_fg`, `polyPart_equalSlice` | `PolyTails` | proved |
| Proof of Proposition 9.1: lower common order (`∑_{c_2 c^d = −1} C_{q,P}(c; N)`) | `polyPart_cancelRegion` | `PolyCancel` | proved |
| Proof of Proposition 9.1: the analogue of Lemma 7.3 (b), `Ψ̈(B^{c_2}_{N,M}) = ∑_{c_2 c^d = −1} D_q(c)` | `psiDdot_angularInputBc` | `PolyRadial` | proved |
| Proof of Proposition 9.1 (b): the analogue of Theorem 7.6, `C_{q,P}(c; N) = −D_q(c)` for `c_2 c^d = −1`, assuming that `(g, f)` admits a uniform exact presentation on `Ω_{q,c}` | `contactClassP_eq_neg_dq` | `PolyContact` | proved |
| Proposition 9.1 (a), (b) | `proposition_9_1_a`, `proposition_9_1_b` | `PolyFormula` | proved |
| The arrangement: `∑_{2 ≤ j ≤ i} Y^{m_j}` (least exponent `m_2`, coefficient `1`), `H_i`, `b'_i` | `powSumPoly`, `natTrailingDegree_powSumPoly`, `trailingCoeff_powSumPoly`, `hMap`, `hMap_apply`, `bPrime`, `bPrime_dvd` | `Arrangement` | proved |
| The arrangement: `L_i`, `A_i` | `lClass`, `antidiagSet`, `antidiagSet_definable`, `antidiagSet_subset`, `aClass` | `Arrangement` | proved |
| The arrangement: `ϑ^{(i)}`, `λ_i = m_i/b'_i` | `thetaSeq`, `two_le_thetaSeq_len`, `lam_thetaSeq` | `Arrangement` | proved |
| The arrangement: `S_i`, `B_i` (a leading-term map of type (ii)) | `sliceS`, `sliceS_definable`, `sliceS_subset`, `bLeadingTermMap`, `bClass` | `Arrangement` | proved |
| The arrangement: `B_2 = B_{N,M}` | `thetaSeq_two`, `bClass_two`, `psi_bClass_two` | `Arrangement` | proved |
| `Ψ_{ϑ^{(i)}}(B_i)` as a function of `i` (the terms of Theorem 9.4 (a)) | `psiB` | `Arrangement` | proved |
| Lemma 9.2 (a), (b) | `lemma_9_2_a`, `lemma_9_2_b` | `Iterated` | proved |
| Lemma 9.3 | `lemma_9_3` | `Replace` | proved |
| Theorem 9.4 (a), (b) | `theorem_9_4_a`, `theorem_9_4_b` | `SeveralPowers` | proved |

## Notes

1. **Generality.** As in Sections 5–8, the tube `𝒳` is replaced by any `A ⊆ VF^n` definable over
   `ℂ`, and `g`, `f` by maps definable over `ℂ`. On the tube `g` and `f` vanish at `o`, so
   `v(g) > 0` and `v(f) > 0`; these are the hypotheses `hg`, `hf`
   (`1 < Values.vfValueHom ((g x).val 0)`, zeros allowed), assumed only where the proofs use them.
   Unlike Section 8, `v(f) > 0` is needed: it gives `v(P(f)) = M v(f)` and
   `rv(P(f)) = c_2 rv(f^M)` on `{f ≠ 0}` (`polyEval_sub_lead_value`), for the regions of unequal
   order and of lower common order. Proposition 9.1 (a) and Theorem 9.4 (a) take `hg` and `hf`;
   Proposition 9.1 (b), its analogue of Theorem 7.6 and Theorem 9.4 (b) take `hg` only; Lemmas 9.2
   and 9.3 take neither.
2. **The polynomial `P`.** Proposition 9.1 takes any `P : Polynomial ℂ` with
   `hM : P.natTrailingDegree = M`, `M` a positive integer. These are exactly the paper's
   `P(Y) = ∑_{2 ≤ i ≤ ℓ} c_i Y^{m_i}` with `c_i ∈ ℂ^×` and `M = m_2 < m_3 < … < m_ℓ` (the `m_i` are
   the exponents of the nonzero monomials), with `c_2 = P.trailingCoeff`. Since a `Polynomial`
   combines equal exponents and has no order of terms, this also covers the sentence at the end of
   Section 9 ("Exponents need not be increasing or distinct"), which speaks only of
   Proposition 9.1: so that sentence is formalized as well. It and the sentence after
   Proposition 9.1 are unnumbered prose, not separate targets.
3. **Definitions.** `Q = P / (c_2 Y^M)` is `polyQ P M = C c_2⁻¹ * (P /ₘ X^M)`
   (`eq_C_mul_X_pow_mul_polyQ`, `polyQ_eval_zero`). `C_{q,P}(c; N)` is defined literally as
   `𝒮_{g^N B^*}([g ≠ 0, v(U − c) > 0])` with `B^* = 1 + c_2 U^d Q(f)` and Section 7's
   `U = ratioMap A g f q`; on `{g ≠ 0}`, `g^N B^* = g^N + P(f)` (`contactMapP_apply_of_ne_zero`).
   `B^c_{N,M}` (`angularInputBc`) is `B_{N,M}` with the second label `rv(c f^M)`.
4. **Proposition 9.1 (b)** is stated, as in the paper, for the `c` with `c_2 c^d = −1` (those of
   `K_{q,P}`; the proof uses this condition). For other `c` the identity fails in general (e.g. the
   tube of the origin of `𝔸^2`, `g = x`, `f = y`, `N = M = 1`, `P = c_2 Y`, `c_2 c ≠ −1`:
   `C_{q,P}(c; 1) + D_q(c) = 𝕃`, with `E(g, f) = ∅`).
5. **The arrangement.** The exponents are `m : ℕ → ℕ+`, of which only `m_2, …, m_ℓ` enter, with
   `hm : StrictMonoOn m (Set.Icc 2 ℓ)`; definitions that need the monotonicity (`thetaSeq`, the
   label space of `B_i`) take `hm` and the bounds `2 ≤ i ≤ ℓ`. `ϑ^{(i)}` is a `WeightSeq` of
   length `i` (Section 2), and `lam_thetaSeq` proves the paper's claim `λ_i = m_i / b'_i`. `B_i` is
   the angular class (Section 4's `intAc`) of the leading-term map `(rv(g^N), rv(f^{b'_i}))` on
   `S_i`, of type (ii) with `β = 1/λ_i` and `k = M/b'_i`. Since `ϑ^{(2)} = (1, 1)` holds only
   propositionally (`thetaSeq_two`), "`B_2 = B_{N,M}`" is `bClass_two` (`HEq`) with its
   consequence `psi_bClass_two` for `Ψ̇`, `Ψ̈`, `Ψ`. `psiB` is `Ψ_{ϑ^{(i)}}(B_i)` for `2 ≤ i ≤ ℓ` and
   `0` otherwise, used only in the sum over `2 ≤ i ≤ ℓ` of Theorem 9.4 (a).
6. **Choices.** `W_sl`, `E(g, f)` and `ρ(g, f)` are any choices of Proposition 5.1
   (`IsSliceWallSet`), Proposition 5.3 (`hE`, `hEP`) and (5.6) (`rhoGF`), as in Sections 5–8; the
   sums over `w` run over such a `W_sl`. Theorem 9.4 (b) says that every jump `J_g(w)`, `w > q`,
   and `J_f(w)`, `w ≥ q`, vanishes, `K_{q,P} = 0` and `A_i − L_i = 0` for `2 < i ≤ ℓ`. Lemma 9.3,
   hypothesis (ii), is `AdmitsUniformExactPresentation A g f (omegaSetDef q c)` for every
   `c ∈ negOneRoots d`.
7. **Review.** The statements were reviewed for faithfulness to the paper (19 December 2026): all
   faithful and true; the restriction in Proposition 9.1 (b) and its counterexample confirmed; two
   superfluous hypotheses `v(f) > 0` removed (`milnorSumPoly_decomposition`,
   `polyPart_equalSlice`).
8. **Proofs.** They follow the paper's.
   * `PolyTails`: the four-region decomposition of Section 8 for `g^N + P(f)`; on the regions of
     unequal order the Milnor slices agree with those of `g^N + f^M` (Lemma 4.4 for the constant
     `c_2`), and on the slice `N v(g) = M v(f) = 1` with those of `g^N + c_2 f^M` (Lemma 4.7 (a)).
   * `PolyCancel`: on `N v(g) = M v(f) < 1` the Milnor fiber is the disjoint union over
     `c_2 c^d = −1` of the Milnor slices of `g^N B^*` on the contact sets (the residue of `U` is a
     root of `Y^d + c_2⁻¹`, hence complex).
   * `PolyRadial`: Lemma 4.7 (b), and the antidiagonal locus as the disjoint union of the sets
     `Y^{1/d}_q(c)`, `c_2 c^d = −1`, each of volume `D_q(c)` (Lemma 7.3 (a)).
   * `PolyContact`: the proof of Theorem 7.6, with the Hensel step for `a^N + P(b) = z` (a simple
     residue root `y = 1` of `y^M = 1`, lifted by the multivariate Hensel lemma of the
     special-transformations library) and the radial set `{rv(U) = c, 0 < N v(g) < 1}`.
   * `Iterated`: by induction on the length of the weight sequence, for objects whose first label
     is a free coordinate: each step of Fichou–Yin (5.7) after the first projects the fixed
     coordinate away by a label-preserving bijection, and at `(1, 1)` the fibers at `rv(t)` of
     `Π̇`, `Π̈` are `{φ ≠ rv(t)}` and the whole antidiagonal locus; the first step for `B_i`
     restricts a presentation of `S_i` to `rv(g^N) = −rv(f^M)`.
   * `Replace`: `L_i ⊆ A_i`; over each `Ω_{q,c}`, `c^d = −1`, the uniform exact presentation
     presents both sets by the same `RV`-data (the coordinate `a` of `L_i` is determined by `b`,
     by Hensel's lemma for `a^N = −∑_{j<i} b^{m_j}`), so the volumes agree.
   * `PolyFormula`, `SeveralPowers`: assembly, as in Section 8's `MainFormula`.
