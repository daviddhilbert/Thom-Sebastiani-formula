import AllExponentSection9.PolyTails
import AllExponentSection9.PolyCancel
import AllExponentSection9.PolyRadial
import AllExponentSection9.PolyContact

/-! # Section 9: a polynomial in the second function (Proposition 9.1)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` (in the paper, the tube `𝒳` and the functions
`g`, `f`), a positive integer `N` and a complex polynomial `P(Y) = ∑_{2 ≤ i ≤ ℓ} c_i Y^{m_i}` with
`c_i ∈ ℂ^×` and `M = m_2 < m_3 < … < m_ℓ` (any `P` with `P.natTrailingDegree = M ≥ 1`; then
`c_2 = P.trailingCoeff`), with `q = N/M` and `d = gcd(N, M)`:

* **Proposition 9.1 (a)** (`proposition_9_1_a`):
  `𝒮_{g^N + P(f)} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B^{c_2}_{N,M}) + ∑_{w > q} R_N J_g(w)
    − ∑_{w ≥ q} R_M J_f(w) + K_{q,P}`;
* **Proposition 9.1 (b)** (`proposition_9_1_b`): `C_{q,P}(c; N) + D_q(c) = 0` whenever
  `c_2 c^d = −1` and `(q, c) ∉ E(g, f)`; in particular `K_{q,P} = 0` if `q ∉ W_ex`.

As in Section 8, the sums run over any set of walls `W` of Proposition 5.1 (`IsSliceWallSet`), and
`E(g, f)` is any set of Proposition 5.3. On the tube, `g` and `f` vanish at `o`, so `v(g) > 0` and
`v(f) > 0`: these are the hypotheses `hg`, `hf`, used where the proof uses them (`v(f) > 0` gives
`v(P(f)) = M v(f)` and `rv(P(f)) = c_2 rv(f^M)` on `{f ≠ 0}`, since `Q(0) = 1`; `v(g) > 0` is used for
`T_f` and for the cancellation of Theorem 7.6). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section9

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- **Proposition 9.1 (a).** Let `P` be a complex polynomial with least exponent `M`
(`P.natTrailingDegree = M`) and trailing coefficient `c_2`, `q = N/M`. If `v(g) > 0` and `v(f) > 0`
on `A`, then
`𝒮_{g^N + P(f)} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B^{c_2}_{N,M}) + ∑_{w > q} R_N J_g(w)
  − ∑_{w ≥ q} R_M J_f(w) + K_{q,P}`,
the sums running over a set of walls `W` of Proposition 5.1 (the jumps vanish off `W`). -/
theorem proposition_9_1_a (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M)
    {W : Finset ℚ} (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    milnorSumPoly A g f N P =
      milnorOpZero A (powMap g N) f + milnorOpC A (powMap f M) -
            psiConv WeightSeq.oneOne le_rfl
              (angularInputBc A g f N M P.trailingCoeff (trailingCoeff_ne_zero hM)) +
          ∑ w ∈ W.filter (fun w => (N : ℚ) / M < w),
            Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) -
        ∑ w ∈ W.filter (fun w => (N : ℚ) / M ≤ w),
          Rm M (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) +
        contactTermP A g f N M P := by
  rw [milnorSumPoly_decomposition A g f N M hM,
    polyPart_regionLt_gf A g f hf N M hM,
    polyPart_regionLt_fg A g f hf N M hM,
    polyPart_equalSlice A g f N M hM,
    polyPart_cancelRegion A g f hf N M hM,
    proposition_6_2_a_g A g f N M hW,
    proposition_6_2_a_f A g f hg N M hW]
  unfold contactTermP
  rw [Finset.sum_add_distrib,
    ← psiDdot_angularInputBc A g f N M P.trailingCoeff (trailingCoeff_ne_zero hM),
    psiConv, AddMonoidHom.sub_apply]
  abel

/-- **Proposition 9.1 (b).** Let `E = E(g, f)` be a set of Proposition 5.3, `W_ex = pr₁ E`,
`q = N/M`, `d = gcd(N, M)` and `c_2` the trailing coefficient of `P`. If `v(g) > 0` on `A`, then
`C_{q,P}(c; N) + D_q(c) = 0` for every `c` with `c_2 c^d = −1` and `(q, c) ∉ E`; in particular
`K_{q,P} = 0` if `q ∉ W_ex`. -/
theorem proposition_9_1_b (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) :
    (∀ c : ℂ, P.trailingCoeff * c ^ Nat.gcd N M = -1 → ((N : ℚ) / M, c) ∉ E →
        contactClassP A g f N M P c + dq A g f ((N : ℚ) / M) c = 0) ∧
      ((N : ℚ) / M ∉ wallsEx E → contactTermP A g f N M P = 0) := by
  have hq : (0 : ℚ) < (N : ℚ) / M := by positivity
  have h1 : ∀ c : ℂ, P.trailingCoeff * c ^ Nat.gcd N M = -1 → ((N : ℚ) / M, c) ∉ E →
      contactClassP A g f N M P c + dq A g f ((N : ℚ) / M) c = 0 := by
    intro c hc hqc
    have hP : AdmitsUniformExactPresentation A g f (omegaSetDef ((N : ℚ) / M) c) :=
      admits_omegaSet_of_not_mem A g f hE hEP hq hqc
    rw [contactClassP_eq_neg_dq A g f hg N M hM c hc hP, neg_add_cancel]
  refine ⟨h1, fun hqW => ?_⟩
  unfold contactTermP
  apply Finset.sum_eq_zero
  intro c hc
  have hd : 0 < Nat.gcd N M := Nat.gcd_pos_of_pos_left M N.pos
  have hroot : P.trailingCoeff * c ^ Nat.gcd N M = -1 :=
    (mem_negOneRootsScaled hd (trailingCoeff_ne_zero hM) c).mp hc
  have hqc : ((N : ℚ) / M, c) ∉ E := fun he =>
    hqW (Finset.mem_image.mpr ⟨((N : ℚ) / M, c), he, rfl⟩)
  exact h1 c hroot hqc

end AllExponent.Section9
