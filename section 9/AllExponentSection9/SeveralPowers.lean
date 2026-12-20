import AllExponentSection9.PolyFormula
import AllExponentSection9.Iterated
import AllExponentSection9.Replace

/-! # Section 9: several powers (Theorem 9.4)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` (in the paper, the tube `𝒳` and the functions
`g`, `f`), positive integers `M = m_2 < m_3 < … < m_ℓ` and `N`, `q = N/m_2`, `d = gcd(N, m_2)`,
`H_ℓ = g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}` and `P(Y) = ∑_{2 ≤ j ≤ ℓ} Y^{m_j}`:

* **Theorem 9.4 (a)** (`theorem_9_4_a`):
  `𝒮_{H_ℓ} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} + ∑_{2 < i ≤ ℓ} L_i − ∑_{2 ≤ i ≤ ℓ} Ψ_{ϑ^{(i)}}(B_i)
    + ∑_{w > q} R_N J_g(w) − ∑_{w ≥ q} R_M J_f(w) + K_{q,P} + ∑_{2 < i ≤ ℓ} (A_i − L_i)`;
* **Theorem 9.4 (b)** (`theorem_9_4_b`): all the terms of the second line vanish if
  `N/m_2 > ρ(g, f)`.

As in Section 8, the sums over `w` run over any set of walls `W` of Proposition 5.1, and `E(g, f)`,
`W_sl`, `ρ(g, f)` are any choices of Proposition 5.1, Proposition 5.3 and (5.6). The hypotheses
`v(g) > 0`, `v(f) > 0` hold on the tube.

Proof (the paper's). By Proposition 9.1 (a) with `c_i = 1`, `𝒮_{H_ℓ}` is given by the formula of
Theorem 8.1 with `K_q(d)` replaced by `K_{q,P}`; by Lemma 9.2 (a) and `B_2 = B_{N,M}`,
`−Ψ(B_2) = −∑_{2 ≤ i ≤ ℓ} Ψ_{ϑ^{(i)}}(B_i) + ∑_{2 < i ≤ ℓ} L_i + ∑_{2 < i ≤ ℓ} (A_i − L_i)`. (b)
follows from Propositions 5.1 and 9.1 (b) and Lemma 9.3. -/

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

private theorem angularInputBc_eq_of_eq_one (N M : ℕ+) {c : ℂ} (hc : c ≠ 0) (hc1 : c = 1) :
    angularInputBc A g f N M c hc = angularInputB A g f N M := by
  subst hc1
  exact angularInputBc_one A g f N M

/-- **Theorem 9.4 (a).** Let `M = m_2 < m_3 < … < m_ℓ` and `N` be positive integers, `q = N/M`,
`H_ℓ = g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}` and `P(Y) = ∑_{2 ≤ j ≤ ℓ} Y^{m_j}`. If `v(g) > 0` and `v(f) > 0`
on `A`, then
`𝒮_{H_ℓ} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} + ∑_{2 < i ≤ ℓ} L_i − ∑_{2 ≤ i ≤ ℓ} Ψ_{ϑ^{(i)}}(B_i)
  + ∑_{w > q} R_N J_g(w) − ∑_{w ≥ q} R_M J_f(w) + K_{q,P} + ∑_{2 < i ≤ ℓ} (A_i − L_i)`,
the sums over `w` running over a set of walls `W` of Proposition 5.1. -/
theorem theorem_9_4_a (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hm : StrictMonoOn m (Set.Icc 2 ℓ))
    {W : Finset ℚ} (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    milnorOpC A (hMap g f N m ℓ) =
      milnorOpZero A (powMap g N) f + milnorOpC A (powMap f (m 2)) +
                ∑ i ∈ Finset.Icc 3 ℓ, lClass A g f N m i -
              ∑ i ∈ Finset.Icc 2 ℓ, psiB A g f N m ℓ hm i +
            ∑ w ∈ W.filter (fun w => (N : ℚ) / (m 2 : ℚ) < w),
              Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) -
          ∑ w ∈ W.filter (fun w => (N : ℚ) / (m 2 : ℚ) ≤ w),
            Rm (m 2) (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) +
        contactTermP A g f N (m 2) (powSumPoly m ℓ) +
      ∑ i ∈ Finset.Icc 3 ℓ, (aClass A g f N m i - lClass A g f N m i) := by
  have hdeg : (powSumPoly m ℓ).natTrailingDegree = (m 2 : ℕ) := natTrailingDegree_powSumPoly hℓ hm
  have hprop := proposition_9_1_a A g f hg hf N (m 2) hdeg hW
  rw [angularInputBc_eq_of_eq_one A g f N (m 2) (trailingCoeff_ne_zero hdeg)
    (trailingCoeff_powSumPoly hℓ hm)] at hprop
  have hIcc : Finset.Icc 2 ℓ = insert 2 (Finset.Icc 3 ℓ) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2_not_mem : (2 : ℕ) ∉ Finset.Icc 3 ℓ := by
    simp
  have hpsi2 :
      psiB A g f N m ℓ hm 2 = psiConv WeightSeq.oneOne le_rfl (angularInputB A g f N (m 2)) := by
    unfold psiB
    rw [dite_eq_left ⟨le_rfl, hℓ⟩]
    exact (psi_bClass_two A g f N m ℓ hm hℓ).2.2
  have hpsi_tail :
      ∑ i ∈ Finset.Icc 3 ℓ, psiB A g f N m ℓ hm i = ∑ i ∈ Finset.Icc 3 ℓ, aClass A g f N m i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi3, hiℓ⟩
    unfold psiB
    rw [dite_eq_left ⟨by omega, hiℓ⟩]
    exact lemma_9_2_a A g f N m ℓ hm i hi3 hiℓ
  have hpsi_sum :
      ∑ i ∈ Finset.Icc 2 ℓ, psiB A g f N m ℓ hm i =
        psiConv WeightSeq.oneOne le_rfl (angularInputB A g f N (m 2)) +
          ∑ i ∈ Finset.Icc 3 ℓ, aClass A g f N m i := by
    rw [hIcc, Finset.sum_insert h2_not_mem, hpsi2, hpsi_tail]
  change milnorSumPoly A g f N (powSumPoly m ℓ) = _
  rw [hprop, hpsi_sum, Finset.sum_sub_distrib]
  abel

/-- **Theorem 9.4 (b).** If `N/m_2 > ρ(g, f)` (for a set `W_sl` of Proposition 5.1, a set `E(g, f)`
of Proposition 5.3 and `ρ(g, f)` of (5.6)) and `v(g) > 0` on `A`, all the terms of the second line of
(a) vanish: every jump `J_g(w)` with `w > q` and every jump `J_f(w)` with `w ≥ q` is `0`,
`K_{q,P} = 0`, and `A_i − L_i = 0` for `2 < i ≤ ℓ`. -/
theorem theorem_9_4_b (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    {Wsl : Finset ℚ} {E : Finset (ℚ × ℂ)}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) Wsl)
    (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hm : StrictMonoOn m (Set.Icc 2 ℓ))
    (hq : rhoGF Wsl E < (N : ℚ) / (m 2 : ℚ)) :
    (∀ w : ℚ, (N : ℚ) / (m 2 : ℚ) < w → jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w = 0) ∧
      (∀ w : ℚ, (N : ℚ) / (m 2 : ℚ) ≤ w → jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w = 0) ∧
      contactTermP A g f N (m 2) (powSumPoly m ℓ) = 0 ∧
      ∀ i : ℕ, 3 ≤ i → i ≤ ℓ → aClass A g f N m i - lClass A g f N m i = 0 := by
  have hrho0 : (0 : ℚ) ≤ rhoGF Wsl E :=
    Finset.le_max' (insert 0 (wallsAll Wsl E)) 0 (Finset.mem_insert_self _ _)
  have hq0 : (0 : ℚ) < (N : ℚ) / (m 2 : ℚ) := lt_of_le_of_lt hrho0 hq
  have hle_Wsl : ∀ w ∈ Wsl, w ≤ rhoGF Wsl E := fun w hw =>
    Finset.le_max' (insert 0 (wallsAll Wsl E)) w
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
  have hqEx : (N : ℚ) / (m 2 : ℚ) ∉ wallsEx E := fun hmem =>
    not_le_of_gt hq
      (Finset.le_max' (insert 0 (wallsAll Wsl E)) ((N : ℚ) / (m 2 : ℚ))
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)))
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_, fun i hi hiℓ => ?_⟩
  · have hwW : w ∉ Wsl := fun hmem => not_le_of_gt (hq.trans hw) (hle_Wsl w hmem)
    exact jumpG_eq_zero_of_not_mem (setCToS0 A) (mapCToS0 g) (mapCToS0 f) hW (hq0.trans hw) hwW
  · have hwW : w ∉ Wsl := fun hmem => not_le_of_gt (lt_of_lt_of_le hq hw) (hle_Wsl w hmem)
    exact jumpF_eq_zero_of_not_mem (setCToS0 A) (mapCToS0 g) (mapCToS0 f) hW
      (lt_of_lt_of_le hq0 hw) hwW
  · exact (proposition_9_1_b A g f hg hE hEP N (m 2) (natTrailingDegree_powSumPoly hℓ hm)).2 hqEx
  · refine sub_eq_zero.mpr (lemma_9_3 A g f N m ℓ hm i hi hiℓ fun c _ => ?_)
    have hqc : ((N : ℚ) / (m 2 : ℚ), c) ∉ E := fun hmem =>
      hqEx (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
    exact admits_omegaSet_of_not_mem A g f hE hEP hq0 hqc

end AllExponent.Section9
