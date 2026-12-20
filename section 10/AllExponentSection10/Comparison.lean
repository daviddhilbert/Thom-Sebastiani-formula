import AllExponentSection10.Inputs

/-! # Section 10: Theorem 10.3 (the formula of Fichou and Yin)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` (in the paper, the tube `𝒳` and the functions
`g`, `f`), positive integers `m_2 < m_3 < … < m_ℓ` and `N` with `N/m_2 > ρ(g, f)`, and
`H_i = g^N + ∑_{2 ≤ j ≤ i} f^{m_j}`:

* **Theorem 10.3** (`theorem_10_3`), the section-free form of [FY, Theorem 5.37] with the inputs
  corrected as in Remark 10.2:
  `𝒮_{H_ℓ} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^{m_2}} + ∑_{2 < i ≤ ℓ} 𝒮_{f^{m_i}}([Z_{H_{i−1}}])
    − ∑_{2 ≤ i ≤ ℓ} Ψ_{ϑ^{(i)}}(∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}])`,
  the formula of [FY, Theorem 5.37]; the inputs satisfy the two conditions of [FY, Definition 5.23].
  It holds without [FY, Hypothesis 5.35]: `N/m_2 > ρ(g, f)` suffices, with no condition on
  `m_3, …, m_ℓ` and no coprimality assumption.

As in Section 9, `W_sl`, `E(g, f)` and `ρ(g, f)` are any choices of Proposition 5.1,
Proposition 5.3 and (5.6) (`wallData_exists`), and the hypotheses `v(g) > 0`, `v(f) > 0` hold on the
tube.

Proof (the paper's). By Theorem 9.4 (b), all the terms in the second line of Theorem 9.4 (a) vanish,
and Proposition 10.1 (Remark 10.2) identifies `Ψ_{ϑ^{(i)}}(B_i)` with the corresponding term. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section10

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8 AllExponent.Section9

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- `Ψ_{ϑ^{(i)}}(∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}])` for `2 ≤ i ≤ ℓ` (and `0` for the other `i`,
which only occur outside the sums of Theorem 10.3), with the input read as in Remark 10.2. -/
def psiFY (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ) : KMuHatVar :=
  if h : 2 ≤ i ∧ i ≤ ℓ then
    psiConv (thetaSeq m ℓ hm i h.1 h.2) (two_le_thetaSeq_len m ℓ hm i h.1 h.2)
      (fyIntAc (fyInput A g f N m ℓ hm i h.1 h.2))
  else 0

/-- **Theorem 10.3.** Let `m_2 < m_3 < … < m_ℓ` and `N` be positive integers with
`N/m_2 > ρ(g, f)` (for a set `W_sl` of Proposition 5.1, a set `E(g, f)` of Proposition 5.3 and
`ρ(g, f)` of (5.6)), and suppose `v(g) > 0` and `v(f) > 0` on `A`. Then the inputs
`g_i^N ⊕ f_i^{b'_i}`, read as in Remark 10.2, satisfy the two conditions of [FY, Definition 5.23],
and
`𝒮_{g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^{m_2}} + ∑_{2 < i ≤ ℓ} 𝒮_{f^{m_i}}([Z_{H_{i−1}}])
  − ∑_{2 ≤ i ≤ ℓ} Ψ_{ϑ^{(i)}}(∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}])`,
the formula of [FY, Theorem 5.37], in its section-free form, with the inputs corrected as in
Remark 10.2, for `A`, `g`, `f` definable over `ℂ`. -/
theorem theorem_10_3 (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    {Wsl : Finset ℚ} {E : Finset (ℚ × ℂ)}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) Wsl)
    (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hm : StrictMonoOn m (Set.Icc 2 ℓ))
    (hq : rhoGF Wsl E < (N : ℚ) / (m 2 : ℚ)) :
    (∀ (i : ℕ) (hi : 2 ≤ i) (hiℓ : i ≤ ℓ), FYConditions (fyInput A g f N m ℓ hm i hi hiℓ)) ∧
      milnorOpC A (hMap g f N m ℓ) =
        milnorOpZero A (powMap g N) f + milnorOpC A (powMap f (m 2)) +
            ∑ i ∈ Finset.Icc 3 ℓ, milnorOpZero A (powMap f (m i)) (hMap g f N m (i - 1)) -
          ∑ i ∈ Finset.Icc 2 ℓ, psiFY A g f N m ℓ hm i := by
  have hqEx : (N : ℚ) / (m 2 : ℚ) ∉ wallsEx E := by
    intro hmem
    exact not_le_of_gt hq (Finset.le_max' (insert 0 (wallsAll Wsl E)) ((N : ℚ) / (m 2 : ℚ))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)))
  have hInput := remark_10_2_c A g f hE hEP N m ℓ hm hqEx
  refine ⟨fun i hi hiℓ => (hInput i hi hiℓ).1, ?_⟩
  have hPsi : ∑ i ∈ Finset.Icc 2 ℓ, psiB A g f N m ℓ hm i =
      ∑ i ∈ Finset.Icc 2 ℓ, psiFY A g f N m ℓ hm i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiIcc := Finset.mem_Icc.mp hi
    simp only [psiB, psiFY, dite_eq_left hiIcc]
    exact (hInput i hiIcc.1 hiIcc.2).2.2.2.symm
  obtain ⟨hG, hF, hContact, hClass⟩ := theorem_9_4_b A g f hg hW hE hEP N m ℓ hℓ hm hq
  have hSumG :
      ∑ w ∈ Wsl.filter (fun w => (N : ℚ) / (m 2 : ℚ) < w),
        Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [hG w (Finset.mem_filter.mp hw).2, map_zero]
  have hSumF :
      ∑ w ∈ Wsl.filter (fun w => (N : ℚ) / (m 2 : ℚ) ≤ w),
        Rm (m 2) (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [hF w (Finset.mem_filter.mp hw).2, map_zero]
  have hSumClass : ∑ i ∈ Finset.Icc 3 ℓ, (aClass A g f N m i - lClass A g f N m i) = 0 :=
    Finset.sum_eq_zero fun i hi => hClass i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hFormula := theorem_9_4_a A g f hg hf N m ℓ hℓ hm hW
  simp only [hSumG, hSumF, hContact, hSumClass, hPsi, add_zero, sub_zero] at hFormula
  simpa only [lClass] using hFormula

end AllExponent.Section10
