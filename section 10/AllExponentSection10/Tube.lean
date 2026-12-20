import AllExponentSection10.Comparison

/-! # Section 10: Theorem 10.3 and the Main Theorem (d) on the tube

The paper's setting: `X` a complex variety, `o ∈ X(ℂ)`, and regular functions `g`, `f` on `X` that
vanish at `o`. As in Section 8, `X = V(F) ⊆ 𝔸^n` is the affine variety of a family of complex
polynomials `F` (for `F` empty, the affine space), `o` is the origin, `g`, `f` are complex
polynomials, and `tubeC F` is the tube `𝒳`.

* `hMap_polyMapC`, `milnorOpC_hMap_tubeC`: `𝒮_{H_ℓ}` for the maps of the polynomials `g`, `f` on the
  tube is Section 2's `milnorOp` (the motivic Milnor fiber) of the polynomial
  `g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}` on `𝒳`.
* **Theorem 10.3 on the tube** (`theorem_10_3_tube`): for `g(0) = f(0) = 0` there are choices
  `W_sl`, `E(g, f)` of Propositions 5.1 and 5.3, so that, with `ρ(g, f)` of (5.6), the formula of
  [FY, Theorem 5.37] holds for the motivic Milnor fiber of `g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}` whenever
  `m_2 < … < m_ℓ` and `N/m_2 > ρ(g, f)`.
* **Main Theorem (d)** (`main_theorem_d_fy`): Section 8's `main_theorem_d`, with the same data
  `W_sl`, `E(g, f)` and `W = W_sl ∪ W_ex` of (5.6), together with the identification of its reduced
  formula `𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M})` with the formula of
  [FY, Theorem 5.37] for `ℓ = 2`: for `q = N/M` larger than every element of `W`,
  `Ψ(B_{N,M}) = Ψ(∫^ac_{(1,1)}[g_2^N ⊕ f_2^M])`, with the input read as in Remark 10.2. Only
  `g(0) = 0` is used. -/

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

variable {n : ℕ}

/-- `H_ℓ = g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}`, for the maps of complex polynomials `g`, `f`, is the map of
the polynomial `g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}`. -/
theorem hMap_polyMapC (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : MvPolynomial (Fin n) ℂ) (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) :
    hMap (polyMapC A g) (polyMapC A f) N m ℓ =
      polyMapC A (g ^ N + ∑ j ∈ Finset.Icc 2 ℓ, f ^ (m j : ℕ)) := by
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  funext i
  rw [Subsingleton.elim i 0]
  change (hMap (polyMapC A g) (polyMapC A f) N m ℓ a).val 0 =
    MvPolynomial.eval a.val.1
      (DiamondIntegral.Section8.Milnor.fN ambient (g ^ N + ∑ j ∈ Finset.Icc 2 ℓ, f ^ (m j : ℕ)))
  rw [hMap_apply]
  change MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient g) ^ N +
      ∑ j ∈ Finset.Icc 2 ℓ,
        MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient f) ^ (m j : ℕ) = _
  dsimp only [DiamondIntegral.Section8.Milnor.fN]
  simp only [MvPolynomial.eval_map, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_sum]

/-- On the tube, `𝒮_{H_ℓ}` is Section 2's `milnorOp` of the polynomial `g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}`
on `𝒳`, the motivic Milnor fiber of `g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}` at the origin. -/
theorem milnorOpC_hMap_tubeC {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (g f : MvPolynomial (Fin n) ℂ) (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) :
    milnorOpC (tubeC F) (hMap (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N m ℓ) =
      milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
        (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
          (g ^ N + ∑ j ∈ Finset.Icc 2 ℓ, f ^ (m j : ℕ))) := by
  rw [hMap_polyMapC, milnorOpC_tubeC]

/-- **Theorem 10.3**, on the tube. For complex polynomials `g`, `f` on `X = V(F)` with
`g(0) = f(0) = 0`, there are a set `W_sl` of Proposition 5.1 and a set `E(g, f)` of Proposition 5.3
such that, with `ρ(g, f)` of (5.6): for all positive integers `m_2 < m_3 < … < m_ℓ` and `N` with
`N/m_2 > ρ(g, f)`, the inputs `g_i^N ⊕ f_i^{b'_i}`, read as in Remark 10.2, satisfy the two
conditions of [FY, Definition 5.23], and the motivic Milnor fiber of
`g^N + ∑_{2 ≤ j ≤ ℓ} f^{m_j}` at the origin is
`𝒮_{g^N}([Z_f]) + 𝒮_{f^{m_2}} + ∑_{2 < i ≤ ℓ} 𝒮_{f^{m_i}}([Z_{H_{i−1}}])
  − ∑_{2 ≤ i ≤ ℓ} Ψ_{ϑ^{(i)}}(∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}])`,
the formula of [FY, Theorem 5.37]. -/
theorem theorem_10_3_tube {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (g f : MvPolynomial (Fin n) ℂ) (hg : MvPolynomial.constantCoeff g = 0)
    (hf : MvPolynomial.constantCoeff f = 0) :
    ∃ (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)),
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) Wsl ∧
      (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      AdmitsUniformExactPresentation (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
        (omegaOffEDef E) ∧
      ∀ (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ), 2 ≤ ℓ → ∀ hm : StrictMonoOn m (Set.Icc 2 ℓ),
        rhoGF Wsl E < (N : ℚ) / (m 2 : ℚ) →
        (∀ (i : ℕ) (hi : 2 ≤ i) (hiℓ : i ≤ ℓ),
          FYConditions (fyInput (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
            N m ℓ hm i hi hiℓ)) ∧
        milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
            (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
              (g ^ (N : ℕ) + ∑ j ∈ Finset.Icc 2 ℓ, f ^ (m j : ℕ))) =
          milnorOpZero (tubeC F) (powMap (polyMapC (tubeC F) g) N) (polyMapC (tubeC F) f) +
              milnorOpC (tubeC F) (powMap (polyMapC (tubeC F) f) (m 2)) +
              ∑ i ∈ Finset.Icc 3 ℓ, milnorOpZero (tubeC F) (powMap (polyMapC (tubeC F) f) (m i))
                (hMap (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N m (i - 1)) -
            ∑ i ∈ Finset.Icc 2 ℓ,
              psiFY (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N m ℓ hm i := by
  obtain ⟨Wsl, E, hW, hE, hEP⟩ :=
    wallData_exists (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
  refine ⟨Wsl, E, hW, hE, hEP, ?_⟩
  intro N m ℓ hℓ hm hq
  rw [← milnorOpC_hMap_tubeC F g f (N : ℕ) m ℓ]
  exact theorem_10_3 (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
    (polyMapC_value_pos F g hg) (polyMapC_value_pos F f hf) hW hE hEP N m ℓ hℓ hm hq

/-- **Main Theorem (d)**, with the identification of Section 10. For complex polynomials `g`, `f` on
`X = V(F)` with `g(0) = 0`, take the data of the Main Theorem (c): a set `W_sl` of Proposition 5.1, a
set `E(g, f)` of Proposition 5.3, and the set `W = W_sl ∪ W_ex` of (5.6), again a set of walls, off
which the contact terms vanish. Whenever `q = N/M` is larger than every element of `W`:
* all corrections vanish (as in `main_theorem_d`);
* the input `g_2^N ⊕ f_2^M` of [FY, Theorem 5.37] for `ℓ = 2`, read as in Remark 10.2, satisfies the
  two conditions of [FY, Definition 5.23];
* `Ψ(B_{N,M}) = Ψ(∫^ac_{(1,1)}[g_2^N ⊕ f_2^M])`;
* (1.1) is the local Thom–Sebastiani formula of [FY, Theorem 5.37] for `ℓ = 2`:
  `𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(∫^ac_{(1,1)}[g_2^N ⊕ f_2^M])`. -/
theorem main_theorem_d_fy {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (g f : MvPolynomial (Fin n) ℂ) (hg : MvPolynomial.constantCoeff g = 0) :
    ∃ (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)),
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) Wsl ∧
      (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      AdmitsUniformExactPresentation (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
        (omegaOffEDef E) ∧
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) (wallsAll Wsl E) ∧
      (∀ q : ℚ, 0 < q → q ∉ wallsAll Wsl E → ∀ d : ℕ+,
        contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) q d = 0) ∧
      ∀ N M : ℕ+, (∀ w ∈ wallsAll Wsl E, w < (N : ℚ) / M) →
        (∑ᶠ (w : ℚ) (_ : (N : ℚ) / M < w),
              Rm N (jumpG (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
                (mapCToS0 (polyMapC (tubeC F) f)) w) = 0 ∧
          ∑ᶠ (w : ℚ) (_ : (N : ℚ) / M ≤ w),
              Rm M (jumpF (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
                (mapCToS0 (polyMapC (tubeC F) f)) w) = 0 ∧
          contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) ((N : ℚ) / M)
            (Nat.gcd N M) = 0) ∧
        FYConditions (fyInputTwo (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M) ∧
        psiConv WeightSeq.oneOne le_rfl
            (angularInputB (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M) =
          psiConv WeightSeq.oneOne le_rfl
            (fyIntAc (fyInputTwo (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M)) ∧
        milnorSumPow (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M =
          milnorOpZero (tubeC F) (powMap (polyMapC (tubeC F) g) N) (polyMapC (tubeC F) f) +
              milnorOpC (tubeC F) (powMap (polyMapC (tubeC F) f) M) -
            psiConv WeightSeq.oneOne le_rfl
              (fyIntAc (fyInputTwo (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M)) := by
  obtain ⟨Wsl, E, hWsl, hE, hEP, hW, hK, hmain⟩ := main_theorem_d F g f hg
  refine ⟨Wsl, E, hWsl, hE, hEP, hW, hK, fun N M hgt => ?_⟩
  obtain ⟨hvan, hform⟩ := hmain N M hgt
  have hqEx : (N : ℚ) / (M : ℚ) ∉ wallsEx E := fun hmem =>
    lt_irrefl _ (hgt _ (Finset.mem_union_right _ hmem))
  have hFY := remark_10_2_d (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) hE hEP N M hqEx
  have hPsi := hFY.2.2.2.symm
  exact ⟨hvan, hFY.1, hPsi, hform.trans (by rw [hPsi])⟩

end AllExponent.Section10
