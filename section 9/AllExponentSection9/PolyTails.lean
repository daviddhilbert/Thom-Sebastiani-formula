import AllExponentSection9.Basic

/-! # Section 9: the decomposition of the Milnor fiber of `g^N + P(f)`

As in the proof of Theorem 8.1, the Milnor fiber `{x ∈ A : rv(g^N + P(f)) = rv(t)}` is cut by
comparing `N v(g)` and `M v(f)` (with `v(0) = ∞`), where `M` is the least exponent of `P`. Where
`v(f) > 0` (on the whole of `A` when `f` vanishes at `o` on the tube; automatically on the slice
and on the region `N v(g) = M v(f) > 1`), `Q(0) = 1` gives `v(P(f)) = M v(f)` and
`rv(P(f)) = c_2 rv(f^M)` on `{f ≠ 0}` (proof of Proposition 9.1), and:

* `milnorSumPoly_decomposition`: `𝒮_{g^N + P(f)}` is the sum of its parts on `N v(g) < M v(f)`,
  `M v(f) < N v(g)`, `N v(g) = M v(f) = 1` and `N v(g) = M v(f) < 1` (the region
  `N v(g) = M v(f) > 1` does not meet the Milnor fiber);
* `polyPart_regionLt_gf`, `polyPart_regionLt_fg`: the unequal orders contribute the tails `T_g`,
  `T_f` of `g^N + f^M` (Section 6), the constant `c_2` being immaterial by Lemma 4.4;
* `polyPart_equalSlice`: common order one contributes `Ψ̇(B^{c_2}_{N,M})`, by Lemma 4.7 (a) applied
  to `h₁ = g^N` and `h₂ = c_2 f^M`, since off the antidiagonal
  `rv(g^N + P(f)) = rv(g^N) + c_2 rv(f^M)`. -/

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

/-! ## Valuation, leading-term, and Milnor-slice helpers -/

private theorem one_lt_value_tElem : 1 < Values.vfValueHom tElem := by
  have h : (1 : GammaU) < tVal := by
    rw [← DiamondIntegral.Section8.Hm.qpow_zero' ambient, ← ratVal_one]
    exact (DiamondIntegral.Section8.Hm.qpow_lt_iff ambient).mpr zero_lt_one
  rw [← DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient]
  exact h

private theorem tElem_ne_zero : tElem ≠ 0 := by
  intro h
  have hv : tVal.val = Values.infinity := by
    rw [DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient]
    change Values.vfValueHom tElem = Values.infinity
    rw [h, map_zero, ← Values.infinity_eq_zero]
  exact tVal.property hv

private theorem one_lt_vfValue_of_pow {x : VFU} {m : ℕ} (h : 1 < Values.vfValueHom (x ^ m)) :
    1 < Values.vfValueHom x := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, ← Values.infinity_eq_zero]
    exact one_lt_value_tElem.trans_le (Values.le_infinity _)
  · let γ : GammaU := ⟨Values.vfValueHom x, by
      intro hv
      exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))⟩
    have hpow : Values.vfValueHom (x ^ m) = (γ ^ m).val :=
      (map_pow Values.vfValueHom x m).trans (map_pow Values.gammaValHom γ m).symm
    have hγm : (1 : GammaU) < γ ^ m := by
      change (1 : Values.GammaTop (M := 𝕌)) < (γ ^ m).val
      rwa [← hpow]
    have hle_pow : ∀ k : ℕ, γ ≤ 1 → γ ^ k ≤ 1 := by
      intro k hle
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        calc γ ^ k * γ ≤ 1 * 1 := mul_le_mul' ih hle
          _ = 1 := mul_one 1
    have hγ : (1 : GammaU) < γ := by
      by_contra hnot
      exact (not_lt_of_ge (hle_pow m (not_lt.mp hnot))) hγm
    exact hγ

private theorem cVF_ne_zero {c : ℂ} (hc : c ≠ 0) : cVF c ≠ 0 :=
  fun h => hc ((DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).injective
    (h.trans (map_zero _).symm))

private theorem polyEval_zero {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M) :
    polyEval P 0 = 0 := by
  rw [polyEval, Polynomial.eval₂_at_zero, coeff_zero_eq_zero hM, map_zero]

private theorem rv_polyEval_of_pos {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M)
    {x : VFU} (hx : 1 < Values.vfValueHom x) (hx0 : x ≠ 0) :
    Section2.rv 𝕌 (polyEval P x) = Section2.rv 𝕌 (cVF P.trailingCoeff * x ^ (M : ℕ)) := by
  have hc₂ : P.trailingCoeff ≠ 0 := trailingCoeff_ne_zero hM
  have hb : cVF P.trailingCoeff * x ^ (M : ℕ) ≠ 0 :=
    mul_ne_zero (cVF_ne_zero hc₂) (pow_ne_zero _ hx0)
  apply (DiamondIntegral.Section6.rv_eq_iff_value_close hb).mpr
  change Values.vfValueHom (cVF P.trailingCoeff * x ^ (M : ℕ)) <
    Values.vfValueHom (polyEval P x - cVF P.trailingCoeff * x ^ (M : ℕ))
  rw [map_mul, DiamondIntegral.Section8.Milnor.complex_value ambient _ hc₂, one_mul]
  exact polyEval_sub_lead_value hM hx hx0

private theorem value_polyEval_of_pos {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M)
    {x : VFU} (hx : 1 < Values.vfValueHom x) :
    Values.vfValueHom (polyEval P x) = Values.vfValueHom (x ^ (M : ℕ)) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [polyEval_zero hM, zero_pow M.ne_zero]
  · have hv : Values.vfValueHom (polyEval P x) =
        Values.vfValueHom (cVF P.trailingCoeff * x ^ (M : ℕ)) :=
      congrArg Values.vrv (rv_polyEval_of_pos hM hx hx0)
    rw [hv, map_mul,
      DiamondIntegral.Section8.Milnor.complex_value ambient _ (trailingCoeff_ne_zero hM), one_mul]

private theorem rv_add_eq_left_of_value_lt {x y : VFU}
    (hxy : Values.vfValueHom x < Values.vfValueHom y) :
    Section2.rv 𝕌 (x + y) = Section2.rv 𝕌 x := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, map_zero, ← Values.infinity_eq_zero] at hxy
    exact (not_le_of_gt hxy) (Values.le_infinity _)
  apply (DiamondIntegral.Section6.rv_eq_iff_value_close hx).mpr
  change Values.vfValueHom x < Values.vfValueHom (x + y - x)
  rwa [add_sub_cancel_left]

private theorem rv_cVF_mul_eq_t_iff {c : ℂ} (hc : c ≠ 0) (y : VFU) :
    Section2.rv 𝕌 (cVF c * y) = Section2.rv 𝕌 tElem ↔ Section2.rv 𝕌 y = rvScalarT c⁻¹ := by
  have hcV : cVF c ≠ 0 := cVF_ne_zero hc
  have hinv : cVF c⁻¹ = (cVF c)⁻¹ :=
    map_inv₀ (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e) c
  constructor
  · intro h
    have h' := DiamondIntegral.Section6.rv_multiply_same_leading_term (cVF c)⁻¹ _ _ h
    rw [inv_mul_cancel_left₀ hcV] at h'
    simpa only [rvScalarT, hinv] using h'
  · intro h
    have h' := DiamondIntegral.Section6.rv_multiply_same_leading_term (cVF c) _ _ h
    change Section2.rv 𝕌 (cVF c * y) = Section2.rv 𝕌 (cVF c * (cVF c⁻¹ * tElem)) at h'
    rw [hinv, mul_inv_cancel_left₀ hcV] at h'
    exact h'

private theorem rv_eq_t_iff_of_close {u w : VFU}
    (h : Values.vfValueHom tElem < Values.vfValueHom (u - w)) :
    Section2.rv 𝕌 u = Section2.rv 𝕌 tElem ↔ Section2.rv 𝕌 w = Section2.rv 𝕌 tElem := by
  rw [DiamondIntegral.Section6.rv_eq_iff_value_close tElem_ne_zero,
    DiamondIntegral.Section6.rv_eq_iff_value_close tElem_ne_zero]
  change Values.vfValueHom tElem < Values.vfValueHom (u - tElem) ↔
    Values.vfValueHom tElem < Values.vfValueHom (w - tElem)
  constructor
  · intro hu
    have hneg : Values.vfValueHom tElem < Values.vfValueHom (-(u - w)) := by
      rwa [show Values.vfValueHom (-(u - w)) = Values.vfValueHom (u - w) from
        SpecialTransformations.Section9.vfValue_neg (u - w)]
    have hsum := DiamondIntegral.Section8.Milnor.value_add_gt ambient hu hneg
    rwa [show (u - tElem) + -(u - w) = w - tElem by ring] at hsum
  · intro hw
    have hsum := DiamondIntegral.Section8.Milnor.value_add_gt ambient hw h
    rwa [show (w - tElem) + (u - w) = u - tElem by ring] at hsum

private theorem volObj_eq_of_carrier_eq
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject D₁) = VolObj (vfSetObject D₂) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

private theorem milnorOp_eq_of_slice_eq
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    {h₁ : GammaGroundMap D₁ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₂ : GammaGroundMap D₂ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    (h : (milnorSlice D₁ h₁).carrier = (milnorSlice D₂ h₂).carrier) :
    milnorOp D₁ h₁ = milnorOp D₂ h₂ :=
  volObj_eq_of_carrier_eq h

private theorem mem_milnorSlice_restrict
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) (a : B) :
    a.val ∈ (milnorSlice D (h.restrict hDB)).carrier ↔
      a.val ∈ D.carrier ∧ Section2.rv 𝕌 ((h a).val 0) = Section2.rv 𝕌 tElem := by
  constructor
  · rintro ⟨d, hda, hrv⟩
    have he : (⟨d.val, hDB d.property⟩ : B) = a := Subtype.ext hda
    change Section2.rv 𝕌 ((h ⟨d.val, hDB d.property⟩).val 0) = Section2.rv 𝕌 tElem at hrv
    exact ⟨hda ▸ d.property, he ▸ hrv⟩
  · rintro ⟨ha, hrv⟩
    exact ⟨⟨a.val, ha⟩, rfl, hrv⟩

private theorem milnorSlice_restrict_carrier
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) :
    (milnorSlice D (h.restrict hDB)).carrier = (milnorSlice B h).carrier ∩ D.carrier := by
  ext x
  constructor
  · rintro ⟨d, rfl, hrv⟩
    exact ⟨⟨⟨d.val, hDB d.property⟩, rfl, hrv⟩, d.property⟩
  · rintro ⟨⟨a, rfl, hrv⟩, ha⟩
    exact (mem_milnorSlice_restrict h hDB a).mpr ⟨ha, hrv⟩

private theorem milnorOp_eq_sum_four_restrict
    {B D₁ D₂ D₃ D₄ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (h₁ : D₁.carrier ⊆ B.carrier) (h₂ : D₂.carrier ⊆ B.carrier)
    (h₃ : D₃.carrier ⊆ B.carrier) (h₄ : D₄.carrier ⊆ B.carrier)
    (hcov : ∀ a : B, a.val ∈ (milnorSlice B h).carrier →
      a.val ∈ D₁.carrier ∨ a.val ∈ D₂.carrier ∨ a.val ∈ D₃.carrier ∨ a.val ∈ D₄.carrier)
    (h12 : Disjoint D₁.carrier D₂.carrier) (h13 : Disjoint D₁.carrier D₃.carrier)
    (h14 : Disjoint D₁.carrier D₄.carrier) (h23 : Disjoint D₂.carrier D₃.carrier)
    (h24 : Disjoint D₂.carrier D₄.carrier) (h34 : Disjoint D₃.carrier D₄.carrier) :
    milnorOp B h =
      milnorOp D₁ (h.restrict h₁) + milnorOp D₂ (h.restrict h₂) +
        milnorOp D₃ (h.restrict h₃) + milnorOp D₄ (h.restrict h₄) := by
  let U := vfSetObject (milnorSlice B h)
  let pieces : Fin 4 → _ :=
    ![milnorSlice D₁ (h.restrict h₁), milnorSlice D₂ (h.restrict h₂),
      milnorSlice D₃ (h.restrict h₃), milnorSlice D₄ (h.restrict h₄)]
  have hdisj : ∀ {P Q : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
      (hP : P.carrier ⊆ B.carrier) (hQ : Q.carrier ⊆ B.carrier),
      Disjoint P.carrier Q.carrier →
      Disjoint (milnorSlice P (h.restrict hP)).carrier (milnorSlice Q (h.restrict hQ)).carrier := by
    intro P Q hP hQ hPQ
    rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact hPQ.mono Set.inter_subset_right Set.inter_subset_right
  have hd : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hdisj h₁ h₂ h12 | exact (hdisj h₁ h₂ h12).symm
      | exact hdisj h₁ h₃ h13 | exact (hdisj h₁ h₃ h13).symm
      | exact hdisj h₁ h₄ h14 | exact (hdisj h₁ h₄ h14).symm
      | exact hdisj h₂ h₃ h23 | exact (hdisj h₂ h₃ h23).symm
      | exact hdisj h₂ h₄ h24 | exact (hdisj h₂ h₄ h24).symm
      | exact hdisj h₃ h₄ h34 | exact (hdisj h₃ h₄ h34).symm
  have hc : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (milnorSlice B h).carrier ↔ _
    constructor
    · intro hx
      have ⟨a, ha, _⟩ := hx
      subst ha
      rcases hcov a hx with hD | hD | hD | hD
      · refine ⟨0, ?_⟩
        change a.val ∈ (milnorSlice D₁ (h.restrict h₁)).carrier
        rw [milnorSlice_restrict_carrier]
        exact ⟨hx, hD⟩
      · refine ⟨1, ?_⟩
        change a.val ∈ (milnorSlice D₂ (h.restrict h₂)).carrier
        rw [milnorSlice_restrict_carrier]
        exact ⟨hx, hD⟩
      · refine ⟨2, ?_⟩
        change a.val ∈ (milnorSlice D₃ (h.restrict h₃)).carrier
        rw [milnorSlice_restrict_carrier]
        exact ⟨hx, hD⟩
      · refine ⟨3, ?_⟩
        change a.val ∈ (milnorSlice D₄ (h.restrict h₄)).carrier
        rw [milnorSlice_restrict_carrier]
        exact ⟨hx, hD⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · change x ∈ (milnorSlice D₁ (h.restrict h₁)).carrier at hi
        rw [milnorSlice_restrict_carrier] at hi
        exact hi.1
      · change x ∈ (milnorSlice D₂ (h.restrict h₂)).carrier at hi
        rw [milnorSlice_restrict_carrier] at hi
        exact hi.1
      · change x ∈ (milnorSlice D₃ (h.restrict h₃)).carrier at hi
        rw [milnorSlice_restrict_carrier] at hi
        exact hi.1
      · change x ∈ (milnorSlice D₄ (h.restrict h₄)).carrier at hi
        rw [milnorSlice_restrict_carrier] at hi
        exact hi.1
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hd hc, map_sum,
    Fin.sum_univ_four]
  rfl

private theorem mem_regionLt_iff
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (a₁ a₂ : ℕ+) (a : A) :
    a.val ∈ (regionLt A h₁ h₂ a₁ a₂).carrier ↔
      Values.vfValueHom ((h₁ a).val 0 ^ (a₁ : ℕ)) < Values.vfValueHom ((h₂ a).val 0 ^ (a₂ : ℕ)) := by
  constructor
  · rintro ⟨b, hba, hlt⟩
    exact Subtype.ext hba ▸ hlt
  · intro hlt
    exact ⟨a, rfl, hlt⟩

private theorem mem_equalSlice_iff (N M : ℕ+) (a : A) :
    a.val ∈ (equalSlice A g f N M).carrier ↔
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
      Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem := by
  constructor
  · rintro ⟨b, hba, hg, hf⟩
    have he : b = a := Subtype.ext hba
    exact ⟨he ▸ hg, he ▸ hf⟩
  · rintro ⟨hg, hf⟩
    exact ⟨a, rfl, hg, hf⟩

private theorem mem_cancelRegion_iff (N M : ℕ+) (a : A) :
    a.val ∈ (cancelRegion A g f N M).carrier ↔
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) ∧
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) < Values.vfValueHom tElem := by
  constructor
  · rintro ⟨b, hba, heq, hlt⟩
    have he : b = a := Subtype.ext hba
    exact ⟨he ▸ heq, he ▸ hlt⟩
  · rintro ⟨heq, hlt⟩
    exact ⟨a, rfl, heq, hlt⟩

/-- **The decomposition of the Milnor fiber of `g^N + P(f)`** (proof of Proposition 9.1). If `M` is
the least exponent of `P`, then `𝒮_{g^N + P(f)}` is the sum of its parts on the regions
`N v(g) < M v(f)`, `M v(f) < N v(g)`, `N v(g) = M v(f) = 1` and `N v(g) = M v(f) < 1`: on the
region `N v(g) = M v(f) > 1`, `v(f) > 0` and `v(g^N + P(f)) > 1` (or `g = f = 0`). -/
theorem milnorSumPoly_decomposition (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) :
    milnorSumPoly A g f N P =
      polyPart A g f N P (setCToS0 (regionLt A g f N M)) (regionLt_subset A g f N M) +
        polyPart A g f N P (setCToS0 (regionLt A f g M N)) (regionLt_subset A f g M N) +
        polyPart A g f N P (equalSlice A g f N M) (equalSlice_subset A g f N M) +
        polyPart A g f N P (cancelRegion A g f N M) (cancelRegion_subset A g f N M) := by
  unfold milnorSumPoly milnorOpC polyPart
  refine milnorOp_eq_sum_four_restrict (vfMapToS (mapCToS0 (sumPolyMap g f N P)))
    (regionLt_subset A g f N M) (regionLt_subset A f g M N)
    (equalSlice_subset A g f N M) (cancelRegion_subset A g f N M) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a₀ ha₀
    have hval := milnorSlice_value (mixedToS (setCToS0 A))
      (vfMapToS (mapCToS0 (sumPolyMap g f N P))) a₀ ha₀
    let a : A := ⟨a₀.val, a₀.property⟩
    change Values.vfValueHom ((g a).val 0 ^ (N : ℕ) + polyEval P ((f a).val 0)) =
      Values.vfValueHom tElem at hval
    rcases lt_trichotomy (Values.vfValueHom ((g a).val 0 ^ (N : ℕ)))
        (Values.vfValueHom ((f a).val 0 ^ (M : ℕ))) with hlt | heq | hgt
    · exact Or.inl ⟨a, rfl, hlt⟩
    · rcases lt_trichotomy (Values.vfValueHom ((g a).val 0 ^ (N : ℕ)))
          (Values.vfValueHom tElem) with hlt' | heq' | hgt'
      · exact Or.inr (Or.inr (Or.inr ⟨a, rfl, heq, hlt'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl, heq', heq.symm.trans heq'⟩))
      · have hgtf : Values.vfValueHom tElem < Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) :=
          heq ▸ hgt'
        have hfpos : 1 < Values.vfValueHom ((f a).val 0) :=
          one_lt_vfValue_of_pow (one_lt_value_tElem.trans hgtf)
        have hgtP : Values.vfValueHom tElem < Values.vfValueHom (polyEval P ((f a).val 0)) := by
          rwa [value_polyEval_of_pos hM hfpos]
        have hsum := DiamondIntegral.Section8.Milnor.value_add_gt ambient hgt' hgtP
        rw [hval] at hsum
        exact (lt_irrefl _ hsum).elim
    · exact Or.inr (Or.inl ⟨a, rfl, hgt⟩)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, hlt⟩ h2
    exact lt_asymm hlt ((mem_regionLt_iff A f g M N a).mp h2)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, hlt⟩ h2
    obtain ⟨hg, hf⟩ := (mem_equalSlice_iff A g f N M a).mp h2
    exact ne_of_lt hlt (hg.trans hf.symm)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, hlt⟩ h2
    obtain ⟨heq, _⟩ := (mem_cancelRegion_iff A g f N M a).mp h2
    exact ne_of_lt hlt heq
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, hlt⟩ h2
    obtain ⟨hg, hf⟩ := (mem_equalSlice_iff A g f N M a).mp h2
    exact ne_of_lt hlt (hf.trans hg.symm)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, hlt⟩ h2
    obtain ⟨heq, _⟩ := (mem_cancelRegion_iff A g f N M a).mp h2
    exact ne_of_lt hlt heq.symm
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, hg, _⟩ h2
    obtain ⟨_, hlt⟩ := (mem_cancelRegion_iff A g f N M a).mp h2
    exact ne_of_lt hlt hg

/-- **The region `N v(g) < M v(f)`** (proof of Proposition 9.1): there `rv(g^N + P(f)) = rv(g^N)`, so
its part of `𝒮_{g^N + P(f)}` is the tail `T_g` of `g^N + f^M`. -/
theorem polyPart_regionLt_gf (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) :
    polyPart A g f N P (setCToS0 (regionLt A g f N M)) (regionLt_subset A g f N M) =
      tailG A g f N M := by
  unfold polyPart tailG
  apply milnorOp_eq_of_slice_eq
  ext x
  refine exists_congr fun d => and_congr_right fun _ => ?_
  let a : A := ⟨d.val, regionLt_subset A g f N M d.property⟩
  have hlt : Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) <
      Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) :=
    (mem_regionLt_iff A g f N M a).mp d.property
  have hltP : Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) <
      Values.vfValueHom (polyEval P ((f a).val 0)) := by
    rwa [value_polyEval_of_pos hM (hf a)]
  change Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ) + polyEval P ((f a).val 0)) = Section2.rv 𝕌 tElem ↔
    Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ) + (f a).val 0 ^ (M : ℕ)) = Section2.rv 𝕌 tElem
  rw [rv_add_eq_left_of_value_lt hltP, rv_add_eq_left_of_value_lt hlt]

/-- **The region `M v(f) < N v(g)`** (proof of Proposition 9.1): there
`rv(g^N + P(f)) = c_2 rv(f^M)`, so by Lemma 4.4 its part of `𝒮_{g^N + P(f)}` is the tail `T_f` of
`g^N + f^M`. -/
theorem polyPart_regionLt_fg (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) :
    polyPart A g f N P (setCToS0 (regionLt A f g M N)) (regionLt_subset A f g M N) =
      tailF A g f N M := by
  let R₀ := setCToS0 (regionLt A f g M N)
  let hR := regionLt_subset A f g M N
  let fM : GammaGroundMap R₀ (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
    (mapCToS0 (powMap f (M : ℕ))).restrict hR
  have hc₂ : P.trailingCoeff ≠ 0 := trailingCoeff_ne_zero hM
  have hstep1 : polyPart A g f N P R₀ hR =
      VolObj (vfSetObject (scalarSlice (mixedToS R₀) (vfMapToS fM) P.trailingCoeff⁻¹)) := by
    unfold polyPart milnorOp
    apply volObj_eq_of_carrier_eq
    ext x
    refine exists_congr fun d => and_congr_right fun _ => ?_
    let a : A := ⟨d.val, hR d.property⟩
    have hlt : Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) <
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) :=
      (mem_regionLt_iff A f g M N a).mp d.property
    have hf0 : (f a).val 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow M.ne_zero, map_zero, ← Values.infinity_eq_zero] at hlt
      exact (not_le_of_gt hlt) (Values.le_infinity _)
    have hltP : Values.vfValueHom (polyEval P ((f a).val 0)) <
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) := by
      rwa [value_polyEval_of_pos hM (hf a)]
    change Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ) + polyEval P ((f a).val 0)) =
      Section2.rv 𝕌 tElem ↔ Section2.rv 𝕌 ((f a).val 0 ^ (M : ℕ)) = rvScalarT P.trailingCoeff⁻¹
    rw [add_comm, rv_add_eq_left_of_value_lt hltP, rv_polyEval_of_pos hM (hf a) hf0,
      rv_cVF_mul_eq_t_iff hc₂]
  have hstep2 : VolObj (vfSetObject (scalarSlice (mixedToS R₀) (vfMapToS fM) P.trailingCoeff⁻¹)) =
      milnorOp (mixedToS R₀) (vfMapToS fM) :=
    lemma_4_4 R₀ fM P.trailingCoeff⁻¹ (inv_ne_zero hc₂)
  have hstep3 : milnorOp (mixedToS R₀) (vfMapToS fM) = tailF A g f N M := by
    unfold tailF
    apply milnorOp_eq_of_slice_eq
    ext x
    refine exists_congr fun d => and_congr_right fun _ => ?_
    let a : A := ⟨d.val, hR d.property⟩
    have hlt : Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) <
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) :=
      (mem_regionLt_iff A f g M N a).mp d.property
    change Section2.rv 𝕌 ((f a).val 0 ^ (M : ℕ)) = Section2.rv 𝕌 tElem ↔
      Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ) + (f a).val 0 ^ (M : ℕ)) = Section2.rv 𝕌 tElem
    rw [add_comm ((g a).val 0 ^ (N : ℕ)), rv_add_eq_left_of_value_lt hlt]
  exact hstep1.trans (hstep2.trans hstep3)

/-- **The slice `N v(g) = M v(f) = 1`** (proof of Proposition 9.1): its part of `𝒮_{g^N + P(f)}` is
`Ψ̇(B^{c_2}_{N,M})`, by Lemma 4.7 (a) for `h₁ = g^N` and `h₂ = c_2 f^M` (on the slice `v(f) > 0`). -/
theorem polyPart_equalSlice (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) :
    polyPart A g f N P (equalSlice A g f N M) (equalSlice_subset A g f N M) =
      psiDot WeightSeq.oneOne le_rfl
        (angularInputBc A g f N M P.trailingCoeff (trailingCoeff_ne_zero hM)) := by
  unfold polyPart angularInputBc
  rw [lemma_4_7_a]
  apply milnorOp_eq_of_slice_eq
  ext x
  refine exists_congr fun d => and_congr_right fun _ => ?_
  let a : A := ⟨d.val, equalSlice_subset A g f N M d.property⟩
  have hfv : Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem :=
    ((mem_equalSlice_iff A g f N M a).mp d.property).2
  have hf0 : (f a).val 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow M.ne_zero, map_zero, ← Values.infinity_eq_zero] at hfv
    exact tVal.property
      ((DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient).trans hfv.symm)
  have hfpos : 1 < Values.vfValueHom ((f a).val 0) :=
    one_lt_vfValue_of_pow (hfv.symm ▸ one_lt_value_tElem)
  have hclose : Values.vfValueHom tElem <
      Values.vfValueHom (((g a).val 0 ^ (N : ℕ) + polyEval P ((f a).val 0)) -
        ((g a).val 0 ^ (N : ℕ) + cVF P.trailingCoeff * (f a).val 0 ^ (M : ℕ))) := by
    rw [add_sub_add_left_eq_sub, ← hfv]
    exact polyEval_sub_lead_value hM hfpos hf0
  have hscaled : (fPowSliceScaled A g f N M P.trailingCoeff ⟨d.val, d.property⟩).val 0 =
      cVF P.trailingCoeff * (f a).val 0 ^ (M : ℕ) := by
    change polyEval (Polynomial.C P.trailingCoeff * Polynomial.X ^ (M : ℕ)) ((f a).val 0) = _
    simp [polyEval]
  change Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ) + polyEval P ((f a).val 0)) = Section2.rv 𝕌 tElem ↔
    Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ) +
      (fPowSliceScaled A g f N M P.trailingCoeff ⟨d.val, d.property⟩).val 0) = Section2.rv 𝕌 tElem
  rw [hscaled]
  exact rv_eq_t_iff_of_close hclose

end AllExponent.Section9
