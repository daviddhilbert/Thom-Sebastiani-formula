import AllExponentSection8.Basic

/-! # Section 8: the decomposition of the Milnor fiber of `g^N + f^M`

The proof of Theorem 8.1 decomposes the Milnor fiber `{x ∈ A : rv(g^N + f^M) = rv(t)}` according to
the comparison of `N v(g)` and `M v(f)`, that is, of `v(g^N)` and `v(f^M)`, with `v(0) = ∞`:

* `N v(g) < M v(f)`: the tail `T_g` (Section 6's `tailG`, on `regionLt A g f N M`);
* `M v(f) < N v(g)`: the tail `T_f` (Section 6's `tailF`, on `regionLt A f g M N`);
* `N v(g) = M v(f) = 1`: `𝒮_{g^N + f^M}([N v(g) = M v(f) = 1])`, which is `Ψ̇(B_{N,M})` by (7.1)
  (Section 7's `eq_7_1_a`);
* `N v(g) = M v(f) > 1`: this region does not meet the Milnor fiber, since there
  `v(g^N + f^M) > 1` (the points where `g = f = 0` belong to it, with `v(0) = ∞`);
* `N v(g) = M v(f) < 1`: `cancelContribution`.

`milnorSumPow_decomposition` adds up these contributions; it needs no hypothesis on `g`, `f`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section8

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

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

/-- **The decomposition of the Milnor fiber** (proof of Theorem 8.1). The Milnor fiber of
`g^N + f^M` on `A` is cut by comparing `N v(g)` and `M v(f)`:
`𝒮_{g^N + f^M} = T_g + T_f + 𝒮_{g^N + f^M}([N v(g) = M v(f) = 1]) + (contribution of
N v(g) = M v(f) < 1)`; the region `N v(g) = M v(f) > 1` does not meet the Milnor fiber. -/
theorem milnorSumPow_decomposition (N M : ℕ+) :
    milnorSumPow A g f N M =
      tailG A g f N M + tailF A g f N M +
        milnorOp (mixedToS (equalSlice A g f N M))
          ((vfMapToS (sumPowMap g f N M)).restrict (equalSlice_subset A g f N M)) +
        cancelContribution A g f N M := by
  unfold milnorSumPow tailG tailF cancelContribution
  refine milnorOp_eq_sum_four_restrict (vfMapToS (sumPowMap g f N M))
    (regionLt_subset A g f N M) (regionLt_subset A f g M N)
    (equalSlice_subset A g f N M) (cancelRegion_subset A g f N M) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a₀ ha₀
    have hval := milnorSlice_value (mixedToS (setCToS0 A)) (vfMapToS (sumPowMap g f N M)) a₀ ha₀
    let a : A := ⟨a₀.val, a₀.property⟩
    change Values.vfValueHom ((g a).val 0 ^ (N : ℕ) + (f a).val 0 ^ (M : ℕ)) =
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
        have hsum := DiamondIntegral.Section8.Milnor.value_add_gt ambient hgt' hgtf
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

end AllExponent.Section8
