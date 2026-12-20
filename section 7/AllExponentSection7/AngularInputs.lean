import AllExponentSection7.Basic

/-! # Section 7: the angular inputs (equation (7.1))

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` and positive integers `N`, `M`, Lemma 4.7
applied to the slice `N v(g) = M v(f) = 1` with the functions `g^N`, `f^M` gives

* (7.1), first line (`eq_7_1_a`): `Ψ̇(B_{N,M}) = 𝒮_{g^N + f^M}([N v(g) = M v(f) = 1])`;
* (7.1), second line (`eq_7_1_b`):
  `Ψ̈(B_{N,M}) = Vol({x : N v(g) = M v(f) = 1, rv(g^N) = −rv(f^M)})`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section7

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- **(7.1), first line.** `Ψ̇(B_{N,M}) = 𝒮_{g^N + f^M}([N v(g) = M v(f) = 1])`. -/
theorem eq_7_1_a (N M : ℕ+) :
    psiDot WeightSeq.oneOne le_rfl (angularInputB A g f N M) =
      milnorOp (mixedToS (equalSlice A g f N M))
        ((vfMapToS (sumPowMap g f N M)).restrict (equalSlice_subset A g f N M)) := by
  rw [angularInputB, lemma_4_7_a]
  congr 1

/-- **(7.1), second line.** `Ψ̈(B_{N,M}) = Vol({x ∈ A : N v(g) = M v(f) = 1, rv(g^N) = −rv(f^M)})`,
the volume of the antidiagonal locus of the slice. -/
theorem eq_7_1_b (N M : ℕ+) :
    psiDdot WeightSeq.oneOne le_rfl (angularInputB A g f N M) =
      VolObj (vfSetObject (mixedToS (antidiagonalLocus (gPowSlice A g f N M) (fPowSlice A g f N M)))) := by
  exact lemma_4_7_b (gPowSlice A g f N M) (fPowSlice A g f N M)
    (gPowSlice_value A g f N M) (fPowSlice_value A g f N M)

/-- The antidiagonal locus of the slice is
`{x ∈ A : N v(g) = M v(f) = 1, rv(g(x)^N) = −rv(f(x)^M)}`. -/
theorem antidiagonalLocus_slice_carrier (N M : ℕ+) :
    (antidiagonalLocus (gPowSlice A g f N M) (fPowSlice A g f N M)).carrier =
      {x | ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
        Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem ∧
        Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (M : ℕ)))} := by
  ext x
  constructor
  · rintro ⟨b, rfl, hrv⟩
    obtain ⟨a, ha, hgv, hfv⟩ := b.property
    have hba : (⟨b.val, equalSlice_subset A g f N M b.property⟩ : A) = a := Subtype.ext ha.symm
    refine ⟨a, ha, hgv, hfv, ?_⟩
    change Section2.rv 𝕌 ((g ⟨b.val, equalSlice_subset A g f N M b.property⟩).val 0 ^ (N : ℕ)) =
      rvNeg (Section2.rv 𝕌 ((f ⟨b.val, equalSlice_subset A g f N M b.property⟩).val 0 ^ (M : ℕ))) at hrv
    rwa [hba] at hrv
  · rintro ⟨a, rfl, hgv, hfv, hrv⟩
    exact ⟨⟨a.val, ⟨a, rfl, hgv, hfv⟩⟩, rfl, hrv⟩

end AllExponent.Section7
