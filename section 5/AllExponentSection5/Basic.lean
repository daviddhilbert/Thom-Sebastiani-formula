import AllExponentSection4

/-! # Section 5: common definitions

* `setCToS0`, `mapCToS0`: a set or map definable over `ℂ`, regarded over `𝕊₀ = ℂ ∪ ℚ` (same carrier,
  same function).
* `ratPoint q`: the rational point `{q} ⊆ Γ`, a rational polyhedral set
  (`isRationalPolyhedralSet_ratPoint`).
* `milnorOnValues A h φ I hI`: `𝒮_h([v(φ) ∈ I]) = 𝒮_h([A ∩ {v(φ) ∈ I}])` for a rational polyhedral
  set `I ⊆ Γ`. Since `I ⊆ Γ`, the slice excludes the zeros of `φ`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section5

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4

/-! ## From `ℂ` to `𝕊₀` -/

theorem C_base_real_subset_S0 : C_base.real ⊆ S0_base.real := le_rfl

theorem C_base_gamma_subset_S0 : C_base.gamma ⊆ S0_base.gamma := Set.empty_subset _

/-- A set definable over `ℂ`, regarded over `𝕊₀` (same carrier). -/
abbrev setCToS0 {Q : SpecialTransformations.DefinableGeometry.Space LRV 𝕌}
    (A : GammaGroundDefSet ambient.hc C_base Q) : GammaGroundDefSet ambient.hc S0_base Q :=
  A.monoBase C_base_real_subset_S0 C_base_gamma_subset_S0

/-- A map `A → VF^e` definable over `ℂ`, regarded over `𝕊₀` (same function). -/
def mapCToS0 {n e : ℕ} {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) e))) :
    GammaGroundMap (setCToS0 A) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e)) :=
  (h.monoBase C_base_real_subset_S0 C_base_gamma_subset_S0).toUniv

theorem mapCToS0_apply {n e : ℕ} {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) e)))
    (x : setCToS0 A) : (mapCToS0 h x).val = (h ⟨x.val, x.property⟩).val := rfl

/-! ## Rational points and Milnor fibers on value slices -/

/-- The rational point `{q} ⊆ Γ`. -/
def ratPoint (q : ℚ) : Set (Fin 1 → GammaU) := {s | s 0 = ratVal q}

/-- A rational point is a rational polyhedral set. -/
theorem isRationalPolyhedralSet_ratPoint (q : ℚ) : IsRationalPolyhedralSet (ratPoint q) := by
  have hneg : ratVal (-q) = (ratVal q)⁻¹ := by
    have h := DiamondIntegral.Section8.Truncation.qpow_add' ambient q (-q)
    rw [add_neg_cancel, DiamondIntegral.Section8.Hm.qpow_zero' ambient] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  refine ⟨2, ![![1], ![-1] ], ![q, -q], fun b => b 0 && b 1, ?_⟩
  ext s
  simp only [ratPoint, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_eq_true, decide_eq_true_eq,
    zpow_one, zpow_neg, hneg, inv_le_inv_iff]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- `𝒮_h([v(φ) ∈ I]) = 𝒮_h([A ∩ {v(φ) ∈ I}])`, for `A ⊆ VF^n`, `h, φ : A → VF` definable over `𝕊₀`
and a rational polyhedral set `I ⊆ Γ`. -/
def milnorOnValues {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) : KMuHatVar :=
  milnorOp (mixedToS (valueRestrict A φ I hI)) ((vfMapToS h).restrict (valueRestrict_subset A φ I hI))

end AllExponent.Section5
