import AllExponentSection4.AngularBases
import FubiniTheorems.Fubini.Completed18GroundLiftInput
import Section3.GammaFullDescent
import Section3.SortedFunctionClosure

/-! # Section 4.4, proof of Lemma 4.6: the generated base and its integral

* `small_S0`, `small_Br`, `small_W`, `small_Vr`: smallness of the parameter bases.
* `gen_W`, `names_equiv`: generation by VF and Γ names, and transfer between the two
  parameter bases when the RV names are the leading terms of the VF names.
* `liftInput`, `integral_lift`: the Hrushovski–Kazhdan lift input over `Vr r a` and
  the value of the integral on the class of a lift.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AllExponent.Section4

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal (ambientComplexFieldHom)
open DiamondIntegral.Section8 DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.Closed (ambient)
open IntegrationInACVF.Section6
open AllExponent.Section2

variable {e : ℕ}

theorem small_S0 : SmallBase S0_base := by
  refine ⟨(Cardinal.mk_le_mk_of_subset (Remark815.CC_sub_real ambient)).trans_lt
    ambient.G.small_real, ?_⟩
  have h : Cardinal.mk (Set.range ratVal) ≤ Cardinal.mk ℚ := Cardinal.mk_range_le
  exact (h.trans Cardinal.mk_le_aleph0).trans_lt ambient.G.uncountable

theorem small_Br (r : Fin e → RV0U) : SmallBase (Br r) :=
  ⟨small_union_range_carrier ambient.G.uncountable.le _ small_S0.1 (rvValues r), small_S0.2⟩

theorem small_W (a : Fin e → VFU) : SmallBase (W a) :=
  ⟨small_union_range_carrier ambient.G.uncountable.le _ small_S0.1 (vfValues a), small_S0.2⟩

theorem small_Vr (r : Fin e → RV0U) (a : Fin e → VFU) : SmallBase (Vr r a) :=
  ⟨small_union_range_carrier ambient.G.uncountable.le _ (small_Br r).1 (vfValues a),
    small_S0.2⟩

/-- The real names of `W a` all belong to the VF sort. -/
theorem gen_W (a : Fin e → VFU) : VFGammaGeneratedBase (closureBase (W a)) := by
  refine ⟨(W a).real, (W a).gamma, (subset_closureBase (W a)).1,
    (subset_closureBase (W a)).2, ?_, rfl⟩
  rintro x (hx | hx)
  · obtain ⟨c, rfl⟩ := hx
    exact (ambientComplexFieldHom ambient.e c).property
  · obtain ⟨i, rfl⟩ := hx
    exact (a i).property

private theorem rv_coord_mem_closure (a : Fin e → VFU) (i : Fin e) :
    rvValues (DiamondIntegral.Section2.tupleRV 𝕌 a) i ∈ (closureBase (W a)).real := by
  have hname : (a i).val ∈ (W a).real :=
    Or.inr (Set.mem_range_self (f := vfValues a) i)
  refine ⟨.rv, real_definableAtBase (W a) .rv _ ?_⟩
  exact definableClosureAt_function_symbol (W a).real Fn.rvMap ![(a i).val]
    (by intro j; fin_cases j; exact (a i).property)
    (by intro j; fin_cases j; exact definableClosureAt_of_mem hname (a i).property)

/-- When `r = rv(a)`, adjoining `r` and `a` gives the same definability as closing
the base with `a` adjoined. -/
theorem names_equiv (r : Fin e → RV0U) (a : Fin e → VFU)
    (ha : DiamondIntegral.Section2.tupleRV 𝕌 a = r) :
    Transfer (closureBase (W a)) (Vr r a) ∧ Transfer (Vr r a) (closureBase (W a)) := by
  have hW : (W a).real ⊆ (Vr r a).real :=
    Set.union_subset (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right
  have hVr : (Vr r a).real ⊆ (closureBase (W a)).real := by
    rintro x ((hx | hx) | hx)
    · exact (subset_closureBase (W a)).1 (Or.inl hx)
    · obtain ⟨i, rfl⟩ := hx
      rw [← ha]
      exact rv_coord_mem_closure a i
    · exact (subset_closureBase (W a)).1 (Or.inr hx)
  constructor
  · intro m s D hD
    exact ((DefinableOverBase.closureBase_iff (W a) s D).mp hD).mono hW Set.Subset.rfl
  · intro m s D hD
    exact hD.mono hVr (subset_closureBase (W a)).2

/-- The lift presentation for the ordinary integral over `𝕊₀` with `r` and `a` adjoined. -/
def liftInput (r : Fin e → RV0U) (a : Fin e → VFU)
    (ha : DiamondIntegral.Section2.tupleRV 𝕌 a = r) :
    OriginalBaseUnmeasuredLiftInput ambient.hc (Vr r a) := by
  let D := closureBase (W a)
  have hκ := ambient.G.uncountable
  have hr : Cardinal.mk D.real < ambient.G.κ :=
    closureBase_real_small hκ (W a) (small_W a).1 (small_W a).2
  have hγ : Cardinal.mk D.gamma < ambient.G.κ :=
    closureBase_gamma_small hκ (W a) (small_W a).1 (small_W a).2
  have hδ : ratVal 1 ∈ D.gamma :=
    (subset_closureBase (W a)).2 (Set.mem_range_self 1)
  have hδ1 : 1 < ratVal 1 := by
    rw [ratVal_one]
    exact one_lt_uniformizerValue ambient
  let I := completed18OriginalLiftInput ambient.hc D hκ ambient.G.saturated ambient.G.model00
    hr (closureBase_field (W a)) hγ (ratVal 1) hδ hδ1 (gen_W a)
  obtain ⟨toVr, fromVr⟩ := names_equiv r a ha
  exact sortedTransferOriginalLiftInput
    (fun {_} s A hA => toVr s A hA) (fun {_} s A hA => fromVr s A hA) I

/-- The integral `KVFStar B →+* KRVModP B` sends the class of a lift to its RV class. -/
theorem integral_lift {B : Base (M := 𝕌)} {k : ℕ}
    (I : OriginalBaseUnmeasuredLiftInput ambient.hc B) (U : RVObjectOver B k) :
    originalBaseVFIntegral I (vfClass (liftRV U)) = rvModPClass U := by
  rw [vfClass, liftRV, originalBaseVFIntegral_lift_class, rvModPClass]
  change _ = RVOrdinaryPNormalization.quotient B
    (Section3RVChartRingMaps.ordinary ambient.hc B (Section3RVClassCuts.ordinaryClass U))
  rw [Section3RVChartRingMaps.ordinary_class]

end AllExponent.Section4
