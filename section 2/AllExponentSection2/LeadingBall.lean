import AllExponentSection2.Integration

/-! # Section 2.2: a prescribed leading ball has volume one

The sentence of Section 2.2 "A prescribed leading ball has volume one: a definable singleton of
`RV` in degree one is sent to `1`", for every point `u ∈ RV^×` such that `{u}` is definable over
the ground:

* `singletonObject`: the singleton `{u} ⊆ RV` as an object of `RV[1]`, with the inclusion
  `{u} → RV^×` as designated map;
* `Eb_point_eq_one`: `𝔼_b([U]) = 1` for every object `U` of `RV[k]` whose underlying set is a
  single point (in any degree `k`);
* `Eb_singleton`: **(a)**, `𝔼_b([{u}]₁) = 1`;
* `leadingBall`, `leadingBallObject`: the leading ball `u^♯ = {y ∈ VF : rv(y) = u}`, an object
  of `VF_*`;
* `leadingBall_vfClass_eq_lift`, `hkIntegral_leadingBall`: `[u^♯] = [𝕃 {u}]`, hence
  `∫ [u^♯] = [{u}]₁`;
* `Vol_leadingBall`: **(b)**, `Vol(u^♯) = Θ(𝔼_b(∫ [u^♯])) = 1` over `𝕊 = ℂ((t))`;
* `rv_t_singleton_definable`, `Vol_leadingBall_rv_t`: the hypotheses hold for `u = rv(t)`, and
  `Vol(rv(t)^♯) = 1`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8
open DiamondIntegral.Section8.Closed (ambient)

/-- The zero of `RV₀ = RV ∪ {0}`. -/
abbrev rvZeroU : RV0U := DiamondIntegral.Section2.rvZero 𝕌

/-- The leading term map `rv : VF → RV₀`. -/
abbrev rvLead (y : VFU) : RV0U := DiamondIntegral.Section2.rv 𝕌 y

/-! ## (a) A definable singleton of `RV` in degree one -/

/-- The singleton `{u} ⊆ RV₀ = RV₀¹`, definable over `B` by hypothesis. -/
def rvSingleton (B : Base (M := 𝕌)) (u : RV0U)
    (hu : GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) 1) :=
  ⟨{fun _ => u}, hu⟩

/-- For `u ∈ RV^×` with `{u}` definable over `B`, the singleton `{u}` as an object of `RV[1]`:
its designated map is the inclusion `{u} → RV^×`. -/
def singletonObject (B : Base (M := 𝕌)) (u : RV0U) (hu0 : u ≠ rvZeroU)
    (hu : GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    RVObjectOver B 1 where
  arity := 1
  domain := rvSingleton B u hu
  volume := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
  finite := GammaGroundMap.finiteFibres_of_injective fun _ _ h =>
    Subtype.ext (congrArg (fun c : GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) 1) => c.val) h)
  nonzero := by
    intro a i h0
    exact hu0 (Subtype.ext ((congrArg (fun f : Fin 1 → RV0U => (f i).val) a.property).symm.trans h0))

private def gammaGroundBijection_of_singletons {B : Base (M := 𝕌)} {Q R : Space LRV 𝕌}
    (A : GammaGroundDefSet ambient.hc B Q) (D : GammaGroundDefSet ambient.hc B R)
    {a : Q.Carrier} {b : R.Carrier} (hA : A.carrier = {a}) (hD : D.carrier = {b}) :
    GammaGroundBijection A D where
  map :=
    { toFun := fun _ => ⟨b, by rw [hD]; exact Set.mem_singleton b⟩
      graph_definable := by
        apply (A.prod D).definable.congr
        intro z
        constructor
        · rintro ⟨hz1, hz2⟩
          refine ⟨⟨z.1, hz1⟩, rfl, ?_⟩
          exact (Set.mem_singleton_iff.mp ((Set.ext_iff.mp hD z.2).mp hz2)).symm
        · rintro ⟨x, hx1, hx2⟩
          refine ⟨hx1 ▸ x.property, ?_⟩
          change b = z.2 at hx2
          rw [← hx2, hD]
          exact Set.mem_singleton b }
  bijective := by
    constructor
    · intro x y _
      apply Subtype.ext
      have hx : x.val = a := Set.mem_singleton_iff.mp ((Set.ext_iff.mp hA x.val).mp x.property)
      have hy : y.val = a := Set.mem_singleton_iff.mp ((Set.ext_iff.mp hA y.val).mp y.property)
      exact hx.trans hy.symm
    · intro y
      refine ⟨⟨a, by rw [hA]; exact Set.mem_singleton a⟩, Subtype.ext ?_⟩
      exact (Set.mem_singleton_iff.mp ((Set.ext_iff.mp hD y.val).mp y.property)).symm

/-- `𝔼_b([U]) = 1` for every object `U` of `RV[k]` whose underlying set is a single point. -/
theorem Eb_point_eq_one (C : GammaGroundContext 𝕌) {k : ℕ} (X : RVObjectOver C.base k)
    (hX : ∃ a, X.domain.carrier = {a}) :
    Eb C (rvModPClass X) = 1 := by
  obtain ⟨a, ha⟩ := hX
  let Y : RVObjectOver C.base 1 := GammaGroundRVObject.ofReal (rvOneObject C.base.real)
  let u0 : (RVObject.unit (M := 𝕌) C.base.real).domain := ⟨Fin.elim0, Set.mem_univ _⟩
  let b : Fin 1 → RV0U := ((rvRightTagMap (RVObject.unit (M := 𝕌) C.base.real).domain 0) u0).val
  have hY : Y.domain.carrier = {b} := by
    ext y
    change (∃ u : (RVObject.unit (M := 𝕌) C.base.real).domain,
        ((rvRightTagMap (RVObject.unit (M := 𝕌) C.base.real).domain 0) u).val = y) ↔ y = b
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u = u0 := Subtype.ext (funext fun i => i.elim0)
      rw [hu]
    · rintro rfl
      exact ⟨u0, rfl⟩
  rw [Eb_depends_only_on_domain C X Y (gammaGroundBijection_of_singletons X.domain Y.domain ha hY)]
  change Eb C (RVOrdinaryPNormalization.quotient C.base
    (Section3RVChartRingMaps.ordinary ambient.hc C.base
      (Section3RVClassCuts.ordinaryClass (GammaGroundRVObject.ofReal (rvOneObject C.base.real))))) = 1
  rw [Section3RVChartRingMaps.ordinary_class,
    RVOrdinaryRing.objectClass_iso (nativePointChartIso ambient.hc C.base)]
  change nativeRVEvaluation C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded
    (RVOrdinaryRing.objectClass (RESFibreObjects.point C.base).toChart) = 1
  have hdom : (RESFibreObjects.point C.base).domain = (RESPointTuples.chart C.base 1).domain := by
    ext z
    simp only [RESFibreObjects.point, RVPointChoices.pointRESChart, RVPointChoices.pointChart,
      RESPointTuples.chart, Set.mem_singleton_iff]
    constructor <;> (rintro rfl; funext i; fin_cases i; rfl)
  have hiso : RVUnderlyingIsomorphisms.Iso (RESFibreObjects.point C.base).toChart
      (RESPointTuples.chart C.base 1) :=
    RVUnderlyingIsomorphisms.ofMap (RESFibreObjects.point C.base).toChart
      (RESPointTuples.chart C.base 1) id
      (RVSharpCharts.identity_graph_definable C.base _ (RESFibreObjects.point C.base).domain_definable)
      ⟨fun _ hu => hdom ▸ hu, fun _ _ _ _ h => h, fun u hu => ⟨u, hdom.symm ▸ hu, rfl⟩⟩
  rw [nativeRVEvaluation_underlyingIso C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded _ _ hiso]
  exact Eb_singleton_one C

/-- **(a)**: for every `u ∈ RV^×` such that `{u}` is definable over the ground, the class of
`{u}` in degree one has bounded evaluation `𝔼_b([{u}]₁) = 1`. -/
theorem Eb_singleton (C : GammaGroundContext 𝕌) (u : RV0U) (hu0 : u ≠ rvZeroU)
    (hu : GammaGroundDefinable ambient.hc C.base (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    Eb C (rvModPClass (singletonObject C.base u hu0 hu)) = 1 :=
  Eb_point_eq_one C (singletonObject C.base u hu0 hu) ⟨fun _ => u, rfl⟩

/-! ## (b) The leading ball `u^♯` has volume one -/

/-- The leading ball `u^♯ = {y ∈ VF : rv(y) = u} ⊆ VF¹`, definable over `B`. -/
def leadingBall (B : Base (M := 𝕌)) (u : RV0U)
    (hu : GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) 1 0) where
  carrier := {q | rvLead (q.1 0) = u}
  definable := by
    let f : Map (DefSet.univ (rawMixedSpace (M := 𝕌) 1 0) B.real)
        (DefSet.univ (rawRVSpace (M := 𝕌) 1) B.real) :=
      (universalTupleRVMap B.real 1).comp
        (universalProductFst (rawVFSpace 1) (rawRVSpace 0) B.real)
    apply (hu.preimage f).congr
    intro q
    change (DiamondIntegral.Section2.tupleRV 𝕌 q.1 = fun _ => u) ↔ rvLead (q.1 0) = u
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext i
      fin_cases i
      exact h

/-- The leading ball `u^♯` as an object of `VF_*`. -/
def leadingBallObject (B : Base (M := 𝕌)) (u : RV0U)
    (hu : GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    VFStarObject B :=
  ⟨1, 0, leadingBall B u hu, fun _ => Set.toFinite _⟩

/-- `[u^♯] = [𝕃 {u}]` in `K VF_*`: the lift of `{u}` is `{(y, u) : rv(y) = u}`. -/
theorem leadingBall_vfClass_eq_lift (B : Base (M := 𝕌)) (u : RV0U) (hu0 : u ≠ rvZeroU)
    (hu : GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    vfClass (leadingBallObject B u hu) = vfClass (liftRV (singletonObject B u hu0 hu)) := by
  let L := liftRV (singletonObject B u hu0 hu)
  let A := leadingBallObject B u hu
  let F : (Fin 1 ⊕ Fin 1 → 𝕌) → Fin 1 ⊕ Fin 0 → 𝕌 :=
    fun z => Sum.elim (z ∘ Sum.inl) Fin.elim0
  have hF : B.real.DefinableMap LRV F := by
    intro i
    cases i with
    | inl i => exact Set.DefinableFun.proj LRV
    | inr i => exact i.elim0
  have hdom : ∀ c : (rawMixedSpace (M := 𝕌) 1 1).domain,
      F c.val ∈ (rawMixedSpace (M := 𝕌) 1 0).domain := fun c =>
    ⟨c.property.1, ⟨Fin.elim0, funext fun i => i.elim0⟩⟩
  let projGlobal : Map (DefSet.univ (rawMixedSpace (M := 𝕌) 1 1) B.real)
      (DefSet.univ (rawMixedSpace (M := 𝕌) 1 0) B.real) :=
    Map.ofCodes (DefSet.univ (rawMixedSpace (M := 𝕌) 1 1) B.real)
      (fun q => (q.1, Fin.elim0)) F hF hdom
      (fun _ => Prod.ext rfl (funext fun i => i.elim0))
  let g : GammaGroundMap L.domain A.domain :=
    GammaGroundMap.ofGlobal L.domain A.domain projGlobal (fun q => by
      obtain ⟨a, _, hv⟩ := (mem_gammaGroundObjectLift (singletonObject B u hu0 hu) q.val).mp q.property
      exact congrFun (hv.symm.trans a.property) (0 : Fin 1))
  have hg : Function.Bijective g := by
    constructor
    · intro q1 q2 hq
      have h1 : q1.val.1 = q2.val.1 := congrArg (fun x => x.val.1) hq
      obtain ⟨a1, ha1, _⟩ := (mem_gammaGroundObjectLift (singletonObject B u hu0 hu) q1.val).mp q1.property
      obtain ⟨a2, ha2, _⟩ := (mem_gammaGroundObjectLift (singletonObject B u hu0 hu) q2.val).mp q2.property
      have h2 : q1.val.2 = q2.val.2 := by
        have e1 : a1.val = fun _ => u := a1.property
        have e2 : a2.val = fun _ => u := a2.property
        rw [← ha1, ← ha2, e1, e2]
      exact Subtype.ext (Prod.ext h1 h2)
    · intro p
      have hmem : (p.val.1, fun _ : Fin 1 => u) ∈ L.domain.carrier := by
        refine ⟨⟨fun _ => u, rfl⟩, rfl, ?_⟩
        funext i
        fin_cases i
        exact p.property.symm
      refine ⟨⟨(p.val.1, fun _ => u), hmem⟩, Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))⟩
  let e_hom : A ⟶ L := (GammaGroundBijection.mk g hg).symm
  let e : A ≅ L :=
    { hom := e_hom
      inv := CategoryTheory.Groupoid.inv e_hom
      hom_inv_id := CategoryTheory.Groupoid.comp_inv e_hom
      inv_hom_id := CategoryTheory.Groupoid.inv_comp e_hom }
  exact congrArg Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass_iso e)

/-- `∫ [u^♯] = [{u}]₁`. -/
theorem hkIntegral_leadingBall (C : GammaGroundContext 𝕌) (u : RV0U) (hu0 : u ≠ rvZeroU)
    (hu : GammaGroundDefinable ambient.hc C.base (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    hkIntegral C (vfClass (leadingBallObject C.base u hu)) =
      rvModPClass (singletonObject C.base u hu0 hu) := by
  rw [leadingBall_vfClass_eq_lift C.base u hu0 hu, hkIntegral_lift]

/-- **(b)**: for every `u ∈ RV^×` such that `{u}` is definable over `𝕊 = ℂ((t))`, the leading
ball `u^♯` has motivic volume `Vol(u^♯) = Θ(𝔼_b(∫ [u^♯])) = Θ(𝔼_b([{u}]₁)) = 1`. -/
theorem Vol_leadingBall (u : RV0U) (hu0 : u ≠ rvZeroU)
    (hu : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1) {fun _ => u}) :
    VolObj (leadingBallObject S_base u hu) = 1 := by
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply,
    hkIntegral_leadingBall S_context u hu0 hu, Eb_singleton S_context u hu0 hu, map_one]

/-! ## The example `u = rv(t)` -/

/-- `rv(t) ≠ 0`. -/
theorem rv_t_ne_zero : rvLead tElem ≠ rvZeroU := by
  intro h0
  have ht : tElem = 0 := (DiamondIntegral.Section2.rv_eq_zero_iff tElem).mp h0
  have hval : Values.vfValueHom tElem = (Milnor.piV ambient).val := Milnor.value_tN ambient
  rw [ht, map_zero, ← Values.infinity_eq_zero] at hval
  exact (Milnor.piV ambient).property hval.symm

/-- `{rv(t)}` is definable over `𝕊`. -/
theorem rv_t_singleton_definable :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1) {fun _ => rvLead tElem} := by
  rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
  exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
    (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)

/-- `Vol(rv(t)^♯) = 1`. -/
theorem Vol_leadingBall_rv_t :
    VolObj (leadingBallObject S_base (rvLead tElem) rv_t_singleton_definable) = 1 :=
  Vol_leadingBall _ rv_t_ne_zero rv_t_singleton_definable

end AllExponent.Section2
