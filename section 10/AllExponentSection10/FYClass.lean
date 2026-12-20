import AllExponentSection10.FYObjects

/-! # Section 10: the convolutions of `∫^ac_ϑ[h]` (the core of Proposition 10.1 (b))

Let `h : S → ϑ₁^♯♯ × (1/λ)^♯♯` be definable over `𝕊₀` (a leading-term map `L` of Section 4 with
labels in `ϑ₁^♯ × (1/λ)^♯`), and let `P` present its fibers as in the second condition of
[FY, Definition 5.23] (`FYFibrePresentation L`), with objects `U_{ν,r}`.

* `psi_fyClass`: `Ψ̇_ϑ` and `Ψ̈_ϑ` of the class `[⋃_r U_r × r]` of [FY, Remark 5.27] are those of the
  angular class `∫^ac[S, rv ∘ h]` of Section 4.

Proof (the paper's proof of Proposition 10.1 (b)). Adjoining the target values `a = h(x)` to the
lifting coordinates gives a presentation (4.1) of `(S, rv ∘ h)`: its objects are the sets
`⋃_r U_{ν,r} × r` with the labels `(ξ, r) ↦ r` and the designated maps `(ξ, r) ↦ (p_{ν,r}(ξ), r)`,
and its bijections send `x` to `((h(x), y), (ξ, rv(h(x))))`, where `(y, ξ)` is the image of `x` in
the lift `𝕃 U_{ν,h(x)}`. By Lemma 4.6 its class is `∫^ac[S, rv ∘ h]`. Its objects have the same
underlying sets and labels as those of [FY, Remark 5.27]; only the designated maps differ, so
Remark 2.2 gives the equalities. -/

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

variable {n : ℕ} {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
  {ϑ : WeightSeq}

private theorem labelSpace_ne_zero (ϑ : WeightSeq) {r : Fin 2 → RV0U}
    (hr : r ∈ (labelSpace ϑ).carrier) (i : Fin 2) : (r i).val ≠ iRVZero := by
  fin_cases i
  · intro hz
    exact (ratVal ϑ.w1).property (hr.1.symm.trans ((Values.vrv_eq_infinity_iff (r 0)).mpr hz))
  · intro hz
    exact (ratVal (1 / ((ϑ.lam : ℕ) : ℚ))).property
      (hr.2.symm.trans ((Values.vrv_eq_infinity_iff (r 1)).mpr hz))

/-- Global definable map `(a, (y, ξ)) ↦ ((y, a), (ξ, rv(a)))` adjoining the target value `a ∈ VF²`
to the lifting coordinates and its leading term `rv(a)` to the `RV`-coordinates. -/
private def adjoinTargetGlobal (k m : ℕ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (paramMixedSpace 2 k m) S0_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ
        (rawMixedSpace (M := 𝕌) (k + 2) (m + 2)) S0_base.real) :=
  let R := S0_base.real
  let aMap := universalProductFst (rawVFSpace (M := 𝕌) 2) (rawMixedSpace (M := 𝕌) k m) R
  let yξMap := universalProductSnd (rawVFSpace (M := 𝕌) 2) (rawMixedSpace (M := 𝕌) k m) R
  let yMap := (universalProductFst (rawVFSpace (M := 𝕌) k) (rawRVSpace (M := 𝕌) m) R).comp yξMap
  let ξMap := (universalProductSnd (rawVFSpace (M := 𝕌) k) (rawRVSpace (M := 𝕌) m) R).comp yξMap
  let yaMap := (vfAppendMap R k 2).comp ((yMap.pair aMap).corestrict (fun _ => Set.mem_univ _))
  let rvaMap := (universalTupleRVMap R 2).comp aMap
  let ξrvaMap := (rvAppendMap R m 2).comp ((ξMap.pair rvaMap).corestrict (fun _ => Set.mem_univ _))
  (yaMap.pair ξrvaMap).corestrict (fun _ => Set.mem_univ _)

/-- On `P.objDomain ν`, the fiber domain and designated map at any representative `a ∈ r^♯` agree
with those chosen by `P.objLift`. -/
private theorem fyObj_p_eq (L : LeadingTermMap S (labelSpace ϑ)) (P : FYFibrePresentation L)
    (ν : Fin P.N) (u : P.objDomain ν) (a : Fin 2 → VFU)
    (hr : (fun i => rvU (a i)) = (fun i : Fin 2 => u.val (Fin.natAdd (P.P ν).family.arity i))) :
    (a, fun j : Fin (P.P ν).family.arity => u.val (Fin.castAdd 2 j)) ∈
      (P.P ν).family.domain.carrier ∧
    ((P.obj ν).p u).val =
      (P.P ν).family.volume
        (a, fun j : Fin (P.P ν).family.arity => u.val (Fin.castAdd 2 j)) := by
  have hspec := Classical.epsilon_spec u.property.2
  have hrv_eq : (fun i => rvU (P.objLift ν u.val i)) = (fun i => rvU (a i)) :=
    hspec.1.trans hr.symm
  have hrv_mem : (fun i => rvU (P.objLift ν u.val i)) ∈ (labelSpace ϑ).carrier :=
    hspec.1.symm ▸ u.property.1
  exact ⟨(P.uniform_domain ν (P.objLift ν u.val) a hrv_eq hrv_mem _).mp hspec.2,
    P.uniform_volume ν (P.objLift ν u.val) a hrv_eq hrv_mem _ hspec.2⟩

/-- The object `U_ν = ⋃_r U_{ν,r} × r` with the designated map `(ξ, r) ↦ (p_{ν,r}(ξ), r)` obtained
by adjoining the label coordinates. -/
private def fyObjWithTarget (L : LeadingTermMap S (labelSpace ϑ)) (P : FYFibrePresentation L)
    (ν : Fin P.N) : LabelledRVObject (labelSpace ϑ) ((P.P ν).family.k + 2) where
  arity := (P.obj ν).arity
  domain := (P.obj ν).domain
  p := gammaGroundRVAppendTargets.comp ((P.obj ν).p.pair (P.obj ν).label.toUniv)
  label := (P.obj ν).label
  nonzero u i := by
    change (rvAppend ((P.obj ν).p u).val ((P.obj ν).label u).val i).val ≠ iRVZero
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [rvAppend, Fin.append_left] using (P.obj ν).nonzero u j
    · simpa only [rvAppend, Fin.append_right] using
        labelSpace_ne_zero ϑ ((P.obj ν).label u).property j
  fibre_finite r y := by
    refine ((P.obj ν).fibre_finite r (y ∘ Fin.castAdd 2)).subset ?_
    rintro u ⟨hlbl, hp⟩
    refine ⟨hlbl, ?_⟩
    change rvAppend ((P.obj ν).p u).val ((P.obj ν).label u).val = y at hp
    funext j
    have hj := congrFun hp (Fin.castAdd 2 j)
    simpa only [rvAppend, Fin.append_left, Function.comp_apply] using hj

private theorem fyObjWithTarget_p_finite (L : LeadingTermMap S (labelSpace ϑ))
    (P : FYFibrePresentation L) (ν : Fin P.N) (y : Fin ((P.P ν).family.k + 2) → RV0U) :
    {u : (fyObjWithTarget L P ν).domain | ((fyObjWithTarget L P ν).p u).val = y}.Finite := by
  by_cases hr : (y ∘ Fin.natAdd (P.P ν).family.k) ∈ (labelSpace ϑ).carrier
  · let r : labelSpace ϑ := ⟨y ∘ Fin.natAdd (P.P ν).family.k, hr⟩
    refine ((P.obj ν).fibre_finite r (y ∘ Fin.castAdd 2)).subset ?_
    intro u hp
    change rvAppend ((P.obj ν).p u).val ((P.obj ν).label u).val = y at hp
    refine ⟨Subtype.ext ?_, ?_⟩
    · funext i
      have hi := congrFun hp (Fin.natAdd (P.P ν).family.k i)
      simpa only [r, rvAppend, Fin.append_right, Function.comp_apply] using hi
    · funext j
      have hj := congrFun hp (Fin.castAdd 2 j)
      simpa only [rvAppend, Fin.append_left, Function.comp_apply] using hj
  · refine Set.finite_empty.subset ?_
    intro u hp
    exfalso
    apply hr
    change rvAppend ((P.obj ν).p u).val ((P.obj ν).label u).val = y at hp
    have hlbl : ((P.obj ν).label u).val = y ∘ Fin.natAdd (P.P ν).family.k := by
      funext i
      have hi := congrFun hp (Fin.natAdd (P.P ν).family.k i)
      simpa only [rvAppend, Fin.append_right, Function.comp_apply] using hi
    exact hlbl ▸ ((P.obj ν).label u).property

/-- Adjoining the target values `a = h(x)` to the lifting coordinates turns a fiberwise presentation
`P` into a presentation (4.1) of `(S, rv ∘ h)`. -/
private def fyPresentation (L : LeadingTermMap S (labelSpace ϑ)) (P : FYFibrePresentation L) :
    Presentation L := by
  let graphMap : GammaGroundMap S (fyFibres L) :=
    (L.h.pair (GammaGroundMap.id S).toUniv).corestrict fun x => ⟨x, rfl, rfl⟩
  let part (ν : Fin P.N) := graphMap.preimage (P.P ν).piece
  have hpart (ν : Fin P.N) : (part ν).carrier ⊆ S.carrier :=
    graphMap.preimage_subset (P.P ν).piece
  let toPiece (ν : Fin P.N) : GammaGroundMap (part ν) (P.P ν).piece :=
    (graphMap.restrict (hpart ν)).corestrict fun x => by
      obtain ⟨a, ha, hmem⟩ := x.property
      have heq : a = ⟨x.val, hpart ν x.property⟩ := Subtype.ext ha
      change (graphMap ⟨x.val, hpart ν x.property⟩).val ∈ (P.P ν).piece.carrier
      exact heq ▸ hmem
  let pieceMap (ν : Fin P.N) :
      GammaGroundMap (P.P ν).piece
        (GammaGroundDefSet.univ ambient.hc S0_base
          (paramMixedSpace 2 (P.P ν).family.k (P.P ν).family.arity)) :=
    { toFun := fun z => ⟨(P.P ν).map z.val, Set.mem_univ _⟩
      graph_definable := by
        apply (P.P ν).map_definable.congr
        intro w
        constructor
        · rintro ⟨hw, hm⟩
          exact ⟨⟨w.1, hw⟩, rfl, hm⟩
        · rintro ⟨a, ha, hm⟩
          exact ⟨ha ▸ a.property, ha ▸ hm⟩ }
  let adjoinMap (ν : Fin P.N) :
      GammaGroundMap
        (GammaGroundDefSet.univ ambient.hc S0_base
          (paramMixedSpace 2 (P.P ν).family.k (P.P ν).family.arity))
        (GammaGroundDefSet.univ ambient.hc S0_base
          (rawMixedSpace (M := 𝕌) ((P.P ν).family.k + 2) ((P.P ν).family.arity + 2))) :=
    GammaGroundMap.ofGlobal _ _
      (adjoinTargetGlobal (P.P ν).family.k (P.P ν).family.arity) (fun _ => Set.mem_univ _)
  let liftMap (ν : Fin P.N) : GammaGroundMap (part ν) (labelledLift (fyObjWithTarget L P ν)) :=
    ((adjoinMap ν).comp ((pieceMap ν).comp (toPiece ν))).corestrict fun x => by
      let xS : S := ⟨x.val, hpart ν x.property⟩
      let z := (toPiece ν x).val
      have hz : z ∈ (P.P ν).piece.carrier := (toPiece ν x).property
      let w := (P.P ν).map z
      have hfst : w.1 = (L.h xS).val := (P.P ν).map_fst z hz
      have hlift : w ∈ (P.P ν).family.liftCarrier := by
        rw [← (P.P ν).map_image]
        exact ⟨z, hz, rfl⟩
      let u : Fin ((P.P ν).family.arity + 2) → RV0U := rvAppend w.2.2 (fun i => rvU (w.1 i))
      have hu_right : (fun i : Fin 2 => u (Fin.natAdd (P.P ν).family.arity i)) =
          fun i => rvU (w.1 i) := by
        funext i
        exact Fin.append_right w.2.2 (fun j => rvU (w.1 j)) i
      have hu_left : (fun j : Fin (P.P ν).family.arity => u (Fin.castAdd 2 j)) = w.2.2 := by
        funext j
        exact Fin.append_left w.2.2 (fun i => rvU (w.1 i)) j
      have hu : u ∈ (P.objDomain ν).carrier := by
        refine ⟨?_, w.1, hu_right.symm, ?_⟩
        · rw [hu_right, hfst]
          exact L.mem xS
        · rw [hu_left]
          exact hlift.1
      refine ⟨hu, ?_⟩
      have hp : ((P.obj ν).p ⟨u, hu⟩).val = DiamondIntegral.Section2.tupleRV 𝕌 w.2.1 := by
        have hpeq := (fyObj_p_eq L P ν ⟨u, hu⟩ w.1 hu_right.symm).2
        rw [hu_left] at hpeq
        exact hpeq.trans hlift.2
      change DiamondIntegral.Section2.tupleRV 𝕌 (vfAppend w.2.1 w.1) =
        rvAppend ((P.obj ν).p ⟨u, hu⟩).val ((P.obj ν).label ⟨u, hu⟩).val
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [DiamondIntegral.Section2.tupleRV, vfAppend, rvAppend,
          Fin.append_left, hp]
      · simp only [DiamondIntegral.Section2.tupleRV, vfAppend, rvAppend,
          Fin.append_right]
        exact (congrFun hu_right j).symm
  have liftMap_val (ν : Fin P.N) (x : part ν) :
      (liftMap ν x).val =
        (vfAppend ((P.P ν).map ((toPiece ν x).val)).2.1 ((P.P ν).map ((toPiece ν x).val)).1,
         rvAppend ((P.P ν).map ((toPiece ν x).val)).2.2
           (fun i => rvU (((P.P ν).map ((toPiece ν x).val)).1 i))) := rfl
  let bij (ν : Fin P.N) : GammaGroundBijection (part ν) (labelledLift (fyObjWithTarget L P ν)) :=
    { map := liftMap ν
      bijective := by
        constructor
        · intro x₁ x₂ hx
          have hval := congrArg Subtype.val hx
          rw [liftMap_val, liftMap_val] at hval
          obtain ⟨hvf_eq, hrv_eq⟩ := Prod.mk.inj hval
          have hvf := vfAppend_injective (a₁ := (_, _)) (a₂ := (_, _)) hvf_eq
          have hrv := rvAppend_injective (a₁ := (_, _)) (a₂ := (_, _)) hrv_eq
          obtain ⟨hy_eq, ha_eq⟩ := Prod.mk.inj hvf
          obtain ⟨hξ_eq, _⟩ := Prod.mk.inj hrv
          have hmap : (P.P ν).map (toPiece ν x₁).val = (P.P ν).map (toPiece ν x₂).val :=
            Prod.ext ha_eq (Prod.ext hy_eq hξ_eq)
          have hz := (P.P ν).map_injOn (toPiece ν x₁).property (toPiece ν x₂).property hmap
          exact Subtype.ext (congrArg Prod.snd hz)
        · intro q
          obtain ⟨hu, hvol⟩ := q.property
          change DiamondIntegral.Section2.tupleRV 𝕌 q.val.1 =
            rvAppend ((P.obj ν).p ⟨q.val.2, hu⟩).val ((P.obj ν).label ⟨q.val.2, hu⟩).val at hvol
          let y : Fin (P.P ν).family.k → VFU := q.val.1 ∘ Fin.castAdd 2
          let a : Fin 2 → VFU := q.val.1 ∘ Fin.natAdd (P.P ν).family.k
          let ξ : Fin (P.P ν).family.arity → RV0U := q.val.2 ∘ Fin.castAdd 2
          have hr : (fun i => rvU (a i)) =
              (fun i : Fin 2 => q.val.2 (Fin.natAdd (P.P ν).family.arity i)) := by
            funext i
            have hi := congrFun hvol (Fin.natAdd (P.P ν).family.k i)
            simp only [DiamondIntegral.Section2.tupleRV, rvAppend, Fin.append_right] at hi
            exact hi
          obtain ⟨hdom, hp⟩ := fyObj_p_eq L P ν ⟨q.val.2, hu⟩ a hr
          have hvol_eq : (P.P ν).family.volume (a, ξ) = DiamondIntegral.Section2.tupleRV 𝕌 y := by
            change (P.P ν).family.volume (a, fun j => q.val.2 (Fin.castAdd 2 j)) = _
            rw [← hp]
            funext j
            have hj := congrFun hvol (Fin.castAdd 2 j)
            simp only [DiamondIntegral.Section2.tupleRV, rvAppend, Fin.append_left] at hj
            exact hj.symm
          have hlift : (a, (y, ξ)) ∈ (P.P ν).family.liftCarrier := ⟨hdom, hvol_eq⟩
          rw [← (P.P ν).map_image] at hlift
          obtain ⟨z, hz, hmap⟩ := hlift
          obtain ⟨x, hx_val, hx_h⟩ := (P.P ν).piece_subset hz
          have hz_eq : ((L.h x).val, x.val) = z := Prod.ext hx_h hx_val
          have hx_part : x.val ∈ (part ν).carrier := ⟨x, rfl, by
            change ((L.h x).val, x.val) ∈ (P.P ν).piece.carrier
            exact hz_eq.symm ▸ hz⟩
          refine ⟨⟨x.val, hx_part⟩, Subtype.ext ?_⟩
          rw [liftMap_val]
          have hto : (toPiece ν ⟨x.val, hx_part⟩).val = z := by
            change ((L.h ⟨x.val, hpart ν hx_part⟩).val, x.val) = z
            exact hz_eq
          rw [hto, hmap]
          apply Prod.ext
          · exact Fin.append_castAdd_natAdd
          · change rvAppend ξ (fun i => rvU (a i)) = q.val.2
            rw [hr]
            exact Fin.append_castAdd_natAdd }
  refine
    { N := P.N
      deg := fun ν => (P.P ν).family.k + 2
      obj := fyObjWithTarget L P
      p_finite := fyObjWithTarget_p_finite L P
      part := part
      part_subset := hpart
      disjoint := ?_
      cover := ?_
      bij := bij
      label := ?_ }
  · intro ν μ hne
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, hν⟩ ⟨b, hb, hμ⟩
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact Set.disjoint_left.mp (P.disjoint ν μ hne) hν hμ
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν⟩
      exact hpart ν hν
    · intro hx
      have hmem : ((L.h ⟨x, hx⟩).val, x) ∈ (fyFibres L).carrier := ⟨⟨x, hx⟩, rfl, rfl⟩
      rw [← P.cover, Set.mem_iUnion] at hmem
      obtain ⟨ν, hν⟩ := hmem
      exact ⟨ν, ⟨x, hx⟩, rfl, hν⟩
  · intro ν x
    refine ⟨(liftMap ν x).property.1, Subtype.ext ?_⟩
    have hfst : ((P.P ν).map (toPiece ν x).val).1 =
        (L.h ⟨x.val, hpart ν x.property⟩).val :=
      (P.P ν).map_fst (toPiece ν x).val (toPiece ν x).property
    funext i
    change ((liftMap ν x).val.2) (Fin.natAdd (P.P ν).family.arity i) =
      DiamondIntegral.Section2.rv 𝕌 ((L.h ⟨x.val, hpart ν x.property⟩).val i)
    rw [liftMap_val]
    simp only [rvAppend, Fin.append_right, hfst, rvU]

/-- For every presentation `P` of the fibers of `h : S → ϑ₁^♯♯ × (1/λ)^♯♯` as in the second
condition of [FY, Definition 5.23], `Ψ̇_ϑ` and `Ψ̈_ϑ` of the class `[⋃_r U_r × r]` of
[FY, Remark 5.27] are those of `∫^ac[S, rv ∘ h]`. -/
theorem psi_fyClass (L : LeadingTermMap S (labelSpace ϑ)) (P : FYFibrePresentation L)
    (hϑ : 2 ≤ ϑ.len) :
    psiDot ϑ hϑ P.fyClass = psiDot ϑ hϑ (intAc L) ∧
      psiDdot ϑ hϑ P.fyClass = psiDdot ϑ hϑ (intAc L) := by
  let Q : Presentation L := fyPresentation L P
  rw [intAc_eq_ii ϑ L Q, FYFibrePresentation.fyClass, Presentation.cls,
    map_sum, map_sum, map_sum, map_sum]
  constructor
  · refine Finset.sum_congr rfl fun ν _ => ?_
    exact (remark_2_2_psi ϑ hϑ (P.obj ν) (Q.obj ν)
      ⟨GammaGroundBijection.id (P.objDomain ν), fun _ => rfl⟩).1
  · refine Finset.sum_congr rfl fun ν _ => ?_
    exact (remark_2_2_psi ϑ hϑ (P.obj ν) (Q.obj ν)
      ⟨GammaGroundBijection.id (P.objDomain ν), fun _ => rfl⟩).2.1

/-- If `h : S → ϑ₁^♯♯ × (1/λ)^♯♯` satisfies the two conditions of [FY, Definition 5.23], then
`Ψ̇_ϑ(∫^ac_ϑ[h]) = Ψ̇_ϑ(∫^ac[S, rv ∘ h])` and `Ψ̈_ϑ(∫^ac_ϑ[h]) = Ψ̈_ϑ(∫^ac[S, rv ∘ h])`. -/
theorem psi_fyIntAc (L : LeadingTermMap S (labelSpace ϑ)) (hL : FYConditions L)
    (hϑ : 2 ≤ ϑ.len) :
    psiDot ϑ hϑ (fyIntAc L) = psiDot ϑ hϑ (intAc L) ∧
      psiDdot ϑ hϑ (fyIntAc L) = psiDdot ϑ hϑ (intAc L) := by
  unfold fyIntAc
  rw [dite_eq_left hL]
  exact psi_fyClass L _ hϑ

end AllExponent.Section10
