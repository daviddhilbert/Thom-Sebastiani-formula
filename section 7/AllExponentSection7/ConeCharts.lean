import AllExponentSection6

/-! # Section 7: cone charts

The combination of Lemma 3.2 over `ℂ` and Lemma 3.3 over `ℂ` used in Sections 6 and 7: for
`A ⊆ VF^m` and a leading-term map `ρ : A → RV^e` (nonzero coordinates), both definable over `ℂ`,
there are finitely many charts `Z_i × D_i^♯` (`ConeChart e`: `Z_i ⊆ (𝕂^×)^{m_i}` definable over `ℂ`,
`D_i ⊆ Γ^{k_i}` a relatively open rational cone, the coordinates of `ρ` represented by monomials
`z^{α_j} u^{a_j}`) such that, for every `T ⊆ RV^e` definable over `𝕊`, the volume of
`{x ∈ A : ρ(x) ∈ T}` is the sum over `i` of `Θ 𝔼_b` of
`{(z, u) ∈ Z_i × D_i^♯ : (z^{α_j} u^{a_j})_j ∈ T}` (`coneCharts_volume`). Moreover the charts can be
chosen with `Z_i` nonempty and with every point of `Z_i × D_i^♯` realizing a value of `ρ`
(`coneCharts_volume_realized`).

The value sets are cones (not only polyhedra) because no rational value occurs over `ℂ`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section7

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5

/-- A cone chart `Z × D^♯` with `e` monomial coordinates: `Z ⊆ (𝕂^×)^m` definable over `ℂ`, a
relatively open rational cone `D ⊆ Γ^k`, and the coordinates `z^{α_j} u^{a_j}`, `j < e`. -/
structure ConeChart (e : ℕ) where
  m : ℕ
  k : ℕ
  Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m)
  Z_subset : Z.carrier ⊆ residueTorus m
  D : Set (Fin k → GammaU)
  D_cone : IsRelOpenRatCone D
  α : Fin e → Fin m → ℤ
  a : Fin e → Fin k → ℤ

/-- The coordinates `z` of a point of `(RV^×)^{m + k}`. -/
def ConeChart.zPart {e : ℕ} (P : ConeChart e) (x : Fin (P.m + P.k) → RVU) :
    Fin P.m → RVU := x ∘ Fin.castAdd P.k

/-- The coordinates `u` of a point of `(RV^×)^{m + k}`. -/
def ConeChart.uPart {e : ℕ} (P : ConeChart e) (x : Fin (P.m + P.k) → RVU) :
    Fin P.k → RVU := x ∘ Fin.natAdd P.m

/-- The coordinate `z^{α_j} u^{a_j}`. -/
def ConeChart.coord {e : ℕ} (P : ConeChart e) (j : Fin e)
    (x : Fin (P.m + P.k) → RVU) : RVU :=
  monomial (P.zPart x) (P.α j) * monomial (P.uPart x) (P.a j)

/-! ## Private helpers: base change, value lifts, and cone chart partition over `ℂ` -/

private theorem definable_S_of_C {k : ℕ} (sn : Fin k → SortTag) (A : Set (Fin k → 𝕌))
    (hA : DefinableOverBase C_base sn A) :
    DefinableOverBase S_base sn A :=
  hA.eliminate_definable_params
    (fun _ ha => (subset_closureBase S_base).1 (Remark815.CC_sub_real ambient ha))
    (fun _ h => h.elim)

private def prependEmptyVFC (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q C_base.real)
      (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) C_base.real) :=
  ((universalEmptyVFMap Q C_base.real).pair (Map.id (DefSet.univ Q C_base.real))).toUniv

private theorem emptyVF_prod_eta {T : Type} (q : (Fin 0 → VFU) × T) :
    (Fin.elim0, q.2) = q :=
  Prod.ext (Subsingleton.elim _ _) rfl

private def emptyVFSliceC {Q : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc C_base ((rawVFSpace (M := 𝕌) 0).prod Q)) :
    GammaGroundDefSet ambient.hc C_base Q :=
  ⟨{q | (Fin.elim0, q) ∈ D.carrier}, D.definable.preimage (prependEmptyVFC Q)⟩

private def emptyVFSliceMapC {Q R : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc C_base ((rawVFSpace (M := 𝕌) 0).prod Q))
    (f : ((rawVFSpace (M := 𝕌) 0).prod Q).Carrier → R.Carrier)
    (hf : GammaGroundDefinable ambient.hc C_base (((rawVFSpace (M := 𝕌) 0).prod Q).prod R)
      {z | z.1 ∈ D.carrier ∧ f z.1 = z.2}) :
    GammaGroundMap (emptyVFSliceC D) (GammaGroundDefSet.univ ambient.hc C_base R) where
  toFun u := ⟨f (Fin.elim0, u.val), Set.mem_univ _⟩
  graph_definable := by
    apply (hf.preimage (Map.prodUnivMap (prependEmptyVFC Q) (Map.id (DefSet.univ R C_base.real)))).congr
    intro z
    change ((Fin.elim0, z.1) ∈ D.carrier ∧ f (Fin.elim0, z.1) = z.2) ↔ _
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨hu ▸ u.property, hu ▸ he⟩

private theorem transferredMixedBijectionC_val {a b c d : ℕ}
    {X : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) a b)}
    {Y : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) c d)}
    (f : GammaGroundBijection X Y) (x : sortedTransferMixedDomain definable_S_of_C X) :
    ((sortedTransferMixedBijection definable_S_of_C f).map x).val =
      (f.map ⟨x.val, x.property⟩).val := by
  change ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y)).symm
    (nativeMixedDomainEquiv Y (f.map ((nativeMixedDomainEquiv X).symm
      (nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C X) x))))).val = _
  rw [show nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C X) x =
    nativeMixedDomainEquiv X ⟨x.val, x.property⟩ from rfl, Equiv.symm_apply_apply]
  change ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y)).symm
    ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y))
      ⟨_, (f.map ⟨x.val, x.property⟩).property⟩)).val = _
  rw [Equiv.symm_apply_apply]

open Section3RVCodeBridge in
private def rvLabelCToS {k e : ℕ}
    {U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) k)}
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    GammaGroundMap (sortedTransferRVDomain definable_S_of_C U)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :=
  (mapOfRaw (rawDomain U) (definable_S_of_C _ _ (rawDomain_definable U)) (rawMap f)
    (definable_S_of_C _ _ (rawMap_definable f)) (by
      rintro _ ⟨u, hu, rfl⟩ i
      rw [rawMap_apply f ⟨u, hu⟩]
      exact ((f ⟨u, hu⟩).val i).property)).comp
    (sortedTransferRVRawBijection definable_S_of_C U).map

open Section3RVCodeBridge in
private theorem rvLabelCToS_val {k e : ℕ}
    {U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) k)}
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (u : sortedTransferRVDomain definable_S_of_C U) :
    (rvLabelCToS f u).val = (f ⟨u.val, u.property⟩).val := by
  apply rvValues_injective
  exact rawMap_apply f ⟨u.val, u.property⟩

private theorem valueLiftsC {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver C_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
      (part : Fin N → GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
      (hpart : ∀ i, (part i).carrier ⊆ A.carrier)
      (f : ∀ i, GammaGroundBijection (part i) (gammaGroundObjectLift (U i))),
      (∀ i j, i ≠ j → Disjoint (part i).carrier (part j).carrier) ∧
      (∀ x, x ∈ A.carrier ↔ ∃ i, x ∈ (part i).carrier) ∧
      ∀ i (a : part i), ∃ u : (U i).domain, u.val = ((f i).map a).val.2 ∧
        (label i u).val = (ρ ⟨a.val, hpart i a.property⟩).val := by
  let sourceProj := universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawMixedSpace m 0) C_base.real
  let paramA : GammaGroundDefSet ambient.hc C_base (AllExponent.Section3.paramMixedSpace 0 m 0) :=
    ⟨{x | x.2 ∈ A.carrier}, A.definable.preimage sourceProj⟩
  let forgetParam : GammaGroundMap paramA A :=
    GammaGroundMap.ofGlobal paramA A sourceProj (fun x => x.property)
  obtain ⟨N, pieces, hdisjoint, hcover⟩ := AllExponent.Section3.lemma_3_2_C paramA (ρ.comp forgetParam)
  let F (i : Fin N) := (pieces i).family
  let part (i : Fin N) := emptyVFSliceC (pieces i).piece
  have hpart (i : Fin N) : (part i).carrier ⊆ A.carrier :=
    fun _ hx => (pieces i).piece_subset hx
  let volume (i : Fin N) :=
    emptyVFSliceMapC (R := rawRVSpace (F i).k) (F i).domain (F i).volume (F i).volume_definable
  let U (i : Fin N) : RVObjectOver C_base (F i).k :=
    { arity := (F i).arity
      domain := emptyVFSliceC (F i).domain
      volume := volume i
      finite := fun y => by
        apply (((F i).volume_finite Fin.elim0 y.val).preimage Subtype.val_injective.injOn).subset
        intro u hu
        exact ⟨u.property, congrArg Subtype.val hu⟩
      nonzero := fun u j => (F i).volume_ne_zero _ u.property j }
  let label (i : Fin N) :=
    emptyVFSliceMapC (R := rawRVSpace e) (F i).domain (F i).label (F i).label_definable
  have hlift (i : Fin N) (q : (rawMixedSpace (M := 𝕌) (F i).k (F i).arity).Carrier) :
      q ∈ (gammaGroundObjectLift (U i)).carrier ↔ (Fin.elim0, q) ∈ (F i).liftCarrier := by
    constructor
    · rintro ⟨u, hu, he⟩
      change (Fin.elim0, q.2) ∈ (F i).domain.carrier ∧
        (F i).volume (Fin.elim0, q.2) = DiamondIntegral.Section2.tupleRV 𝕌 q.1
      rw [← hu]
      exact ⟨u.property, he⟩
    · rintro ⟨hu, he⟩
      exact ⟨⟨q.2, hu⟩, rfl, he⟩
  let liftMap (i : Fin N) : GammaGroundMap (part i) (gammaGroundObjectLift (U i)) := by
    let Q := rawMixedSpace (M := 𝕌) (F i).k (F i).arity
    let R := (rawVFSpace (M := 𝕌) 0).prod Q
    let f := emptyVFSliceMapC (R := R) (pieces i).piece (pieces i).map (pieces i).map_definable
    let proj := GammaGroundMap.ofGlobal (GammaGroundDefSet.univ ambient.hc C_base R)
      (GammaGroundDefSet.univ ambient.hc C_base Q)
      (universalProductSnd (rawVFSpace (M := 𝕌) 0) Q C_base.real) (fun _ => Set.mem_univ _)
    refine (proj.comp f).corestrict ?_
    intro x
    apply (hlift i _).mpr
    change (Fin.elim0, ((pieces i).map (Fin.elim0, x.val)).2) ∈ (F i).liftCarrier
    rw [emptyVF_prod_eta, ← (pieces i).map_image]
    exact ⟨(Fin.elim0, x.val), x.property, rfl⟩
  have liftMap_val (i : Fin N) (x : part i) :
      (liftMap i x).val = ((pieces i).map (Fin.elim0, x.val)).2 := rfl
  let bij (i : Fin N) : GammaGroundBijection (part i) (gammaGroundObjectLift (U i)) :=
    { map := liftMap i
      bijective := by
        constructor
        · intro x x' hx
          have hs := congrArg Subtype.val hx
          rw [liftMap_val, liftMap_val] at hs
          have hmap := Prod.ext (Subsingleton.elim _ _) hs
          exact Subtype.ext (congrArg Prod.snd ((pieces i).map_injOn x.property x'.property hmap))
        · intro q
          have hq := (hlift i q.val).mp q.property
          rw [← (pieces i).map_image] at hq
          obtain ⟨x, hx, hmap⟩ := hq
          have hx' : (Fin.elim0, x.2) ∈ (pieces i).piece.carrier := by
            rwa [emptyVF_prod_eta]
          refine ⟨⟨x.2, hx'⟩, Subtype.ext ?_⟩
          rw [liftMap_val]
          change ((pieces i).map (Fin.elim0, x.2)).2 = q.val
          rw [emptyVF_prod_eta, hmap] }
  refine ⟨N, fun i => (F i).k, U, label, part, hpart, bij, ?_, ?_, ?_⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdisjoint i j hne) hi hj
  · intro x
    change (Fin.elim0, x) ∈ paramA.carrier ↔ ∃ i, (Fin.elim0, x) ∈ (pieces i).piece.carrier
    rw [← hcover, Set.mem_iUnion]
  · intro i x
    have hq := (hlift i _).mp (liftMap i x).property
    refine ⟨⟨(liftMap i x).val.2, hq.1⟩, rfl, ?_⟩
    have he := ((pieces i).map_label (Fin.elim0, x.val) x.property).symm
    have hparam := emptyVF_prod_eta ((pieces i).map (Fin.elim0, x.val))
    change (F i).label (Fin.elim0, (liftMap i x).val.2) = _
    rw [liftMap_val]
    exact (congrArg (fun q => (F i).label (q.1, q.2.2)) hparam).trans he

private def valueLiftCutC {d e : ℕ} (U : RVObjectOver C_base d)
    (label : GammaGroundMap U.domain (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) : RVObjectOver S_base d :=
  (sortedTransferRVObject definable_S_of_C U).restrict
    ((rvLabelCToS label).preimage T) ((rvLabelCToS label).preimage_subset T)

private theorem valueLiftsC_volume {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver C_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))),
      (∀ i (u : (U i).domain), ∃ a : A, (label i u).val = (ρ a).val) ∧
      ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
        (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)),
        (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
        VolObj (vfSetObject D) =
          ∑ i, ThetaEquiv (Eb S_context (rvModPClass (valueLiftCutC (U i) (label i) T))) := by
  obtain ⟨N, d, U, label, part, hpart, bij, hdis, hcov, hlabel⟩ := valueLiftsC A ρ
  refine ⟨N, d, U, label, ?_, ?_⟩
  · intro i u
    obtain ⟨y, hy⟩ := DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) ((U i).volume u).val
    let q : gammaGroundObjectLift (U i) := ⟨(y, u.val), u, rfl, hy.symm⟩
    obtain ⟨a, ha⟩ := (bij i).bijective.2 q
    obtain ⟨u', hu', hlabel'⟩ := hlabel i a
    rw [ha] at hu'
    have hu : u' = u := Subtype.ext hu'
    exact ⟨⟨a.val, hpart i a.property⟩, hu ▸ hlabel'⟩
  intro T D hD
  let X (i : Fin N) := valueLiftCutC (U i) (label i) T
  let V (i : Fin N) := (X i).domain
  have hV (i : Fin N) : (V i).carrier ⊆ (U i).domain.carrier :=
    (rvLabelCToS (label i)).preimage_subset T
  have hV_mem (i : Fin N) (u : (U i).domain) :
      u.val ∈ (V i).carrier ↔ (label i u).val ∈ T.carrier := by
    constructor
    · rintro ⟨u', hu, hv⟩
      rwa [rvLabelCToS_val, show (⟨u'.val, u'.property⟩ : (U i).domain) = u from Subtype.ext hu] at hv
    · intro hu
      exact ⟨⟨u.val, u.property⟩, rfl, (rvLabelCToS_val (label i) ⟨u.val, u.property⟩).symm ▸ hu⟩
  have hvolume (i : Fin N) (u : V i) :
      ((X i).volume u).val = ((U i).volume ⟨u.val, hV i u.property⟩).val :=
    sortedTransferRVVolume_value definable_S_of_C (U i) ⟨u.val, hV i u.property⟩
  have hlift (i : Fin N) (q : (rawMixedSpace (M := 𝕌) (d i) (U i).arity).Carrier) :
      q ∈ (liftRV (X i)).domain.carrier ↔
        q ∈ (gammaGroundObjectLift (U i)).carrier ∧ q.2 ∈ (V i).carrier := by
    constructor
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨⟨u.val, hV i u.property⟩, hu, (hvolume i u).symm.trans hv⟩, hu ▸ u.property⟩
    · rintro ⟨⟨u, hu, hv⟩, hq⟩
      have huV : u.val ∈ (V i).carrier := hu.symm ▸ hq
      exact ⟨⟨u.val, huV⟩, hu, (hvolume i ⟨u.val, huV⟩).trans hv⟩
  have hmem (i : Fin N) (a : part i) :
      a.val ∈ D.carrier ↔ ((bij i).map a).val.2 ∈ (V i).carrier := by
    obtain ⟨u, hu, he⟩ := hlabel i a
    rw [← hu, hV_mem, he, hD]
    constructor
    · rintro ⟨a', ha', hT⟩
      have ha : a' = ⟨a.val, hpart i a.property⟩ := Subtype.ext ha'
      rwa [ha] at hT
    · exact fun hT => ⟨⟨a.val, hpart i a.property⟩, rfl, hT⟩
  let f (i : Fin N) := sortedTransferMixedBijection definable_S_of_C (bij i)
  let piece (i : Fin N) := (f i).inverseImage (liftRV (X i)).domain
  have hpiece (i : Fin N) (x : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
      x ∈ (piece i).carrier ↔ x ∈ (part i).carrier ∧ x ∈ D.carrier := by
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h := ((hlift i _).mp ha).2
      rw [transferredMixedBijectionC_val (bij i) a] at h
      exact ⟨a.property, (hmem i ⟨a.val, a.property⟩).mpr h⟩
    · rintro ⟨hp, hx⟩
      let a : sortedTransferMixedDomain definable_S_of_C (part i) := ⟨x, hp⟩
      refine ⟨a, rfl, (hlift i _).mpr ⟨((f i).map a).property, ?_⟩⟩
      rw [show ((f i).map a).val = _ from transferredMixedBijectionC_val (bij i) a]
      exact (hmem i ⟨x, hp⟩).mp hx
  have hdisjoint (i j : Fin N) (hne : i ≠ j) : Disjoint (piece i).carrier (piece j).carrier :=
    Set.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (hdis i j hne) ((hpiece i x).mp hi).1 ((hpiece j x).mp hj).1
  have hcover (x : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
      x ∈ D.carrier ↔ ∃ i, x ∈ (piece i).carrier := by
    constructor
    · intro hx
      obtain ⟨a, ha, _⟩ := (hD x).mp hx
      obtain ⟨i, hi⟩ := (hcov x).mp (ha ▸ a.property)
      exact ⟨i, (hpiece i x).mpr ⟨hi, hx⟩⟩
    · rintro ⟨i, hi⟩
      exact ((hpiece i x).mp hi).2
  have hint : hkIntegral S_context (vfClass (vfSetObject D)) = ∑ i, rvModPClass (X i) := by
    change hkIntegral S_context (nativeVFClass (vfSetObject D)) = _
    rw [nativeVFClass_finite_partition (vfSetObject D) piece hdisjoint hcover, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let fi := (f i).restrictTarget (liftRV (X i)).domain (fun q hq => ((hlift i q).mp hq).1)
    rw [nativeVFClass_bijection _ (liftRV (X i)) fi]
    exact hkIntegral_lift S_context (X i)
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, map_sum, map_sum]
  rfl

private def zeroExtendGlobalMap (S : Set 𝕌) {K M : ℕ} (e : Fin K ↪o Fin M) :
    Map (DefSet.univ (rawRVUnitSpace (M := 𝕌) K) S)
      (DefSet.univ (rawRVSpace (M := 𝕌) M) S) := by
  let F : (Fin K → 𝕌) → (Fin M → 𝕌) := fun z i =>
    if h : ∃ j : Fin K, e j = i then z (Classical.choose h) else iRVZero
  have hFdef : S.DefinableMap LRV F := by
    intro i
    by_cases h : ∃ j : Fin K, e j = i
    · have hEq : (fun z : Fin K → 𝕌 => F z i) = (fun z => z (Classical.choose h)) := by
        funext z
        simp only [F, h, ↓reduceDIte]
      rw [hEq]
      exact Set.DefinableFun.proj LRV (i := Classical.choose h)
    · have hEq : (fun z : Fin K → 𝕌 => F z i) = (fun _ => iRVZero) := by
        funext z
        simp only [F, h, ↓reduceDIte]
      rw [hEq]
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvZero)).comp
          (show S.DefinableMap LRV (fun _ : Fin K → 𝕌 => Fin.elim0) from fun k => k.elim0)
  have hCode (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
      F c.val = rvValues (zeroExtend e ((rawRVUnitSpace (M := 𝕌) K).decode c)) := by
    have hdec := rvUnitValues_decode c
    funext i
    by_cases h : ∃ j : Fin K, e j = i
    · simp only [F, h, ↓reduceDIte, rvValues]
      let j₀ := Classical.choose h
      have hj₀ : e j₀ = i := Classical.choose_spec h
      have hze : zeroExtend e ((rawRVUnitSpace (M := 𝕌) K).decode c) i =
          (((rawRVUnitSpace (M := 𝕌) K).decode c j₀ : RVU) : RV0U) := by
        rw [← hj₀, zeroExtend_apply_emb]
      rw [hze]
      exact (congrFun hdec j₀).symm
    · simp only [F, h, ↓reduceDIte, rvValues]
      rw [zeroExtend_apply_of_notMem e _ (fun hi => h hi)]
      exact RVOperations.zero_val.symm
  have hdom (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
      F c.val ∈ (rawRVSpace (M := 𝕌) M).domain := by
    change F c.val ∈ Set.range rvValues
    rw [hCode c]
    exact Set.mem_range_self _
  refine Map.ofCodes _ (zeroExtend e) F hFdef hdom ?_
  intro c
  apply rvValues_injective
  exact ((Space.ofEmbedding_decode rvValues rvValues_injective (rawRVSpace M).domain_definable _)).trans (hCode c)

private theorem eb_eq_native {d : ℕ} (U : RVObjectOver S_base d) :
    Eb S_context (rvModPClass U) =
      nativeGroundRVEvaluation S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
        S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
        S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
        (Section3RVClassCuts.ordinaryClass U) := rfl

private theorem cone_chart_partition {d e : ℕ} (U₀ : RVObjectOver C_base d)
    (ρ : GammaGroundMap U₀.domain
      (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ u i, (ρ u).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ConeChart e),
      (∀ i, (P i).Z.carrier.Nonempty) ∧
      (∀ i (x : Fin ((P i).m + (P i).k) → RVU), (P i).zPart x ∈ (P i).Z.carrier →
        (fun j => vrv ((P i).uPart x j)) ∈ (P i).D →
        ∃ u : U₀.domain, (ρ u).val = fun j => ((P i).coord j x : RV0U)) ∧
      ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
        (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) U₀.arity))
        (hA : A.carrier ⊆ (sortedTransferRVObject definable_S_of_C U₀).domain.carrier)
        (_ : ∀ x, x ∈ A.carrier ↔ ∃ u : U₀.domain, u.val = x ∧ (ρ u).val ∈ T.carrier),
        ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
          (X : Fin N → RVObjectOver S_base d),
          (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
          (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
            (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
            (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
          ThetaEquiv (Eb S_context (rvModPClass
            ((sortedTransferRVObject definable_S_of_C U₀).restrict A hA))) =
            ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, K, f, Q, hD, hG, hd, hc⟩ := lemma_3_3_RV0 U₀.domain ρ
  have hw (i : Fin N) (j : Fin e) : ∃ l, f i l = Fin.natAdd U₀.arity j := by
    obtain ⟨y, hy⟩ := (Q i).nonempty
    have hyG : zeroExtend (f i) y ∈ graphSet0 U₀.domain ρ := by
      rw [← hc]
      exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
    obtain ⟨u, hu⟩ := hyG
    by_contra hn
    have he := congrFun hu (Fin.natAdd U₀.arity j)
    rw [zeroExtend_apply_of_notMem _ _ hn, Fin.append_right] at he
    exact hρ u j he.symm
  let w (i : Fin N) (j : Fin e) := Classical.choose (hw i j)
  have hw' (i : Fin N) (j : Fin e) : f i (w i j) = Fin.natAdd U₀.arity j :=
    Classical.choose_spec (hw i j)
  choose α a ha using fun (i : Fin N) (j : Fin e) => (Q i).coord (w i j)
  let P (i : Fin N) : ConeChart e :=
    ⟨(Q i).resArity, (Q i).valArity, (Q i).Z, (Q i).Z_subset, (Q i).D, hD i, α i, a i⟩
  have hgraph (i : Fin N) {y : Fin (K i) → RVU} (hy : y ∈ (Q i).carrier.carrier) :
      ∃ u : U₀.domain, zeroExtend (f i) y = Fin.append u.val (ρ u).val := by
    show zeroExtend (f i) y ∈ graphSet0 U₀.domain ρ
    rw [← hc]
    exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
  refine ⟨N, P, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨y, hy⟩ := (Q i).nonempty
    have hm : ((fun l => monomial y ((Q i).basis (.inl l))),
        (fun l => monomial y ((Q i).basis (.inr l)))) ∈ (Q i).Z.carrier ×ˢ sharp (Q i).D := by
      rw [← (Q i).image]
      exact ⟨y, hy, rfl⟩
    exact ⟨_, hm.1⟩
  · intro i x hz hu
    have hm : ((P i).zPart x, (P i).uPart x) ∈ (Q i).Z.carrier ×ˢ sharp (Q i).D := ⟨hz, hu⟩
    rw [← (Q i).image] at hm
    obtain ⟨y, hy, he⟩ := hm
    have h₁ : (fun l => monomial y ((Q i).basis (.inl l))) = (P i).zPart x :=
      congrArg Prod.fst he
    have h₂ : (fun l => monomial y ((Q i).basis (.inr l))) = (P i).uPart x :=
      congrArg Prod.snd he
    obtain ⟨u, huEq⟩ := hgraph i hy
    refine ⟨u, funext fun j => ?_⟩
    have hj := congrFun huEq (Fin.natAdd U₀.arity j)
    rw [Fin.append_right, ← hw' i j, zeroExtend_apply_emb, ha i j y hy, h₁, h₂] at hj
    exact hj.symm
  intro T A hA hU
  let U := (sortedTransferRVObject definable_S_of_C U₀).restrict A hA
  let G (i : Fin N) := sortedTransferRVDomain definable_S_of_C
    (⟨zeroExtend (f i) '' (Q i).carrier.carrier, hG i⟩ :
      GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) (U₀.arity + e)))
  let F (i : Fin N) := zeroExtendGlobalMap S_base.real (f i)
  let left := (rvSelectCoordinates (Fin.castAdd e)
    (DefSet.univ (rawRVSpace (M := 𝕌) (U₀.arity + e)) S_base.real))
  let right := (rvSelectCoordinates (Fin.natAdd U₀.arity)
    (DefSet.univ (rawRVSpace (M := 𝕌) (U₀.arity + e)) S_base.real))
  let Y (i : Fin N) : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (K i)) :=
    ⟨{y | y ∈ (Q i).carrier.carrier ∧ (zeroExtend (f i) y ∘ Fin.natAdd U₀.arity) ∈ T.carrier}, by
      apply (((G i).definable.preimage (F i)).inter (T.definable.preimage (right.comp (F i)))).congr
      intro y
      change ((zeroExtend (f i) y ∈ (G i).carrier) ∧ _) ↔ _
      suffices (zeroExtend (f i) y ∈ (G i).carrier) ↔ y ∈ (Q i).carrier.carrier by
        exact and_congr_left' this
      change (∃ z ∈ (Q i).carrier.carrier, zeroExtend (f i) z = zeroExtend (f i) y) ↔ _
      exact ⟨fun ⟨z, hz, hz'⟩ => (zeroExtend_injective (f i) hz') ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩⟩
  let g (i : Fin N) : GammaGroundMap (Y i)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) U₀.arity)) :=
    GammaGroundMap.ofGlobal _ _ (left.comp (F i)) (fun _ => Set.mem_univ _)
  have hg (i : Fin N) (y : Y i) :
      ∃ u : U₀.domain, (g i y).val = u.val ∧ (ρ u).val ∈ T.carrier ∧
        zeroExtend (f i) y.val = Fin.append u.val (ρ u).val := by
    obtain ⟨u, hu⟩ := hgraph i y.property.1
    have hleft : (g i y).val = u.val := by
      change zeroExtend (f i) y.val ∘ Fin.castAdd e = u.val
      funext j
      simp [Function.comp_apply, hu]
    have hright := y.property.2
    change zeroExtend (f i) y.val ∘ Fin.natAdd U₀.arity ∈ T.carrier at hright
    rw [hu, show Fin.append u.val (ρ u).val ∘ Fin.natAdd U₀.arity = (ρ u).val from
      funext (Fin.append_right u.val (ρ u).val)] at hright
    exact ⟨u, hleft, hright, hu⟩
  have hgi (i : Fin N) : Function.Injective (g i) := by
    intro y z hyz
    obtain ⟨u, hu, -, huy⟩ := hg i y
    obtain ⟨v, hv, -, hvz⟩ := hg i z
    have huv : u = v := Subtype.ext (hu.symm.trans ((congrArg Subtype.val hyz).trans hv))
    subst v
    exact Subtype.ext (zeroExtend_injective (f i) (huy.trans hvz.symm))
  have hcov (x : Fin U₀.arity → RV0U) :
      x ∈ U.domain.carrier ↔ ∃ i, x ∈ (g i).image.carrier := by
    constructor
    · intro hx
      obtain ⟨u, rfl, hu⟩ := (hU x).mp hx
      have hmem : Fin.append u.val (ρ u).val ∈ graphSet0 U₀.domain ρ := ⟨u, rfl⟩
      rw [← hc] at hmem
      obtain ⟨i, y, hy, he⟩ := Set.mem_iUnion.mp hmem
      have hyT : zeroExtend (f i) y ∘ Fin.natAdd U₀.arity ∈ T.carrier := by
        rw [he, show Fin.append u.val (ρ u).val ∘ Fin.natAdd U₀.arity = (ρ u).val from
          funext (Fin.append_right u.val (ρ u).val)]
        exact hu
      refine ⟨i, ⟨y, hy, hyT⟩, ?_⟩
      change zeroExtend (f i) y ∘ Fin.castAdd e = u.val
      rw [he]
      exact funext (Fin.append_left u.val (ρ u).val)
    · rintro ⟨i, y, rfl⟩
      obtain ⟨u, hu, huT, -⟩ := hg i y
      exact (hU _).mpr ⟨u, hu.symm, huT⟩
  have hdis (i j : Fin N) (hij : i ≠ j) :
      Disjoint (g i).image.carrier (g j).image.carrier := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy⟩ ⟨z, hz⟩
    obtain ⟨u, hu, -, huy⟩ := hg i y
    obtain ⟨v, hv, -, hvz⟩ := hg j z
    have huv : u = v := Subtype.ext (hu.symm.trans (hy.trans (hz.symm.trans hv)))
    subst v
    exact Set.disjoint_left.mp (hd i j hij) ⟨y.val, y.property.1, huy⟩ ⟨z.val, z.property.1, hvz⟩
  let X (i : Fin N) := U.restrict (g i).image (fun x hx => (hcov x).mpr ⟨i, hx⟩)
  let M (i : Fin N) : Matrix (Fin ((P i).m + (P i).k)) (Fin (K i)) ℤ :=
    fun j => Fin.addCases (fun l => (Q i).basis (.inl l)) (fun l => (Q i).basis (.inr l)) j
  let q (i : Fin N) := gammaGroundRVUnitRectangularMonomialMap (Y i) (M i)
  have hq (i : Fin N) (y : Y i) :
      (q i y).val = Fin.append (fun l => monomial y.val ((Q i).basis (.inl l)))
        (fun l => monomial y.val ((Q i).basis (.inr l))) := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left]
      change monomial y.val (M i (Fin.castAdd (P i).k l)) = _
      rw [show M i (Fin.castAdd (P i).k l) = (Q i).basis (.inl l) from Fin.addCases_left l]
    · rw [Fin.append_right]
      change monomial y.val (M i (Fin.natAdd (P i).m l)) = _
      rw [show M i (Fin.natAdd (P i).m l) = (Q i).basis (.inr l) from Fin.addCases_right l]
  have hqi (i : Fin N) : Function.Injective (q i) := by
    intro y z he
    have hv := congrArg Subtype.val he
    rw [hq, hq] at hv
    apply Subtype.ext
    funext j
    obtain ⟨b, c, hbc⟩ := (Q i).coord j
    rw [hbc y.val y.property.1, hbc z.val z.property.1]
    congr 1
    · congr 1
      funext l
      exact (Fin.append_left _ _ l).symm.trans
        ((congrFun hv (Fin.castAdd (P i).k l)).trans (Fin.append_left _ _ l))
    · congr 1
      funext l
      exact (Fin.append_right _ _ l).symm.trans
        ((congrFun hv (Fin.natAdd (P i).m l)).trans (Fin.append_right _ _ l))
  refine ⟨fun i => (q i).image, X, fun i => ?_, fun i => ?_, ?_⟩
  · exact ⟨(show GammaGroundBijection (Y i) (q i).image from
      ⟨(q i).toImage, (q i).toImage_bijective (hqi i)⟩).comp
      (show GammaGroundBijection (Y i) (g i).image from
        ⟨(g i).toImage, (g i).toImage_bijective (hgi i)⟩).symm⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy := y.property
      have hm : ((fun l => monomial y.val ((Q i).basis (.inl l))),
          (fun l => monomial y.val ((Q i).basis (.inr l)))) ∈ (Q i).Z.carrier ×ˢ sharp (Q i).D := by
        rw [← (Q i).image]
        exact ⟨y.val, hy.1, rfl⟩
      change (P i).zPart (q i y).val ∈ (P i).Z.carrier ∧
        (fun j => vrv ((P i).uPart (q i y).val j)) ∈ (P i).D ∧
        (fun j => ((P i).coord j (q i y).val : RV0U)) ∈ T.carrier
      rw [hq]
      refine ⟨?_, ?_, ?_⟩
      · simpa [ConeChart.zPart, P, Function.comp_def] using hm.1
      · simpa [ConeChart.uPart, P, sharp, Function.comp_def] using hm.2
      · convert hy.2 using 1
        funext j
        change ((P i).coord j _ : RV0U) = zeroExtend (f i) y.val (Fin.natAdd U₀.arity j)
        rw [← hw' i j, zeroExtend_apply_emb, ha i j y.val hy.1]
        simp [ConeChart.coord, ConeChart.zPart, ConeChart.uPart, P, Function.comp_def]
    · intro hx
      obtain ⟨hz, hu, ht⟩ := hx
      have hm : ((P i).zPart x, (P i).uPart x) ∈ (Q i).Z.carrier ×ˢ sharp (Q i).D :=
        ⟨hz, hu⟩
      rw [← (Q i).image] at hm
      obtain ⟨y, hy, he⟩ := hm
      have hx' : Fin.append (fun l => monomial y ((Q i).basis (.inl l)))
          (fun l => monomial y ((Q i).basis (.inr l))) = x := by
        have h₁ : (fun l => monomial y ((Q i).basis (.inl l))) = (P i).zPart x :=
          congrArg Prod.fst he
        have h₂ : (fun l => monomial y ((Q i).basis (.inr l))) = (P i).uPart x :=
          congrArg Prod.snd he
        exact (congrArg₂ Fin.append h₁ h₂).trans Fin.append_castAdd_natAdd
      have hyT : zeroExtend (f i) y ∘ Fin.natAdd U₀.arity ∈ T.carrier := by
        convert ht using 1
        funext j
        change zeroExtend (f i) y (Fin.natAdd U₀.arity j) = ((P i).coord j x : RV0U)
        rw [← hw' i j, zeroExtend_apply_emb, ha i j y hy]
        exact (congrArg (fun t => ((P i).coord j t : RV0U)) hx') ▸
          (by simp [ConeChart.coord, ConeChart.zPart, ConeChart.uPart, P, Function.comp_def])
      exact ⟨⟨y, hy, hyT⟩, (hq i ⟨y, hy, hyT⟩).trans hx'⟩
  · simp only [eb_eq_native]
    rw [← map_sum]
    exact congrArg ThetaEquiv (nativeGroundRVEvaluation_finite_partition S_context.model00
      Section5.GammaQE.gamma_piecewise_rational_affine S_context.uncountable.le S_context.saturated
      ambient.hc S_base S_context.small_real S_context.small_gamma S_context.nontrivial_definable_gamma
      EulerKind.bounded U (fun i => (g i).image) hdis hcov)

private theorem coneCharts_volume_aux {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ConeChart e),
      (∀ i, (P i).Z.carrier.Nonempty) ∧
      (∀ i (x : Fin ((P i).m + (P i).k) → RVU), (P i).zPart x ∈ (P i).Z.carrier →
        (fun j => vrv ((P i).uPart x j)) ∈ (P i).D →
        ∃ a : A, (ρ a).val = fun j => ((P i).coord j x : RV0U)) ∧
      ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
        (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)),
        (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
        ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
          (d : Fin N → ℕ) (X : ∀ i, RVObjectOver S_base (d i)),
          (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
          (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
            (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
            (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
          VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, d, U, label, hreal, hvol⟩ := valueLiftsC_volume A ρ
  have hlabel (i : Fin N) (u : (U i).domain) (j : Fin e) : (label i u).val j ≠ 0 := by
    obtain ⟨a, ha⟩ := hreal i u
    rw [ha]
    exact hρ a j
  choose L P hZne hPreal hP using fun i => cone_chart_partition (U i) (label i) (hlabel i)
  let J := Σ i : Fin N, Fin (L i)
  let b : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => P (b j).1 (b j).2,
    fun j => hZne (b j).1 (b j).2, ?_, ?_⟩
  · intro j x hz hu
    obtain ⟨u, huEq⟩ := hPreal (b j).1 (b j).2 x hz hu
    obtain ⟨a, ha⟩ := hreal (b j).1 u
    exact ⟨a, ha.symm.trans huEq⟩
  · intro T D hD
    let cut (i : Fin N) := (rvLabelCToS (label i)).preimage T
    have hcut (i : Fin N) (x : Fin (U i).arity → RV0U) :
        x ∈ (cut i).carrier ↔ ∃ u : (U i).domain, u.val = x ∧ (label i u).val ∈ T.carrier := by
      constructor
      · rintro ⟨u, hu, ht⟩
        exact ⟨⟨u.val, u.property⟩, hu, (rvLabelCToS_val (label i) u) ▸ ht⟩
      · rintro ⟨u, hu, ht⟩
        exact ⟨⟨u.val, u.property⟩, hu, (rvLabelCToS_val (label i) ⟨u.val, u.property⟩).symm ▸ ht⟩
    choose V X hb hc hsum using fun i =>
      hP i T (cut i) ((rvLabelCToS (label i)).preimage_subset T) (hcut i)
    refine ⟨fun j => V (b j).1 (b j).2, fun j => d (b j).1, fun j => X (b j).1 (b j).2,
      fun j => hb (b j).1 (b j).2, fun j => hc (b j).1 (b j).2, ?_⟩
    calc
      VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (valueLiftCutC (U i) (label i) T))) :=
        hvol T D hD
      _ = ∑ i, ∑ j, ThetaEquiv (Eb S_context (rvModPClass (X i j))) :=
        Finset.sum_congr rfl (fun i _ => hsum i)
      _ = ∑ j : J, ThetaEquiv (Eb S_context (rvModPClass (X j.1 j.2))) := by
        rw [Fintype.sum_sigma]
      _ = _ := (b.sum_comp (fun j => ThetaEquiv (Eb S_context (rvModPClass (X j.1 j.2))))).symm

/-- Volumes of preimages of a leading-term map over `ℂ` are computed on cone charts. -/
theorem coneCharts_volume {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ConeChart e), ∀
      (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
      (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)),
      (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
      ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
        (d : Fin N → ℕ) (X : ∀ i, RVObjectOver S_base (d i)),
        (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
        (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
          (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
          (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
        VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, P, -, -, h⟩ := coneCharts_volume_aux A ρ hρ
  exact ⟨N, P, h⟩

/-- `coneCharts_volume`, with charts whose `Z_i` are nonempty and whose points all realize values of
`ρ`: for every `(z, u) ∈ Z_i × D_i^♯` there is `a ∈ A` with `ρ(a) = (z^{α_j} u^{a_j})_j`. -/
theorem coneCharts_volume_realized {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ConeChart e),
      (∀ i, (P i).Z.carrier.Nonempty) ∧
      (∀ i (x : Fin ((P i).m + (P i).k) → RVU), (P i).zPart x ∈ (P i).Z.carrier →
        (fun j => vrv ((P i).uPart x j)) ∈ (P i).D →
        ∃ a : A, (ρ a).val = fun j => ((P i).coord j x : RV0U)) ∧
      ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
        (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)),
        (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
        ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
          (d : Fin N → ℕ) (X : ∀ i, RVObjectOver S_base (d i)),
          (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
          (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
            (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
            (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
          VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  exact coneCharts_volume_aux A ρ hρ

end AllExponent.Section7
