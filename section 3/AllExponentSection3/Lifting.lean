import AllExponentSection3.Basic
import IntegrationSection5.GammaPartialContraction
import IntegrationSection6.PartialFamilyParameterPreservation
import IntegrationSection6.FiniteGammaLiftGluing
import Section5.GammaInvariantLogic
import Section7.GammaScissors
import Section4.MixedProducts
import FubiniTheorems.Fubini.Completed18VFObjects
import FubiniTheorems.Prerequisites.Grothendieck.RVZeroStrata
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMapPreimages

/-! # Section 3: Lemma 3.2 (lifts retaining the labels)

Families of definable sets and maps with `VF`-parameters `a ∈ VF^p` are represented by their
total spaces: the family `(A_a)_a` of subsets of `VF^n` (or of `VF^n × RV₀^r`) is the set
`A = {(a, x) : x ∈ A_a}`, and a family of maps `ρ_a : A_a → RV₀^e` is one map `ρ` on `A`. "Definable
over `𝕊₀` with the parameters `a`" means that the total space, or the graph, is definable over
`𝕊₀ = ℂ ∪ ℚ`.

* `RVFamily B p e`: a family `(U_a, p_a)_a` of objects of `RV[k]` (`U_a ⊆ RV₀^m`, `p_a : U_a → (RV^×)^k`
  finite-to-one), with a family of maps `ρ_a : U_a → RV₀^e`.
* `RVFamily.liftCarrier`: the family of lifts `𝕃 U_a = {(y, u) : u ∈ U_a, rv(y) = p_a(u)}`.
* `LabelledLiftPiece A ρ`: a part `A'` of `A` with a family of bijections `A'_a → 𝕃 U_a` that
  transforms `ρ_a` into `ρ_{U, a} ∘ pr_{U_a}`.
* `lemma_3_2`: `A` is a finite disjoint union of such parts (`lemma_3_2_finite_fibres`: also for
  subsets of `VF^n × RV₀^r` with finite fibers over `VF^n`, the paper's `VF^n × RV₀^{e′}`), over
  `𝕊₀`; `lemma_3_2_C`, `lemma_3_2_C_finite_fibres`: over `ℂ` (the last sentence of the lemma: data
  definable over `ℂ` give a presentation definable over `ℂ`); `lemma_3_2_finite_fibres_params`: over
  any base with real part `ℂ`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section3

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 (𝕌 VFU RV0U GammaU S0_base ratVal)

/-- The space `VF^p × RV₀^m` of pairs `(a, u)`. -/
abbrev paramRVSpace (p m : ℕ) : Space LRV 𝕌 := (rawVFSpace (M := 𝕌) p).prod (rawRVSpace (M := 𝕌) m)

/-- The space `VF^p × (VF^n × RV₀^r)` of pairs `(a, x)`. -/
abbrev paramMixedSpace (p n r : ℕ) : Space LRV 𝕌 := (rawVFSpace (M := 𝕌) p).prod (rawMixedSpace (M := 𝕌) n r)

/-- A family `(U_a, p_a)_{a ∈ VF^p}` of objects of `RV[k]`, together with a family of maps
`ρ_a : U_a → RV₀^e`, all definable over `B` with the `VF`-parameters `a`.

* `domain` is the total space `{(a, u) : u ∈ U_a} ⊆ VF^p × RV₀^m`;
* `volume (a, u) = p_a(u) ∈ (RV^×)^k`, finite-to-one on each `U_a`;
* `label (a, u) = ρ_a(u) ∈ RV₀^e`.

The values of `volume` and `label` outside `domain` play no role. -/
structure RVFamily (B : Base (M := 𝕌)) (p e : ℕ) where
  /-- The degree `k`: each `(U_a, p_a)` is an object of `RV[k]`. -/
  k : ℕ
  /-- `U_a ⊆ RV₀^arity`. -/
  arity : ℕ
  /-- The total space `{(a, u) : u ∈ U_a}`. -/
  domain : GammaGroundDefSet ambient.hc B (paramRVSpace p arity)
  /-- The designated maps `p_a`. -/
  volume : (Fin p → VFU) × (Fin arity → RV0U) → (Fin k → RV0U)
  volume_definable : GammaGroundDefinable ambient.hc B ((paramRVSpace p arity).prod (rawRVSpace k))
    {z | z.1 ∈ domain.carrier ∧ volume z.1 = z.2}
  volume_ne_zero : ∀ z ∈ domain.carrier, ∀ i, (volume z i).val ≠ iRVZero
  volume_finite : ∀ (a : Fin p → VFU) (c : Fin k → RV0U),
    {u : Fin arity → RV0U | (a, u) ∈ domain.carrier ∧ volume (a, u) = c}.Finite
  /-- The maps `ρ_a : U_a → RV₀^e`. -/
  label : (Fin p → VFU) × (Fin arity → RV0U) → (Fin e → RV0U)
  label_definable : GammaGroundDefinable ambient.hc B ((paramRVSpace p arity).prod (rawRVSpace e))
    {z | z.1 ∈ domain.carrier ∧ label z.1 = z.2}

/-- The family of lifts `𝕃 U_a = {(y, u) ∈ VF^k × RV₀^m : u ∈ U_a, rv(y) = p_a(u)}`, as the
total space `{(a, (y, u))}`. -/
def RVFamily.liftCarrier {B : Base (M := 𝕌)} {p e : ℕ} (U : RVFamily B p e) :
    Set ((Fin p → VFU) × ((Fin U.k → VFU) × (Fin U.arity → RV0U))) :=
  {q | (q.1, q.2.2) ∈ U.domain.carrier ∧
    U.volume (q.1, q.2.2) = DiamondIntegral.Section2.tupleRV 𝕌 q.2.1}

/-- One part of a presentation as in Lemma 3.2 of a family `A ⊆ VF^p × (VF^n × RV₀^r)` with
labels `ρ : A → RV₀^e`: a definable part `A' ⊆ A` (`piece`), a family `U` of objects of `RV[*]`
with labels, and a family of bijections `A'_a → 𝕃 U_a` (`map`, defined on the total space,
preserving `a`) that transforms `ρ_a` into `ρ_{U, a} ∘ pr_{U_a}`. -/
structure LabelledLiftPiece (B : Base (M := 𝕌)) {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) e))) where
  /-- The family of objects of `RV[*]` and their labels. -/
  family : RVFamily B p e
  /-- The part `A'` of `A`. -/
  piece : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r)
  piece_subset : piece.carrier ⊆ A.carrier
  /-- The family of bijections `A'_a → 𝕃 U_a`. -/
  map : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U)) →
    (Fin p → VFU) × ((Fin family.k → VFU) × (Fin family.arity → RV0U))
  map_definable : GammaGroundDefinable ambient.hc B
    ((paramMixedSpace p n r).prod (paramMixedSpace p family.k family.arity))
    {z | z.1 ∈ piece.carrier ∧ map z.1 = z.2}
  map_injOn : Set.InjOn map piece.carrier
  map_image : map '' piece.carrier = family.liftCarrier
  /-- The bijections are fiberwise: they preserve the parameters `a`. -/
  map_fst : ∀ x ∈ piece.carrier, (map x).1 = x.1
  /-- The bijections transform `ρ_a` into `ρ_{U, a} ∘ pr_{U_a}`. -/
  map_label : ∀ x (hx : x ∈ piece.carrier),
    (ρ ⟨x, piece_subset hx⟩).val = family.label ((map x).1, (map x).2.2)

/-! ### Private helpers for Lemma 3.2 -/

private def vfSelectCoordinates (S : Set 𝕌) {m k : ℕ} (e : Fin k → Fin m) :
    Map (DefSet.univ (rawVFSpace (M := 𝕌) m) S) (DefSet.univ (rawVFSpace (M := 𝕌) k) S) := by
  let F (z : Fin m → 𝕌) : Fin k → 𝕌 := z ∘ e
  have hd (c : (rawVFSpace (M := 𝕌) m).domain) :
      vfValues ((rawVFSpace m).decode c ∘ e) = F c.val := by
    funext i
    exact congrFun (vfValues_decode (M := 𝕌) c) (e i)
  refine Map.ofCodes (DefSet.univ (rawVFSpace m) S) (fun t => t ∘ e) F
    (fun _ => Set.DefinableFun.proj LRV)
    (fun c => ⟨(rawVFSpace m).decode c ∘ e, hd c⟩) ?_
  intro c
  apply vfValues_injective
  exact (vfValues_decode (M := 𝕌) _).trans (hd c).symm

private def rvProjFromMixed (S : Set 𝕌) {p l k : ℕ} (e : Fin k → Fin l) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) p l) S) (DefSet.univ (rawRVSpace (M := 𝕌) k) S) :=
  (rvSelectCoordinates e (DefSet.univ (rawRVSpace l) S)).comp
    (universalProductSnd (rawVFSpace p) (rawRVSpace l) S)

private def packParamMixedLabel (S : Set 𝕌) (p n r e : ℕ) :
    Map (DefSet.univ ((paramMixedSpace p n r).prod (rawRVSpace e)) S)
      (DefSet.univ (rawMixedSpace (M := 𝕌) (p + n) (r + e)) S) :=
  let fstP := universalProductFst (paramMixedSpace p n r) (rawRVSpace e) S
  let sndP := universalProductSnd (paramMixedSpace p n r) (rawRVSpace e) S
  let aMap := (universalProductFst (rawVFSpace p) (rawMixedSpace n r) S).comp fstP
  let xwMap := (universalProductSnd (rawVFSpace p) (rawMixedSpace n r) S).comp fstP
  let xMap := (universalProductFst (rawVFSpace n) (rawRVSpace r) S).comp xwMap
  let wMap := (universalProductSnd (rawVFSpace n) (rawRVSpace r) S).comp xwMap
  let axMap := (vfAppendMap S p n).comp ((aMap.pair xMap).corestrict (fun _ => Set.mem_univ _))
  let wvMap := (rvAppendMap S r e).comp ((wMap.pair sndP).corestrict (fun _ => Set.mem_univ _))
  (axMap.pair wvMap).corestrict (fun _ => Set.mem_univ _)

private def unpackParamMixedLabel (S : Set 𝕌) (p n r e : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) (p + n) (r + e)) S)
      (DefSet.univ ((paramMixedSpace p n r).prod (rawRVSpace e)) S) :=
  let vfMap := universalProductFst (rawVFSpace (p + n)) (rawRVSpace (r + e)) S
  let rvMap := universalProductSnd (rawVFSpace (p + n)) (rawRVSpace (r + e)) S
  let aMap := (vfSelectCoordinates S (Fin.castAdd n)).comp vfMap
  let xMap := (vfSelectCoordinates S (Fin.natAdd p)).comp vfMap
  let wMap := (rvSelectCoordinates (Fin.castAdd e) (DefSet.univ (rawRVSpace (r + e)) S)).comp rvMap
  let vMap := (rvSelectCoordinates (Fin.natAdd r) (DefSet.univ (rawRVSpace (r + e)) S)).comp rvMap
  let xwMap : Map _ (DefSet.univ (rawMixedSpace (M := 𝕌) n r) S) :=
    (xMap.pair wMap).corestrict (fun _ => Set.mem_univ _)
  let axwMap : Map _ (DefSet.univ (paramMixedSpace p n r) S) :=
    (aMap.pair xwMap).corestrict (fun _ => Set.mem_univ _)
  (axwMap.pair vMap).corestrict (fun _ => Set.mem_univ _)

private def dropZeroMapGlobal (S : Set 𝕌) {p n l k : ℕ} (idx : Fin k → Fin n) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) (p + n) l) S)
      (DefSet.univ (paramMixedSpace p k l) S) :=
  let vfMap := universalProductFst (rawVFSpace (p + n)) (rawRVSpace l) S
  let rvMap := universalProductSnd (rawVFSpace (p + n)) (rawRVSpace l) S
  let aMap := (vfSelectCoordinates S (Fin.castAdd n)).comp vfMap
  let yMap := (vfSelectCoordinates S (Fin.natAdd p ∘ idx)).comp vfMap
  let yuMap : Map _ (DefSet.univ (rawMixedSpace (M := 𝕌) k l) S) :=
    (yMap.pair rvMap).corestrict (fun _ => Set.mem_univ _)
  (aMap.pair yuMap).corestrict (fun _ => Set.mem_univ _)

private def vfFieldBase_of_CC (B : Base (M := 𝕌)) (hB : B.real = Remark815.CC ambient) :
    VFFieldBase B.real where
  field := Remark815.EE ambient
  mem_iff x := by
    rw [hB]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · intro hx
      exact Remark815.CC_mem ambient x.val hx x.property

private theorem gamma_mixed_set_real_specialize {B : Base (M := 𝕌)} {m a : ℕ}
    (D : Set (SpecialTransformations.Section5.Point (M := 𝕌) m a))
    (hD : SpecialTransformations.Section5.GammaSetDefinable B D) :
    ∃ d, ∃ t : Fin d → Code (M := 𝕌),
      SpecialTransformations.Section5.SetDefinable
        (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a)
        (B.real ∪ Set.range (rawTuple t)) D := by
  let e := IntegrationInACVF.Section6.gammaIso_reflexive D hD
  obtain ⟨d, t, hg⟩ := e.graph.real_specialize
  have h := @Space.RelationDefinable.exists_right LRV 𝕌
    (@CanonicalStructure.normalize 𝕌 _)
    (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a)
    (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a) _ _ hg
  refine ⟨d, t, ?_⟩
  convert h using 1
  ext p
  constructor
  · intro hp
    exact ⟨(e.equiv ⟨p, hp⟩).val, ⟨p, hp⟩, rfl, rfl⟩
  · rintro ⟨_, x, hx, _⟩
    exact hx ▸ x.property

private def gammaMixedUniversalDefSet {B : Base (M := 𝕌)} {m a : ℕ}
    (D : Set (SpecialTransformations.Section5.Point (M := 𝕌) m a))
    (hD : SpecialTransformations.Section5.GammaSetDefinable B D) :
    SpecialTransformations.Section5.DefSet (M := 𝕌) (Set.univ : Set 𝕌) m a := by
  let h := Classical.choose_spec (gamma_mixed_set_real_specialize D hD)
  let t := Classical.choose h
  let ht := Classical.choose_spec h
  exact SpecialTransformations.Section5.PresentedSet.mk D
    (SpecialTransformations.Section5.SetDefinable.mono
      (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a) ht (Set.subset_univ _))

private theorem gammaPartialFamilyLiftIso_rv {B : Base (M := 𝕌)} {S : Set 𝕌} {p n a l : ℕ}
    {U : SpecialTransformations.Section5.DefSet (M := 𝕌) S (p + n) a}
    {V : SpecialTransformations.Section5.DefSet (M := 𝕌) S p l}
    (hBS : B.real ⊆ S)
    (hU : SpecialTransformations.Section5.GammaSetDefinable B (SpecialTransformations.Section5.carrier U))
    (A : Set (SpecialTransformations.Section5.Point (M := 𝕌) p 0))
    (T : IntegrationInACVF.Section5.PartialContractionProgram S p (n := n) U V)
    (hT : IntegrationInACVF.Section5.GammaPartialProgramDefinable B T)
    (hUA : ∀ u : U, (fun j => SpecialTransformations.Section5.vfAt u.val
      (IntegrationInACVF.Section5.frozenIndex p n j), Fin.elim0) ∈ A)
    (u : U) :
    ((IntegrationInACVF.Section6.gammaPartialFamilyLiftIso hBS hU A T hT hUA).equiv u).val.2 =
      (T.toMap u).val.2 := by
  unfold IntegrationInACVF.Section6.gammaPartialFamilyLiftIso
  rw [IntegrationInACVF.Section6.gammaIsoCongrTarget_value]
  change ((IntegrationInACVF.Section6.gammaVFCoordinateIso
      (SpecialTransformations.Section5.carrier T.naturalImage)
      ((IntegrationInACVF.Section6.gammaPartialNaturalIso hBS T hT).target_definable
        (SpecialTransformations.Section5.gammaLogicInput B))
      (IntegrationInACVF.Section6.activeFrozenShuffle p n).symm).equiv
      ((IntegrationInACVF.Section6.gammaPartialNaturalIso hBS T hT).equiv u)).val.2 = _
  rw [IntegrationInACVF.Section6.gammaVFCoordinateIso_value]
  exact T.naturalMap_labels u

/-- **Lemma 3.2 (lifts retaining the labels), over a base with `VF`-part `ℂ`, for sets with finite
`RV`-fibers.** Let `B` be a base whose real part is `ℂ`, with any `Γ`-parameters (for instance
the rational values: `B = 𝕊₀`, or none: `B = ℂ`). Let
`(A_a)_a` be a family of definable subsets of `VF^n × RV₀^r` with finite fibers over `VF^n`, and
`ρ_a : A_a → RV₀^e` a family of maps, definable over `B` with the `VF`-parameters `a ∈ VF^p`. Then `A`
is the disjoint union of finitely many parts `A'_ν`, with families `U_ν` of objects of `RV[*]`, maps
`ρ_{ν, a} : U_{ν, a} → RV₀^e` and families of bijections `A'_{ν, a} → 𝕃 U_{ν, a}` that transform
`ρ_a` into `ρ_{ν, a} ∘ pr_{U_{ν, a}}`, all definable over `B` with the parameters `a`. -/
theorem lemma_3_2_finite_fibres_params (B : Base (M := 𝕌)) (hB : B.real = Remark815.CC ambient)
    {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r))
    (hA : ∀ (a : Fin p → VFU) (x : Fin n → VFU), {w : Fin r → RV0U | (a, (x, w)) ∈ A.carrier}.Finite)
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece B A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier := by
  -- Step 1: Adjoin the labels as RV coordinates in `rawMixedSpace (p + n) (r + e)`.
  let ρGraph : GammaGroundDefSet ambient.hc B ((paramMixedSpace p n r).prod (rawRVSpace e)) :=
    ⟨{z | ∃ a : A, a.val = z.1 ∧ (ρ a).val = z.2}, ρ.graph_definable⟩
  let W_ground : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) (r + e)) :=
    ⟨{q | (unpackParamMixedLabel B.real p n r e ⟨q, Set.mem_univ _⟩).val ∈ ρGraph.carrier},
      ρGraph.definable.preimage (unpackParamMixedLabel B.real p n r e)⟩
  have hW_mem (q : (Fin (p + n) → VFU) × (Fin (r + e) → RV0U)) :
      q ∈ W_ground.carrier ↔
        ∃ a : A, a.val = (q.1 ∘ Fin.castAdd n, (q.1 ∘ Fin.natAdd p, q.2 ∘ Fin.castAdd e)) ∧
          (ρ a).val = q.2 ∘ Fin.natAdd r := Iff.rfl
  let pairρ : GammaGroundMap A
      (GammaGroundDefSet.univ ambient.hc B ((paramMixedSpace p n r).prod (rawRVSpace e))) :=
    ((GammaGroundMap.id A).pair ρ).toUniv
  let adjoinLabel : GammaGroundMap A W_ground :=
    ((GammaGroundMap.ofGlobal
        (GammaGroundDefSet.univ ambient.hc B ((paramMixedSpace p n r).prod (rawRVSpace e)))
        (GammaGroundDefSet.univ ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) (r + e)))
        (packParamMixedLabel B.real p n r e) (fun _ => Set.mem_univ _)).comp pairρ).corestrict (by
      intro a
      refine ⟨a, ?_, ?_⟩
      · apply Prod.ext
        · funext j; exact (Fin.append_left a.val.1 a.val.2.1 j).symm
        · apply Prod.ext
          · funext j; exact (Fin.append_right a.val.1 a.val.2.1 j).symm
          · funext j; exact (Fin.append_left a.val.2.2 (ρ a).val j).symm
      · funext j; exact (Fin.append_right a.val.2.2 (ρ a).val j).symm)
  have hadjoin_val (a : A) :
      (adjoinLabel a).val = (vfAppend a.val.1 a.val.2.1, rvAppend a.val.2.2 (ρ a).val) := rfl
  have hadjoin_bij : Function.Bijective adjoinLabel := by
    constructor
    · intro a b hab
      have hval : (vfAppend a.val.1 a.val.2.1, rvAppend a.val.2.2 (ρ a).val) =
          (vfAppend b.val.1 b.val.2.1, rvAppend b.val.2.2 (ρ b).val) :=
        congrArg Subtype.val hab
      have hvf : (a.val.1, a.val.2.1) = (b.val.1, b.val.2.1) :=
        vfAppend_injective (congrArg Prod.fst hval)
      have hrv : (a.val.2.2, (ρ a).val) = (b.val.2.2, (ρ b).val) :=
        rvAppend_injective (congrArg Prod.snd hval)
      exact Subtype.ext (Prod.ext (Prod.mk.inj hvf).1
        (Prod.ext (Prod.mk.inj hvf).2 (Prod.mk.inj hrv).1))
    · intro q
      obtain ⟨a, ha, hρa⟩ := (hW_mem q.val).mp q.property
      refine ⟨a, Subtype.ext ?_⟩
      rw [hadjoin_val, ha, hρa]
      exact Prod.ext Fin.append_castAdd_natAdd Fin.append_castAdd_natAdd
  have hWfin : ∀ y : Fin (p + n) → VFU,
      {t : Fin (r + e) → RV0U | (y, t) ∈ W_ground.carrier}.Finite := by
    intro y
    let a := y ∘ Fin.castAdd n
    let x := y ∘ Fin.natAdd p
    let extW (w : Fin r → RV0U) : Fin (r + e) → RV0U :=
      if hw : (a, (x, w)) ∈ A.carrier then rvAppend w (ρ ⟨(a, (x, w)), hw⟩).val
      else fun _ => DiamondIntegral.Section2.rvZero 𝕌
    apply ((hA a x).image extW).subset
    intro t ht
    obtain ⟨u, hu, hρu⟩ := (hW_mem (y, t)).mp ht
    let w := t ∘ Fin.castAdd e
    have hw : (a, (x, w)) ∈ A.carrier := hu ▸ u.property
    refine ⟨w, hw, ?_⟩
    simp only [extW, hw, ↓reduceDIte]
    have hueq : (⟨(a, (x, w)), hw⟩ : A) = u := Subtype.ext hu.symm
    rw [hueq, hρu]
    exact Fin.append_castAdd_natAdd
  -- Step 2: Partial contraction program on `W` with the first `p` VF coordinates frozen.
  have hW : SpecialTransformations.Section5.GammaSetDefinable B W_ground.carrier :=
    DiamondIntegral.Section5.groundMixed_gamma_set W_ground
  let eShuffle := IntegrationInACVF.Section6.gammaVFCoordinateIso W_ground.carrier hW
    (IntegrationInACVF.Section6.activeFrozenShuffle p n)
  let D : Set (SpecialTransformations.Section5.Point (M := 𝕌) (p + n) (r + e)) :=
    {q | (q.1 ∘ (IntegrationInACVF.Section6.activeFrozenShuffle p n).symm, q.2) ∈ W_ground.carrier}
  have hD : SpecialTransformations.Section5.GammaSetDefinable B D :=
    eShuffle.target_definable (SpecialTransformations.Section5.gammaLogicInput B)
  have hDfin : ∀ y : Fin (p + n) → SpecialTransformations.Section5.VF (M := 𝕌),
      {t : Fin (r + e) → SpecialTransformations.Section5.RV (M := 𝕌) | (y, t) ∈ D}.Finite :=
    fun y => hWfin (y ∘ (IntegrationInACVF.Section6.activeFrozenShuffle p n).symm)
  let X := gammaMixedUniversalDefSet D hD
  have hr : Cardinal.mk B.real < ambient.G.κ := by
    rw [hB]
    exact (Cardinal.mk_le_mk_of_subset (Remark815.CC_sub_real ambient)).trans_lt ambient.G.small_real
  let FBase : VFFieldBase B.real := vfFieldBase_of_CC B hB
  obtain ⟨l, V, T, hT⟩ :=
    IntegrationInACVF.Section5.gamma_partial_contraction_program
      ambient.G.saturated ambient.G.model00 B hr FBase (Set.subset_univ _) p n X hD
  have hV : SpecialTransformations.Section5.GammaSetDefinable B
      (SpecialTransformations.Section5.carrier V) :=
    IntegrationInACVF.Section5.gamma_partial_program_final_set T hT
  have hVolFin : ∀ (a : Fin p → VFU) (t : Fin n → RV0U),
      {u : Fin l → RV0U | (a, u) ∈ SpecialTransformations.Section5.carrier V ∧
        u ∘ T.volumeIndex = t}.Finite :=
    IntegrationInACVF.Section6.partial_volume_fibres_finite
      ambient.G.uncountable.le ambient.G.saturated hr T hT hDfin
  -- Step 3: Fiberwise bijection with the family lift, preserving parameters and old labels.
  let A_univ : Set (SpecialTransformations.Section5.Point (M := 𝕌) p 0) := Set.univ
  let gLift := IntegrationInACVF.Section6.gammaPartialFamilyLiftIso
    (Set.subset_univ _) hD A_univ T hT (fun _ => Set.mem_univ _)
  let φ := eShuffle.trans (SpecialTransformations.Section5.gammaLogicInput B) gLift
  let L := IntegrationInACVF.Section6.familyLiftDomain A_univ
    (IntegrationInACVF.Section6.partialContractionSchema T hT)
  have hL : SpecialTransformations.Section5.GammaSetDefinable B L :=
    φ.target_definable (SpecialTransformations.Section5.gammaLogicInput B)
  have hL_iff (q : SpecialTransformations.Section5.Point (M := 𝕌) (p + n) l) :
      q ∈ L ↔ (q.1 ∘ Fin.castAdd n, q.2) ∈ SpecialTransformations.Section5.carrier V ∧
        q.2 ∘ T.volumeIndex = DiamondIntegral.Section2.tupleRV 𝕌 (q.1 ∘ Fin.natAdd p) := by
    change ((q.1 ∘ Fin.castAdd n, Fin.elim0) ∈ Set.univ ∧
      (IntegrationInACVF.Section6.partialContractionSchema T hT).rowVolume
        (fun j => (q.1 (Fin.castAdd n j)).val) q.2
        (SpecialTransformations.Section4.tupleRV (q.1 ∘ Fin.natAdd p))) ↔ _
    rw [IntegrationInACVF.Section6.partialContractionSchema,
        IntegrationInACVF.Section6.coordinateRVFamilySchema_volume]
    simp only [Set.mem_univ, true_and]
    rfl
  have hφ_fst (w : W_ground.carrier) (j : Fin p) :
      (φ.equiv w).val.1 (Fin.castAdd n j) = w.val.1 (Fin.castAdd n j) := by
    change SpecialTransformations.Section5.vfAt (gLift.equiv (eShuffle.equiv w)).val
      (Fin.castAdd n j) = _
    rw [IntegrationInACVF.Section6.gammaPartialFamilyLiftIso_frozen]
    change SpecialTransformations.Section5.vfAt (eShuffle.equiv w).val
      (IntegrationInACVF.Section5.frozenIndex p n j) = _
    rw [IntegrationInACVF.Section6.gammaVFCoordinateIso_value]
    change w.val.1 (IntegrationInACVF.Section6.activeFrozenShuffle p n
      (IntegrationInACVF.Section5.frozenIndex p n j)) = _
    rw [IntegrationInACVF.Section6.activeFrozenShuffle_frozen]
  let labelIdx (i : Fin e) : Fin l :=
    IntegrationInACVF.Section5.suffixIndex T.rvArity_le (Fin.natAdd r i)
  have hφ_label (w : W_ground.carrier) (i : Fin e) :
      (φ.equiv w).val.2 (labelIdx i) = w.val.2 (Fin.natAdd r i) := by
    change (gLift.equiv (eShuffle.equiv w)).val.2
      (IntegrationInACVF.Section5.suffixIndex T.rvArity_le (Fin.natAdd r i)) = _
    rw [gammaPartialFamilyLiftIso_rv]
    refine (T.oldLabels (eShuffle.equiv w) (Fin.natAdd r i)).trans ?_
    rw [IntegrationInACVF.Section6.gammaVFCoordinateIso_value]
  -- Move `φ` and `V` to the `GammaGround` interface.
  let φ_ground := DiamondIntegral.Section5.nativeGammaPointBijection (hc := ambient.hc) hW hL φ
  let W_native := DiamondIntegral.Section5.nativeGammaPointDomain (hc := ambient.hc) W_ground.carrier hW
  let L_ground := DiamondIntegral.Section5.nativeGammaPointDomain (hc := ambient.hc) L hL
  let adjoinNative : GammaGroundMap A W_native :=
    adjoinLabel.corestrict (fun a => (adjoinLabel a).property)
  have hadjoinNative_bij : Function.Bijective adjoinNative := by
    constructor
    · intro a b hab
      exact hadjoin_bij.1 (Subtype.ext (congrArg Subtype.val hab))
    · intro w
      obtain ⟨a, ha⟩ := hadjoin_bij.2 ⟨w.val, w.property⟩
      exact ⟨a, Subtype.ext (congrArg Subtype.val ha)⟩
  let Ψ : GammaGroundMap A L_ground := φ_ground.map.comp adjoinNative
  have hΨ_val (a : A) : (Ψ a).val = (φ.equiv ⟨(adjoinLabel a).val, (adjoinLabel a).property⟩).val :=
    DiamondIntegral.Section5.nativeGammaPointBijection_apply (hc := ambient.hc) hW hL φ (adjoinNative a)
  have hΨ_bij : Function.Bijective Ψ := φ_ground.bijective.comp hadjoinNative_bij
  have hΨ_fst (a : A) : (Ψ a).val.1 ∘ Fin.castAdd n = a.val.1 := by
    funext j
    change (Ψ a).val.1 (Fin.castAdd n j) = a.val.1 j
    rw [hΨ_val, hφ_fst, hadjoin_val]
    exact Fin.append_left a.val.1 a.val.2.1 j
  have hΨ_label (a : A) : (Ψ a).val.2 ∘ labelIdx = (ρ a).val := by
    funext i
    change (Ψ a).val.2 (labelIdx i) = (ρ a).val i
    rw [hΨ_val, hφ_label, hadjoin_val]
    exact Fin.append_right a.val.2.2 (ρ a).val i
  -- Step 4: Partition by the set `Z : Set (Fin n)` of vanishing volume coordinates.
  let V_ground : GammaGroundDefSet ambient.hc B (paramRVSpace p l) :=
    DiamondIntegral.Section5.nativeGammaPointDomain (hc := ambient.hc)
      (SpecialTransformations.Section5.carrier V) hV
  let pieceOf (Z : Set (Fin n)) : LabelledLiftPiece B A ρ := by
    let C := DiamondIntegral.Section2.zeroFaceChart Z
    let patV : GammaGroundDefSet ambient.hc B (paramRVSpace p l) :=
      ⟨{z | (rvProjFromMixed B.real T.volumeIndex ⟨z, Set.mem_univ _⟩).val ∈
          (rvZeroPattern (M := 𝕌) B.real Z).carrier},
        (GammaGroundDefinable.of_real (rvZeroPattern (M := 𝕌) B.real Z).definable).preimage
          (rvProjFromMixed B.real T.volumeIndex)⟩
    let domZ : GammaGroundDefSet ambient.hc B (paramRVSpace p l) := V_ground.inter patV
    have hdomZ_mem (z : (Fin p → VFU) × (Fin l → RV0U)) :
        z ∈ domZ.carrier ↔ z ∈ SpecialTransformations.Section5.carrier V ∧
          ∀ i : Fin n, (z.2 (T.volumeIndex i)).val = iRVZero ↔ i ∈ Z := Iff.rfl
    let volZ (z : (Fin p → VFU) × (Fin l → RV0U)) : Fin C.freeArity → RV0U :=
      z.2 ∘ (T.volumeIndex ∘ C.freeIndex)
    let labZ (z : (Fin p → VFU) × (Fin l → RV0U)) : Fin e → RV0U :=
      z.2 ∘ labelIdx
    let volMapZ : GammaGroundMap domZ (GammaGroundDefSet.univ ambient.hc B (rawRVSpace C.freeArity)) :=
      GammaGroundMap.ofGlobal domZ _ (rvProjFromMixed B.real (T.volumeIndex ∘ C.freeIndex))
        (fun _ => Set.mem_univ _)
    let labMapZ : GammaGroundMap domZ (GammaGroundDefSet.univ ambient.hc B (rawRVSpace e)) :=
      GammaGroundMap.ofGlobal domZ _ (rvProjFromMixed B.real labelIdx) (fun _ => Set.mem_univ _)
    let famZ : RVFamily B p e := {
      k := C.freeArity
      arity := l
      domain := domZ
      volume := volZ
      volume_definable := by
        apply volMapZ.graph_definable.congr
        intro z
        constructor
        · rintro ⟨u, hu, hv⟩
          exact ⟨hu ▸ u.property, hu ▸ hv⟩
        · rintro ⟨hz, hv⟩
          exact ⟨⟨z.1, hz⟩, rfl, hv⟩
      volume_ne_zero := by
        intro z hz i h0
        exact C.free_not_mem i (((hdomZ_mem z).mp hz).2 (C.freeIndex i) |>.mp h0)
      volume_finite := by
        intro a c
        let t : Fin n → RV0U := C.insert (DiamondIntegral.Section2.rvZero 𝕌) c
        apply (hVolFin a t).subset
        rintro u ⟨hu, huc⟩
        obtain ⟨huV, huZ⟩ := (hdomZ_mem (a, u)).mp hu
        refine ⟨huV, ?_⟩
        funext j
        rcases C.coordinate_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · dsimp only [t]
          rw [C.insert_zero]
          exact Subtype.ext ((huZ (C.zeroIndex i)).mpr (C.zero_mem i))
        · dsimp only [t]
          rw [C.insert_free]
          exact congrFun huc i
      label := labZ
      label_definable := by
        apply labMapZ.graph_definable.congr
        intro z
        constructor
        · rintro ⟨u, hu, hv⟩
          exact ⟨hu ▸ u.property, hu ▸ hv⟩
        · rintro ⟨hz, hv⟩
          exact ⟨⟨z.1, hz⟩, rfl, hv⟩
    }
    let patL : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) l) :=
      ⟨{q | (rvProjFromMixed B.real T.volumeIndex ⟨q, Set.mem_univ _⟩).val ∈
          (rvZeroPattern (M := 𝕌) B.real Z).carrier},
        (GammaGroundDefinable.of_real (rvZeroPattern (M := 𝕌) B.real Z).definable).preimage
          (rvProjFromMixed B.real T.volumeIndex)⟩
    let LZ : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) l) :=
      L_ground.inter patL
    let pieceZ : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r) := Ψ.preimage LZ
    have hpieceZ_sub : pieceZ.carrier ⊆ A.carrier := Ψ.preimage_subset LZ
    let dropMapZ : GammaGroundMap L_ground
        (GammaGroundDefSet.univ ambient.hc B (paramMixedSpace p C.freeArity l)) :=
      GammaGroundMap.ofGlobal L_ground _ (dropZeroMapGlobal B.real C.freeIndex)
        (fun _ => Set.mem_univ _)
    let fullMapZ : GammaGroundMap pieceZ
        (GammaGroundDefSet.univ ambient.hc B (paramMixedSpace p C.freeArity l)) :=
      dropMapZ.comp (Ψ.restrict hpieceZ_sub)
    let mapZ (x : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U))) :
        (Fin p → VFU) × ((Fin C.freeArity → VFU) × (Fin l → RV0U)) :=
      if hx : x ∈ pieceZ.carrier then (fullMapZ ⟨x, hx⟩).val
      else (x.1, (fun _ => 0, fun _ => DiamondIntegral.Section2.rvZero 𝕌))
    have hmapZ_eq (x : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U))) (hx : x ∈ pieceZ.carrier) :
        mapZ x =
          ((Ψ ⟨x, hpieceZ_sub hx⟩).val.1 ∘ Fin.castAdd n,
            ((Ψ ⟨x, hpieceZ_sub hx⟩).val.1 ∘ (Fin.natAdd p ∘ C.freeIndex),
              (Ψ ⟨x, hpieceZ_sub hx⟩).val.2)) := by
      simp only [mapZ, hx, ↓reduceDIte]
      rfl
    have hLZ_of_piece (x : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U)))
        (hx : x ∈ pieceZ.carrier) :
        (Ψ ⟨x, hpieceZ_sub hx⟩).val ∈ LZ.carrier := by
      have hAx := hpieceZ_sub hx
      obtain ⟨a, ha, hmem⟩ := hx
      have he : (⟨x, hAx⟩ : A) = a := Subtype.ext ha.symm
      rw [he]
      exact hmem
    refine {
      family := famZ
      piece := pieceZ
      piece_subset := hpieceZ_sub
      map := mapZ
      map_definable := by
        apply fullMapZ.graph_definable.congr
        intro z
        constructor
        · rintro ⟨a, ha, hfa⟩
          have hz : z.1 ∈ pieceZ.carrier := ha ▸ a.property
          refine ⟨hz, ?_⟩
          simp only [mapZ, hz, ↓reduceDIte]
          have he : (⟨z.1, hz⟩ : pieceZ) = a := Subtype.ext ha.symm
          exact he ▸ hfa
        · rintro ⟨hz, hfz⟩
          refine ⟨⟨z.1, hz⟩, rfl, ?_⟩
          simpa only [mapZ, hz, ↓reduceDIte] using hfz
      map_injOn := by
        intro x₁ hx₁ x₂ hx₂ hEq
        rw [hmapZ_eq x₁ hx₁, hmapZ_eq x₂ hx₂] at hEq
        set a₁ : A := ⟨x₁, hpieceZ_sub hx₁⟩
        set a₂ : A := ⟨x₂, hpieceZ_sub hx₂⟩
        have h1L := hLZ_of_piece x₁ hx₁
        have h2L := hLZ_of_piece x₂ hx₂
        have hfst : (Ψ a₁).val.1 ∘ Fin.castAdd n = (Ψ a₂).val.1 ∘ Fin.castAdd n :=
          congrArg Prod.fst hEq
        have hproj : C.project ((Ψ a₁).val.1 ∘ Fin.natAdd p) =
            C.project ((Ψ a₂).val.1 ∘ Fin.natAdd p) :=
          congrArg (fun q => q.2.1) hEq
        have hrv : (Ψ a₁).val.2 = (Ψ a₂).val.2 := congrArg (fun q => q.2.2) hEq
        have hzero₁ (i : Fin C.zeroArity) :
            ((Ψ a₁).val.1 ∘ Fin.natAdd p) (C.zeroIndex i) = 0 := by
          have hrv_eq := congrFun ((hL_iff (Ψ a₁).val).mp h1L.1).2 (C.zeroIndex i)
          have hrv_zero : ((Ψ a₁).val.2 (T.volumeIndex (C.zeroIndex i))).val = iRVZero :=
            (h1L.2 (C.zeroIndex i)).mpr (C.zero_mem i)
          have hr0 : DiamondIntegral.Section2.rv 𝕌 (((Ψ a₁).val.1 ∘ Fin.natAdd p) (C.zeroIndex i)) =
              DiamondIntegral.Section2.rvZero 𝕌 :=
            hrv_eq.symm.trans (Subtype.ext hrv_zero)
          exact (DiamondIntegral.Section2.rv_eq_zero_iff _).mp hr0
        have hzero₂ (i : Fin C.zeroArity) :
            ((Ψ a₂).val.1 ∘ Fin.natAdd p) (C.zeroIndex i) = 0 := by
          have hrv_eq := congrFun ((hL_iff (Ψ a₂).val).mp h2L.1).2 (C.zeroIndex i)
          have hrv_zero : ((Ψ a₂).val.2 (T.volumeIndex (C.zeroIndex i))).val = iRVZero :=
            (h2L.2 (C.zeroIndex i)).mpr (C.zero_mem i)
          have hr0 : DiamondIntegral.Section2.rv 𝕌 (((Ψ a₂).val.1 ∘ Fin.natAdd p) (C.zeroIndex i)) =
              DiamondIntegral.Section2.rvZero 𝕌 :=
            hrv_eq.symm.trans (Subtype.ext hrv_zero)
          exact (DiamondIntegral.Section2.rv_eq_zero_iff _).mp hr0
        have hsnd : (Ψ a₁).val.1 ∘ Fin.natAdd p = (Ψ a₂).val.1 ∘ Fin.natAdd p := by
          rw [← C.insert_project 0 ((Ψ a₁).val.1 ∘ Fin.natAdd p) hzero₁,
              ← C.insert_project 0 ((Ψ a₂).val.1 ∘ Fin.natAdd p) hzero₂, hproj]
        have hvf : (Ψ a₁).val.1 = (Ψ a₂).val.1 := by
          funext j
          exact Fin.addCases (fun i => congrFun hfst i) (fun i => congrFun hsnd i) j
        have hΨeq : Ψ a₁ = Ψ a₂ := Subtype.ext (Prod.ext hvf hrv)
        exact congrArg Subtype.val (hΨ_bij.1 hΨeq)
      map_image := by
        ext q
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hmapZ_eq x hx]
          set a : A := ⟨x, hpieceZ_sub hx⟩
          have hLZa := hLZ_of_piece x hx
          obtain ⟨hVa, hvol⟩ := (hL_iff (Ψ a).val).mp hLZa.1
          refine ⟨⟨hVa, hLZa.2⟩, ?_⟩
          funext i
          exact congrFun hvol (C.freeIndex i)
        · rintro ⟨hqdom, hqvol⟩
          obtain ⟨hqV, hqZ⟩ := (hdomZ_mem (q.1, q.2.2)).mp hqdom
          let v : Fin (p + n) → VFU := vfAppend q.1 (C.insert (0 : VFU) q.2.1)
          let z : (Fin (p + n) → VFU) × (Fin l → RV0U) := (v, q.2.2)
          have hv_left : v ∘ Fin.castAdd n = q.1 := by
            funext j; exact Fin.append_left q.1 (C.insert 0 q.2.1) j
          have hv_right : v ∘ Fin.natAdd p = C.insert (0 : VFU) q.2.1 := by
            funext j; exact Fin.append_right q.1 (C.insert 0 q.2.1) j
          have hzL : z ∈ L := by
            apply (hL_iff z).mpr
            refine ⟨?_, ?_⟩
            · simpa only [z, hv_left] using hqV
            · funext j
              change q.2.2 (T.volumeIndex j) =
                DiamondIntegral.Section2.rv 𝕌 ((v ∘ Fin.natAdd p) j)
              rw [hv_right]
              rcases C.coordinate_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
              · rw [C.insert_zero, DiamondIntegral.Section2.rv_zero]
                exact Subtype.ext ((hqZ (C.zeroIndex i)).mpr (C.zero_mem i))
              · rw [C.insert_free]
                exact congrFun hqvol i
          obtain ⟨a, ha⟩ := hΨ_bij.2 ⟨z, hzL⟩
          have ha_piece : a.val ∈ pieceZ.carrier := by
            refine ⟨a, rfl, ?_⟩
            have hval : (Ψ a).val = z := congrArg Subtype.val ha
            rw [hval]
            exact ⟨hzL, hqZ⟩
          refine ⟨a.val, ha_piece, ?_⟩
          rw [hmapZ_eq a.val ha_piece]
          have ha_eq : (⟨a.val, hpieceZ_sub ha_piece⟩ : A) = a := Subtype.ext rfl
          have hval : (Ψ ⟨a.val, hpieceZ_sub ha_piece⟩).val = z := by
            rw [ha_eq]
            exact congrArg Subtype.val ha
          rw [hval]
          refine Prod.ext hv_left (Prod.ext ?_ rfl)
          funext i
          change (v ∘ Fin.natAdd p) (C.freeIndex i) = q.2.1 i
          rw [hv_right, C.insert_free]
      map_fst := by
        intro x hx
        rw [hmapZ_eq x hx]
        exact hΨ_fst ⟨x, hpieceZ_sub hx⟩
      map_label := by
        intro x hx
        rw [hmapZ_eq x hx]
        exact (hΨ_label ⟨x, hpieceZ_sub hx⟩).symm
    }
  -- Step 5: Assemble the finite disjoint union over all zero patterns `Z : Set (Fin n)`.
  let N := Fintype.card (Set (Fin n))
  let eZ : Fin N ≃ Set (Fin n) := (Fintype.equivFin (Set (Fin n))).symm
  refine ⟨N, fun ν => pieceOf (eZ ν), ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨a₁, ha₁, hmem₁⟩ := hxi
    obtain ⟨a₂, ha₂, hmem₂⟩ := hxj
    have ha : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
    subst ha
    have heqZ : eZ i = eZ j := by
      ext k
      exact (hmem₁.2 k).symm.trans (hmem₂.2 k)
    exact hij (eZ.injective heqZ)
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν⟩
      exact (pieceOf (eZ ν)).piece_subset hν
    · intro hx
      let a : A := ⟨x, hx⟩
      let Z : Set (Fin n) := {k : Fin n | ((Ψ a).val.2 (T.volumeIndex k)).val = iRVZero}
      refine ⟨eZ.symm Z, a, rfl, ?_⟩
      change (Ψ a).val ∈ L ∧ ∀ k : Fin n, ((Ψ a).val.2 (T.volumeIndex k)).val = iRVZero ↔ k ∈ eZ (eZ.symm Z)
      rw [eZ.apply_symm_apply]
      exact ⟨(Ψ a).property, fun _ => Iff.rfl⟩

/-- **Lemma 3.2 (lifts retaining the labels), for sets with finite `RV`-fibers**: the statement of
the paper for definable subsets of `VF^n × RV₀^{e′}` with finite fibers over `VF^n` (here
`RV₀^r`, so `r = e′`), over `𝕊₀ = ℂ ∪ ℚ`. -/
theorem lemma_3_2_finite_fibres {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (paramMixedSpace p n r))
    (hA : ∀ (a : Fin p → VFU) (x : Fin n → VFU), {w : Fin r → RV0U | (a, (x, w)) ∈ A.carrier}.Finite)
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece S0_base A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier :=
  lemma_3_2_finite_fibres_params S0_base rfl A hA ρ

/-- **Lemma 3.2 (lifts retaining the labels).** Let `(A_a)_a` be a family of subsets of `VF^n` and
`ρ_a : A_a → RV₀^e` a family of maps, definable over `𝕊₀` with the `VF`-parameters `a ∈ VF^p`.
Then there are finitely many families `U_{ν, a} = (U_{ν, a}, p_{ν, a})` of objects of `RV[*]`, maps
`ρ_{ν, a} : U_{ν, a} → RV₀^e` and families of bijections `A_a → ⨆_ν 𝕃 U_{ν, a}` that transform
`ρ_a` into `ρ_{ν, a} ∘ pr_{U_{ν, a}}`, all definable over `𝕊₀` with the parameters `a`. The
bijection onto the disjoint union is given by the parts `A'_ν` of `A` and the bijections
`A'_{ν, a} → 𝕃 U_{ν, a}`. -/
theorem lemma_3_2 {p n e : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (paramMixedSpace p n 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece S0_base A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier :=
  lemma_3_2_finite_fibres A (fun _ _ => Set.toFinite _) ρ

/-- **Lemma 3.2 over `ℂ`, for sets with finite `RV`-fibers**: the last sentence of the lemma, for
definable subsets of `VF^n × RV₀^{e′}` with finite fibers over `VF^n`: if `(A_a)_a` and `(ρ_a)_a`
are definable over `ℂ` with the parameters `a` (no rational values), then so are the objects, maps
and bijections. Used with Lemma 3.3 over `ℂ` in Sections 5–7 and 11. -/
theorem lemma_3_2_C_finite_fibres {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (paramMixedSpace p n r))
    (hA : ∀ (a : Fin p → VFU) (x : Fin n → VFU), {w : Fin r → RV0U | (a, (x, w)) ∈ A.carrier}.Finite)
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece C_base A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier :=
  lemma_3_2_finite_fibres_params C_base rfl A hA ρ

/-- **Lemma 3.2 over `ℂ`** (the last sentence of the lemma): if the family `(A_a)_a` of subsets of
`VF^n` and the labels `(ρ_a)_a` are definable over `ℂ` with the `VF`-parameters `a`, then so are the
objects, maps and bijections of the presentation. -/
theorem lemma_3_2_C {p n e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (paramMixedSpace p n 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece C_base A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier :=
  lemma_3_2_C_finite_fibres A (fun _ _ => Set.toFinite _) ρ

end AllExponent.Section3
