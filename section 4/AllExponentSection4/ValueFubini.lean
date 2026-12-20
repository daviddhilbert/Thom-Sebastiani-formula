import AllExponentSection4.Polyhedral
import AllExponentSection4.Prepared

/-! # Section 4.3: integration over a value coordinate (Lemma 4.5)

For `A ⊆ VF^n`, `H : A → VF` and `φ : A → VF^×` definable over `𝕊₀`, there are finitely many classes
`E_ν ∈ K^μ̂ Var_ℂ` and definable families `(D_{ν,s})_{s ∈ Γ}` of rational polyhedra such that

* (a) for every rational polyhedral set `I ⊆ Γ`,
  `𝒮_H([A ∩ {v(φ) ∈ I}]) = ∑_ν χ_b{(s', s) : s ∈ I, s' ∈ D_{ν,s}} E_ν
     = ∫_I ∑_ν χ_b(D_{ν,s}) E_ν dχ_b(s)`;
* (b) there is a finite set `W ⊆ ℚ` such that all the numbers `χ_b(D_{ν,s})` are constant on each
  open interval of `Γ` between consecutive points of `{−∞} ∪ W ∪ {∞}`;
* (c) with other classes and families, the same holds for `Vol(A ∩ {v(φ) ∈ I})`.

A family `(D_{ν,s})_s` is given by its total space `𝒟_ν ⊆ Γ^{k_ν} × Γ` (the last coordinate is `s`),
a rational polyhedral set; `D_{ν,s}` is its fiber (`polyFibre`), and `χ_b(D_{ν,s})` is computed over
`𝕊` with `s` adjoined. The `K^μ̂ Var_ℂ`-valued integral `∫_I ∑_ν χ_b(D_{ν,s}) E_ν dχ_b(s)` is
`∑_ν (∫_I χ_b(D_{ν,s}) dχ_b(s)) E_ν`. In (b) the set `W` is `pts` in `PiecewiseConstantChi`.
Since (a) and (b) refer to the same classes and families, they are one statement,
`lemma_4_5_ab`; (c) is `lemma_4_5_c`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section4

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2
open AllExponent.Section3
open DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Milnor DiamondIntegral.Section8.Truncation

private theorem gammaProd_map_definable (B : Base (M := 𝕌)) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin n → GammaU) → GammaU)
    (hf : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (f a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := n) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem monomial_map_definable (B : Base (M := 𝕌)) {n : ℕ} (a : Fin n → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin n → GammaU => monomial s a) :=
  gammaProd_map_definable B Finset.univ (fun i s => s i ^ a i) fun i _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B i) (a i)

private theorem ratHalfspace_definable_of (B : Base (M := 𝕌))
    (hrat : ∀ q : ℚ, GammaDefinableClosureAtBase B (ratVal q))
    {n : ℕ} (a : Fin n → ℤ) (q : ℚ) :
    GammaOrderLogic.GammaDefinable B (ratHalfspace a q) := by
  have hset : ratHalfspace a q = ({s : Fin n → GammaU | ratVal q < monomial s a})ᶜ := by
    ext s
    simp [ratHalfspace]
  rw [hset]
  exact GammaRelationLogic.complement_definable_base B _
    (GammaMapOrder.lt_maps_definable B _ _
      (GammaDefinableMaps.constant_definable B (ratVal q) (hrat q))
      (monomial_map_definable B a))

private theorem rationalPolyhedral_definable (B : Base (M := 𝕌))
    (hrat : ∀ q : ℚ, GammaDefinableClosureAtBase B (ratVal q))
    {n : ℕ} {D : Set (Fin n → GammaU)} (hD : IsRationalPolyhedralSet D) :
    GammaOrderLogic.GammaDefinable B D := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  have hset :
      {s : Fin n → GammaU | β (fun i => decide (s ∈ ratHalfspace (a i) (q i))) = true} =
        ⋃ σ : {σ : Fin N → Bool // β σ = true},
          ⋂ i : Fin N,
            if σ.val i = true then ratHalfspace (a i) (q i) else (ratHalfspace (a i) (q i))ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · intro hs
      refine ⟨fun i => decide (s ∈ ratHalfspace (a i) (q i)), hs, fun i => ?_⟩
      by_cases hi : s ∈ ratHalfspace (a i) (q i) <;> simp [hi]
    · rintro ⟨σ, hσ, hs⟩
      have heq : (fun i => decide (s ∈ ratHalfspace (a i) (q i))) = σ := by
        funext i
        have hi := hs i
        cases hσi : σ i
        · simp only [hσi, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hi
          simp [hi]
        · simp only [hσi, ↓reduceIte] at hi
          simp [hi]
      rw [heq]
      exact hσ
  rw [hset]
  refine GammaQuantifierLogic.finite_iUnion_definable_base B _ fun σ => ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base B _ fun i => ?_
  by_cases hσi : σ.val i = true
  · rw [ite_eq_left hσi]
    exact ratHalfspace_definable_of B hrat (a i) (q i)
  · rw [ite_eq_right hσi]
    exact GammaRelationLogic.complement_definable_base B _
      (ratHalfspace_definable_of B hrat (a i) (q i))

private theorem rationalPolyhedral_definable_S {n : ℕ} {D : Set (Fin n → GammaU)}
    (hD : IsRationalPolyhedralSet D) : GammaOrderLogic.GammaDefinable S_base D :=
  rationalPolyhedral_definable S_base
    (fun q => (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)) hD

private def rvOfVFMap (B : Base (M := 𝕌)) (n : ℕ) :
    GammaGroundMap (GammaGroundDefSet.univ ambient.hc B (rawVFSpace (M := 𝕌) n))
      (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) n)) :=
  GammaGroundMap.ofGlobal _ _ (universalTupleRVMap B.real n) (fun _ => Set.mem_univ _)

private def rvValueTarget (B : Base (M := 𝕌)) {n : ℕ} (I : Set (Fin n → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) :
    GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) n) :=
  let U := gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI)
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc B (rawRVSpace n))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace n) B.real)) (fun _ => Set.mem_univ _)).image

private theorem mem_rvValueTarget (B : Base (M := 𝕌)) {n : ℕ} (I : Set (Fin n → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) (y : Fin n → RV0U) :
    y ∈ (rvValueTarget B I hI).carrier ↔ ∃ s ∈ I, ∀ i, (s i).val = Values.vrv (y i) := by
  change (∃ u : gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI),
      (fun i => (u.val i : RV0U)) = y) ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rvUnitTupleValues u.val, u.property, fun _ => rfl⟩
  · rintro ⟨s, hs, he⟩
    have hy (i : Fin n) : y i ≠ 0 := by
      intro hi
      apply (s i).property
      rw [he i, hi, Values.infinity_eq_zero]
      exact RVOperations.vrv_zero
    let u : Fin n → AllExponent.Section3.RVU := fun i => Units.mk0 (y i) (hy i)
    have hu : rvUnitTupleValues u = s := by
      funext i
      exact Subtype.ext (he i).symm
    refine ⟨⟨u, ?_⟩, rfl⟩
    change rvUnitTupleValues u ∈ I
    rwa [hu]

/-- The set `{x ∈ A : v(φ(x)) ∈ I}` is definable over `𝕊₀`, for a rational polyhedral set
`I ⊆ Γ`. -/
theorem valueRestrict_definable {n : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0)} := by
  have hdef := rationalPolyhedral_definable S0_base
    (fun q => gamma_name_definable S0_base (ratVal q) (Set.mem_range_self q)) hI
  let T := rvValueTarget S0_base I hdef
  apply ((rvOfVFMap S0_base 1).comp φ).definable_preimage T.definable |>.congr
  intro x
  change (∃ a : A, a.val = x ∧
    (fun i => Section2.rv 𝕌 ((φ a).val i)) ∈ T.carrier) ↔ _
  simp only [T, mem_rvValueTarget]
  simp only [Fin.forall_fin_one]
  rfl

/-- `A ∩ {v(φ) ∈ I} = {x ∈ A : v(φ(x)) ∈ I}`. -/
def valueRestrict {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0)}
  definable := valueRestrict_definable A φ I hI

theorem valueRestrict_subset {n : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    (valueRestrict A φ I hI).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- The fiber `D_{ν,s} = {s' : (s', s) ∈ 𝒟}` of a total space `𝒟 ⊆ Γ^k × Γ`. -/
def polyFibre {k : ℕ} (𝒟 : Set (Fin (k + 1) → GammaU)) (s : GammaU) : Set (Fin k → GammaU) :=
  {s' | Fin.snoc s' s ∈ 𝒟}

/-- `{(s', s) : s ∈ I, s' ∈ D_{ν,s}}`. -/
def polyOver {k : ℕ} (𝒟 : Set (Fin (k + 1) → GammaU)) (I : Set (Fin 1 → GammaU)) :
    Set (Fin (k + 1) → GammaU) :=
  {p | p ∈ 𝒟 ∧ (fun _ : Fin 1 => p (Fin.last k)) ∈ I}

/-- The function `s ↦ 1_I(s) χ_b(D_{ν,s})` on `Γ`. -/
def polyFibreChi {k : ℕ} (𝒟 : Set (Fin (k + 1) → GammaU)) (I : Set (Fin 1 → GammaU)) :
    (Fin 1 → GammaU) → ℤ :=
  fun s => if s ∈ I then chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) (polyFibre 𝒟 (s 0))
    else 0

/-- There is a finite set `W ⊆ ℚ` (`pts`) such that the numbers `χ_b(D_{ν,s})` are constant on each
open interval of `Γ` between consecutive points of `{−∞} ∪ W ∪ {∞}` (and, trivially, at each point
of `W`). -/
def PiecewiseConstantChi {N : ℕ} (k : Fin N → ℕ) (𝒟 : ∀ ν, Set (Fin (k ν + 1) → GammaU)) : Prop :=
  ∃ pts : Finset ℚ, ∀ ν, ∀ s s' : GammaU,
    (∀ q ∈ pts, (s < ratVal q ↔ s' < ratVal q) ∧ (s = ratVal q ↔ s' = ratVal q)) →
      chiOf (GammaBaseExtension.withGamma S_base {s}) (polyFibre (𝒟 ν) s) =
        chiOf (GammaBaseExtension.withGamma S_base {s'}) (polyFibre (𝒟 ν) s')

private def prependEmptyVF (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q S0_base.real)
      (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) S0_base.real) :=
  ((universalEmptyVFMap Q S0_base.real).pair (Map.id (DefSet.univ Q S0_base.real))).toUniv

private theorem emptyVF_prod_eta {T : Type} (q : (Fin 0 → VFU) × T) :
    (Fin.elim0, q.2) = q :=
  Prod.ext (Subsingleton.elim _ _) rfl

private def emptyVFSlice {Q : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc S0_base ((rawVFSpace (M := 𝕌) 0).prod Q)) :
    GammaGroundDefSet ambient.hc S0_base Q :=
  ⟨{q | (Fin.elim0, q) ∈ D.carrier}, D.definable.preimage (prependEmptyVF Q)⟩

private def emptyVFSliceMap {Q R : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc S0_base ((rawVFSpace (M := 𝕌) 0).prod Q))
    (f : ((rawVFSpace (M := 𝕌) 0).prod Q).Carrier → R.Carrier)
    (hf : GammaGroundDefinable ambient.hc S0_base (((rawVFSpace (M := 𝕌) 0).prod Q).prod R)
      {z | z.1 ∈ D.carrier ∧ f z.1 = z.2}) :
    GammaGroundMap (emptyVFSlice D) (GammaGroundDefSet.univ ambient.hc S0_base R) where
  toFun u := ⟨f (Fin.elim0, u.val), Set.mem_univ _⟩
  graph_definable := by
    apply (hf.preimage (Map.prodUnivMap (prependEmptyVF Q) (Map.id (DefSet.univ R S0_base.real)))).congr
    intro z
    change ((Fin.elim0, z.1) ∈ D.carrier ∧ f (Fin.elim0, z.1) = z.2) ↔ _
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨hu ▸ u.property, hu ▸ he⟩

private theorem transferredMixedBijection_val {a b c d : ℕ}
    {X : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) a b)}
    {Y : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) c d)}
    (f : GammaGroundBijection X Y) (x : mixedToS X) :
    ((sortedTransferMixedBijection definable_S_of_S0 f).map x).val =
      (f.map ⟨x.val, x.property⟩).val := by
  change ((nativeMixedDomainEquiv (mixedToS Y)).symm
    (nativeMixedDomainEquiv Y (f.map ((nativeMixedDomainEquiv X).symm
      (nativeMixedDomainEquiv (mixedToS X) x))))).val = _
  rw [show nativeMixedDomainEquiv (mixedToS X) x =
    nativeMixedDomainEquiv X ⟨x.val, x.property⟩ from rfl, Equiv.symm_apply_apply]
  change ((nativeMixedDomainEquiv (mixedToS Y)).symm
    ((nativeMixedDomainEquiv (mixedToS Y)) ⟨_, (f.map ⟨x.val, x.property⟩).property⟩)).val = _
  rw [Equiv.symm_apply_apply]

private def milnorValueTarget (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) := by
  have ht : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => Section2.rv 𝕌 tElem} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  let Y := rvValueTarget S_base I (rationalPolyhedral_definable_S hI)
  let R := DefSet.univ (rawRVSpace (M := 𝕌) 2) S_base.real
  exact ⟨_, (ht.preimage (rvSelectCoordinates (fun _ : Fin 1 => 0) R)).inter
    (Y.definable.preimage (rvSelectCoordinates (fun _ : Fin 1 => 1) R))⟩

private theorem mem_milnorValueTarget (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I)
    (y : Fin 2 → RV0U) :
    y ∈ (milnorValueTarget I hI).carrier ↔
      y 0 = Section2.rv 𝕌 tElem ∧ ∃ s ∈ I, (s 0).val = Values.vrv (y 1) := by
  change ((fun _ : Fin 1 => y 0) ∈ ({fun _ : Fin 1 => Section2.rv 𝕌 tElem} : Set (Fin 1 → RV0U)) ∧
    (fun _ : Fin 1 => y 1) ∈ (rvValueTarget S_base I (rationalPolyhedral_definable_S hI)).carrier) ↔ _
  rw [Set.mem_singleton_iff, mem_rvValueTarget]
  simp only [Fin.forall_fin_one, funext_iff]

open Section3RVCodeBridge in
private def rvLabelToS {n e : ℕ}
    {U : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) n)}
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e))) :
    GammaGroundMap (sortedTransferRVDomain definable_S_of_S0 U)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :=
  (mapOfRaw (rawDomain U) (definable_S_of_S0 _ _ (rawDomain_definable U)) (rawMap f)
    (definable_S_of_S0 _ _ (rawMap_definable f)) (by
      rintro _ ⟨u, hu, rfl⟩ i
      rw [rawMap_apply f ⟨u, hu⟩]
      exact ((f ⟨u, hu⟩).val i).property)).comp
    (sortedTransferRVRawBijection definable_S_of_S0 U).map

open Section3RVCodeBridge in
private theorem rvLabelToS_val {n e : ℕ}
    {U : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) n)}
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)))
    (u : sortedTransferRVDomain definable_S_of_S0 U) :
    (rvLabelToS f u).val = (f ⟨u.val, u.property⟩).val := by
  apply rvValues_injective
  exact rawMap_apply f ⟨u.val, u.property⟩

private theorem valueLifts {n e : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver S0_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)))
      (part : Fin N → GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
      (hpart : ∀ i, (part i).carrier ⊆ A.carrier)
      (f : ∀ i, GammaGroundBijection (part i) (gammaGroundObjectLift (U i))),
      (∀ i j, i ≠ j → Disjoint (part i).carrier (part j).carrier) ∧
      (∀ x, x ∈ A.carrier ↔ ∃ i, x ∈ (part i).carrier) ∧
      ∀ i (a : part i), ∃ u : (U i).domain, u.val = ((f i).map a).val.2 ∧
        (label i u).val = (ρ ⟨a.val, hpart i a.property⟩).val := by
  -- Use the unique point of VF^0 to apply the family version of Lemma 3.2.
  let sourceProj := universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawMixedSpace n 0) S0_base.real
  let paramA : GammaGroundDefSet ambient.hc S0_base (AllExponent.Section3.paramMixedSpace 0 n 0) :=
    ⟨{x | x.2 ∈ A.carrier}, A.definable.preimage sourceProj⟩
  let forgetParam : GammaGroundMap paramA A :=
    GammaGroundMap.ofGlobal paramA A sourceProj (fun x => x.property)
  obtain ⟨N, pieces, hdisjoint, hcover⟩ := AllExponent.Section3.lemma_3_2 paramA (ρ.comp forgetParam)
  let F (i : Fin N) := (pieces i).family
  let part (i : Fin N) := emptyVFSlice (pieces i).piece
  have hpart (i : Fin N) : (part i).carrier ⊆ A.carrier :=
    fun _ hx => (pieces i).piece_subset hx
  let volume (i : Fin N) :=
    emptyVFSliceMap (R := rawRVSpace (F i).k) (F i).domain (F i).volume (F i).volume_definable
  let U (i : Fin N) : RVObjectOver S0_base (F i).k :=
    { arity := (F i).arity
      domain := emptyVFSlice (F i).domain
      volume := volume i
      finite := fun y => by
        apply (((F i).volume_finite Fin.elim0 y.val).preimage Subtype.val_injective.injOn).subset
        intro u hu
        exact ⟨u.property, congrArg Subtype.val hu⟩
      nonzero := fun u j => (F i).volume_ne_zero _ u.property j }
  let label (i : Fin N) :=
    emptyVFSliceMap (R := rawRVSpace e) (F i).domain (F i).label (F i).label_definable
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
    let f := emptyVFSliceMap (R := R) (pieces i).piece (pieces i).map (pieces i).map_definable
    let proj := GammaGroundMap.ofGlobal (GammaGroundDefSet.univ ambient.hc S0_base R)
      (GammaGroundDefSet.univ ambient.hc S0_base Q)
      (universalProductSnd (rawVFSpace (M := 𝕌) 0) Q S0_base.real) (fun _ => Set.mem_univ _)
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


private def valueLiftCut {d e : ℕ} (U : RVObjectOver S0_base d)
    (label : GammaGroundMap U.domain (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)))
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) : RVObjectOver S_base d :=
  (sortedTransferRVObject definable_S_of_S0 U).restrict
    ((rvLabelToS label).preimage T) ((rvLabelToS label).preimage_subset T)

private theorem valueLifts_volume {n e : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver S0_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e))),
      (∀ i u j, (label i u).val j ≠ 0) ∧
      ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
        (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)),
        (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
        VolObj (vfSetObject D) =
          ∑ i, ThetaEquiv (Eb S_context (rvModPClass (valueLiftCut (U i) (label i) T))) := by
  obtain ⟨N, d, U, label, part, hpart, bij, hdis, hcov, hlabel⟩ := valueLifts A ρ
  refine ⟨N, d, U, label, ?_, ?_⟩
  · intro i u j
    obtain ⟨y, hy⟩ := DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) ((U i).volume u).val
    let q : gammaGroundObjectLift (U i) := ⟨(y, u.val), u, rfl, hy.symm⟩
    obtain ⟨a, ha⟩ := (bij i).bijective.2 q
    obtain ⟨u', hu', hlabel'⟩ := hlabel i a
    rw [ha] at hu'
    have hu : u' = u := Subtype.ext hu'
    exact hu ▸ (congrFun hlabel' j ▸ hρ ⟨a.val, hpart i a.property⟩ j)
  intro T D hD
  let X (i : Fin N) := valueLiftCut (U i) (label i) T
  let V (i : Fin N) := (X i).domain
  have hV (i : Fin N) : (V i).carrier ⊆ (U i).domain.carrier :=
    (rvLabelToS (label i)).preimage_subset T
  have hV_mem (i : Fin N) (u : (U i).domain) :
      u.val ∈ (V i).carrier ↔ (label i u).val ∈ T.carrier := by
    constructor
    · rintro ⟨u', hu, hv⟩
      rwa [rvLabelToS_val, show (⟨u'.val, u'.property⟩ : (U i).domain) = u from Subtype.ext hu] at hv
    · intro hu
      exact ⟨⟨u.val, u.property⟩, rfl, (rvLabelToS_val (label i) ⟨u.val, u.property⟩).symm ▸ hu⟩
  have hvolume (i : Fin N) (u : V i) :
      ((X i).volume u).val = ((U i).volume ⟨u.val, hV i u.property⟩).val :=
    sortedTransferRVVolume_value definable_S_of_S0 (U i) ⟨u.val, hV i u.property⟩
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
  let f (i : Fin N) := sortedTransferMixedBijection definable_S_of_S0 (bij i)
  let piece (i : Fin N) := (f i).inverseImage (liftRV (X i)).domain
  have hpiece (i : Fin N) (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
      x ∈ (piece i).carrier ↔ x ∈ (part i).carrier ∧ x ∈ D.carrier := by
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h := ((hlift i _).mp ha).2
      rw [transferredMixedBijection_val (bij i) a] at h
      exact ⟨a.property, (hmem i ⟨a.val, a.property⟩).mpr h⟩
    · rintro ⟨hp, hx⟩
      let a : mixedToS (part i) := ⟨x, hp⟩
      refine ⟨a, rfl, (hlift i _).mpr ⟨((f i).map a).property, ?_⟩⟩
      rw [show ((f i).map a).val = _ from transferredMixedBijection_val (bij i) a]
      exact (hmem i ⟨x, hp⟩).mp hx
  have hdisjoint (i j : Fin N) (hne : i ≠ j) : Disjoint (piece i).carrier (piece j).carrier :=
    Set.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (hdis i j hne) ((hpiece i x).mp hi).1 ((hpiece j x).mp hj).1
  have hcover (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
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

private def valueComplexSetToS {m : ℕ}
    (Z : GammaGroundDefSet ambient.hc AllExponent.Section3.C_base (rawRVUnitSpace (M := 𝕌) m)) :
    GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) m) :=
  Z.monoBase (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) (Set.empty_subset _)

private def valueVolumeCoefficient {m : ℕ}
    (Z : GammaGroundDefSet ambient.hc AllExponent.Section3.C_base (rawRVUnitSpace (M := 𝕌) m))
    (k : ℕ) : KMuHatVar :=
  ThetaEquiv (unitRESClass S_context (valueComplexSetToS Z)) * torusVar ^ k

private theorem valueChartVolume {m k d : ℕ}
    (Z : GammaGroundDefSet ambient.hc AllExponent.Section3.C_base (rawRVUnitSpace (M := 𝕌) m))
    (D : Set (Fin k → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D)
    (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (m + k)))
    (hV : V.carrier =
      {x | (fun i => x (Fin.castAdd k i)) ∈ Z.carrier ∧
        (fun i => AllExponent.Section3.vrv (x (Fin.natAdd m i))) ∈ D})
    (X : RVObjectOver S_base d) (f : GammaGroundBijection X.domain V) :
    ThetaEquiv (Eb S_context (rvModPClass X)) =
      chiOf S_base D • valueVolumeCoefficient Z k := by
  let ZS := valueComplexSetToS Z
  let Ddef := Section3GammaCodeBridge.native ambient.hc D hD
  let prodSet := (gammaGroundRVUnitTupleProductMap (ZS.prod (gammaGroundRVUnitGammaPreimage Ddef))).image
  have hprod : V.carrier = prodSet.carrier := by
    rw [hV]
    ext w
    change _ ↔ ∃ u : ZS.prod (gammaGroundRVUnitGammaPreimage Ddef), Fin.append u.val.1 u.val.2 = w
    constructor
    · rintro ⟨hz, hw⟩
      refine ⟨⟨((fun i => w (Fin.castAdd k i)), (fun i => w (Fin.natAdd m i))), hz, hw⟩, ?_⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    · rintro ⟨u, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [Fin.append_left]
        change (fun i => u.val.1 i) ∈ ZS.carrier
        exact u.property.1
      · simp only [Fin.append_right]
        change (fun i => AllExponent.Section3.vrv (u.val.2 i)) ∈ Ddef.carrier
        exact u.property.2
  let f' : GammaGroundBijection prodSet X.domain :=
    f.symm.comp (GammaGroundBijection.ofCarrierEq hprod.symm)
  have hval : Eb S_context (rvModPClass X) =
      unitRESClass S_context ZS * ((chiOf S_base D : KRESReduced S_base) * torusRES S_base ^ k) := by
    change nativeGroundRVEvaluation S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
      S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
      (Section3RVClassCuts.ordinaryClass X) = _
    rw [← nativeUnitRVSetValue_object S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
      S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded prodSet X f']
    change nativeUnitRVSetValue _ _ _ _ _ _ _ _ _ _
      (gammaGroundRVUnitTupleProductMap (ZS.prod (gammaGroundRVUnitGammaPreimage Ddef))).image = _
    rw [nativeUnitRVSetValue_product, nativeUnitRVSetValue_gamma, chiOf_S D hD]
    rfl
  rw [hval, map_mul, map_mul, map_intCast, map_pow, valueVolumeCoefficient, zsmul_eq_mul]
  rw [Theta_torus]
  ring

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

private structure ValueChart (e : ℕ) where
  m : ℕ
  k : ℕ
  Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m)
  Z_subset : Z.carrier ⊆ residueTorus m
  D : Set (Fin k → GammaU)
  D_poly : IsRationalPolyhedralSet D
  α : Fin e → Fin m → ℤ
  a : Fin e → Fin k → ℤ

private def ValueChart.zPart {e : ℕ} (P : ValueChart e) (x : Fin (P.m + P.k) → RVU) :
    Fin P.m → RVU := x ∘ Fin.castAdd P.k

private def ValueChart.uPart {e : ℕ} (P : ValueChart e) (x : Fin (P.m + P.k) → RVU) :
    Fin P.k → RVU := x ∘ Fin.natAdd P.m

private def ValueChart.coord {e : ℕ} (P : ValueChart e) (j : Fin e)
    (x : Fin (P.m + P.k) → RVU) : RVU :=
  monomial (P.zPart x) (P.α j) * monomial (P.uPart x) (P.a j)

private theorem monomial_value {n : ℕ} (x : Fin n → RVU) (a : Fin n → ℤ) :
    vrv (monomial x a) = monomial (fun i => vrv (x i)) a := by
  simp [monomial, map_prod]

private theorem ValueChart.coord_value {e : ℕ} (P : ValueChart e) (j : Fin e)
    (x : Fin (P.m + P.k) → RVU) (hz : P.zPart x ∈ P.Z.carrier) :
    vrv (P.coord j x) = monomial (fun i => vrv (P.uPart x i)) (P.a j) := by
  rw [ValueChart.coord, map_mul, monomial_value, monomial_value]
  have hz' : ∀ l, vrv (P.zPart x l) = 1 := P.Z_subset hz
  simp [monomial, hz']

private theorem eb_eq_native {d : ℕ} (U : RVObjectOver S_base d) :
    Eb S_context (rvModPClass U) =
      nativeGroundRVEvaluation S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
        S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
        S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
        (Section3RVClassCuts.ordinaryClass U) := rfl

private theorem monomial_sum_value {G : Type*} [CommGroup G] {k : ℕ} {ι : Type*}
    (s : Finset ι) (u : Fin k → G) (a : ι → Fin k → ℤ) :
    monomial u (∑ i ∈ s, a i) = ∏ i ∈ s, monomial u (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    simp only [monomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

private theorem monomial_smul_value {G : Type*} [CommGroup G] {k : ℕ} (u : Fin k → G)
    (n : ℤ) (a : Fin k → ℤ) :
    monomial u (n • a) = monomial u a ^ n := by
  rw [monomial, monomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem monomial_append_value {G : Type*} [CommGroup G] {m k : ℕ}
    (x : Fin (m + k) → G) (a : Fin m → ℤ) (b : Fin k → ℤ) :
    monomial x (Fin.append a b) =
      monomial (x ∘ Fin.castAdd k) a * monomial (x ∘ Fin.natAdd m) b := by
  simp only [monomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply]

private def rvUnitSelectMap (B : Base (M := 𝕌)) {m n : ℕ} (e : Fin n → Fin m) :
    Map (DefSet.univ (rawRVUnitSpace (M := 𝕌) m) B.real)
      (DefSet.univ (rawRVUnitSpace (M := 𝕌) n) B.real) :=
  rvUnitRectangularMonomialMap B.real (fun i => Pi.single (e i) 1)

private theorem rvUnitSelectMap_val (B : Base (M := 𝕌)) {m n : ℕ} (e : Fin n → Fin m)
    (x : DefSet.univ (rawRVUnitSpace (M := 𝕌) m) B.real) :
    (rvUnitSelectMap B e x).val = x.val ∘ e := by
  funext i
  change monomial x.val (Pi.single (e i) 1) = x.val (e i)
  simp [monomial, Pi.single_apply]

private theorem rvMonomial_eq_t_definable {n : ℕ} (a : Fin n → ℤ) :
    GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) n)
      {x | (monomial x a).val = Section2.rv 𝕌 tElem} := by
  have hT : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => Section2.rv 𝕌 tElem} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  let f := (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 1) S_base.real)).comp
    (rvUnitRectangularMonomialMap S_base.real (fun _ : Fin 1 => a))
  refine (hT.preimage f).congr fun x => ?_
  change (fun _ : Fin 1 => (monomial x a).val) ∈
    ({fun _ : Fin 1 => Section2.rv 𝕌 tElem} : Set (Fin 1 → RV0U)) ↔ _
  rw [Set.mem_singleton_iff]
  exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

private theorem milnor_piece_eval {m k : ℕ}
    (Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m))
    (hZ : Z.carrier ⊆ residueTorus m) (α : Fin m → ℤ) (a : Fin k → ℤ)
    (E₀ : Set (Fin k → GammaU)) (hE₀ : IsRationalPolyhedralSet E₀) (hne₀ : E₀.Nonempty)
    (hconst : ∀ s ∈ E₀, monomial s a = ratVal 1) :
    ∃ C : KMuHatVar, ∀ (E : Set (Fin k → GammaU)) (_hE : IsRationalPolyhedralSet E),
      E.Nonempty → E ⊆ E₀ →
      ∀ (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (m + k))),
        V.carrier = {x | x ∘ Fin.castAdd k ∈ Z.carrier ∧ x ∘ Fin.natAdd m ∈ sharp E ∧
          (monomial x (Fin.append α a)).val = Section2.rv 𝕌 tElem} →
      ∀ {d : ℕ} (X : RVObjectOver S_base d), GammaGroundBijection X.domain V →
        ThetaEquiv (Eb S_context (rvModPClass X)) = chiOf S_base E • C := by
  let h : GammaGroundMap Z (GammaGroundDefSet.univ ambient.hc C_base (rawRVUnitSpace (M := 𝕌) 1)) :=
    gammaGroundRVUnitRectangularMonomialMap Z (fun _ : Fin 1 => α)
  have hres : ∀ z : Z, vrv ((h z).val 0) = 1 := by
    intro z
    change vrv (monomial z.val α) = 1
    have hzval : ∀ i, vrv (z.val i) = 1 := hZ z.property
    simp [monomial, hzval]
  let P : PreparedPiece :=
    ⟨m, k, Z, hZ, E₀, hne₀, hE₀, 1, fun _ => h, fun _ => hres, fun _ => a,
      fun _ s hs t ht => (hconst s hs).trans (hconst t ht).symm⟩
  obtain ⟨β⟩ := adaptedBasis_exists P
  obtain ⟨ω, hω⟩ := β.exists_const_value
  have ha : a ∈ P.saturation := by
    change (fun i => (a i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun j : Fin 1 => fun i => (P.a j i : ℚ)))
    exact Submodule.subset_span ⟨0, rfl⟩
  rw [← β.span_eq, Submodule.mem_span_range_iff_exists_fun] at ha
  obtain ⟨b, hb⟩ := ha
  have hmon (u : Fin k → RVU) :
      monomial u a = monomial (fun i => monomial u (β.b (.inl i))) b := by
    rw [← hb, monomial_sum_value]
    change _ = ∏ i, (monomial u (β.b (.inl i))) ^ b i
    simp only [Function.comp_apply, monomial_smul_value]
  let Zs := Z.monoBase (C := S_base)
    (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) (Set.empty_subset _)
  have hz : GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (m + β.κ))
      {v | v ∘ Fin.castAdd β.κ ∈ Z.carrier} := by
    apply (Zs.definable.preimage (rvUnitSelectMap S_base (Fin.castAdd β.κ))).congr
    intro v
    rw [Set.mem_ofPred_eq, rvUnitSelectMap_val]
    rfl
  let W := gammaGroundRVUnitValueFibre
    (GammaGroundDefSet.univ ambient.hc S_base (rawRVUnitSpace (M := 𝕌) β.κ))
    (fun i => ratVal (ω i))
    (fun i => (ratVal_definable_S (ω i)).mono subset_rfl (Set.empty_subset _))
  have hw : GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (m + β.κ))
      {v | ∀ i, vrv (v (Fin.natAdd m i)) = ratVal (ω i)} := by
    apply (W.definable.preimage (rvUnitSelectMap S_base (Fin.natAdd m))).congr
    intro v
    rw [Set.mem_ofPred_eq, rvUnitSelectMap_val]
    change (True ∧ (fun i => vrv (v (Fin.natAdd m i))) = fun i => ratVal (ω i)) ↔ _
    simp only [true_and, funext_iff]
    rfl
  let V₀ : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (m + β.κ)) :=
    ⟨_, hz.inter (hw.inter (rvMonomial_eq_t_definable (Fin.append α b)))⟩
  have hV₀ : ∀ v ∈ V₀.carrier, (fun i => v (Fin.castAdd β.κ i)) ∈ Z.carrier ∧
      ∀ i, vrv (v (Fin.natAdd m i)) = ratVal (ω i) := fun _ hv => ⟨hv.1, hv.2.1⟩
  refine ⟨ThetaEquiv (unitRESClass S_context V₀) * torusVar ^ β.k'', ?_⟩
  intro E hE hneE hEE V hV d X eX
  let Q : PreparedPiece :=
    { P with
      E := E
      E_nonempty := hneE
      E_poly := hE
      a_const := fun _ s hs t ht => (hconst s (hEE hs)).trans (hconst t (hEE ht)).symm }
  let βQ : AdaptedBasis Q := ⟨β.κ, β.k'', β.b, β.span_eq⟩
  have hQV : V.carrier = {x | x ∈ Q.carrier ∧ Fin.append (Q.zPart x) (βQ.w x) ∈ V₀.carrier} := by
    rw [hV]
    ext x
    let z : Fin m → RVU := x ∘ Fin.castAdd k
    let u : Fin k → RVU := x ∘ Fin.natAdd m
    let w : Fin β.κ → RVU := fun i => monomial u (β.b (.inl i))
    let y : Fin (m + β.κ) → RVU := Fin.append z w
    change (z ∈ Z.carrier ∧ u ∈ sharp E ∧
      (monomial x (Fin.append α a)).val = Section2.rv 𝕌 tElem) ↔
      (z ∈ Z.carrier ∧ u ∈ sharp E) ∧
      y ∘ Fin.castAdd β.κ ∈ Z.carrier ∧
      (∀ i, vrv (y (Fin.natAdd m i)) = ratVal (ω i)) ∧
      (monomial y (Fin.append α b)).val = Section2.rv 𝕌 tElem
    have hyz : y ∘ Fin.castAdd β.κ = z := funext fun i => Fin.append_left z w i
    have hyw : y ∘ Fin.natAdd m = w := funext fun i => Fin.append_right z w i
    have hp : monomial y (Fin.append α b) = monomial x (Fin.append α a) := by
      rw [monomial_append_value, monomial_append_value, hyz, hyw]
      exact congrArg (monomial z α * ·) (hmon u).symm
    rw [hyz, hp]
    constructor
    · rintro ⟨hz', hu, hval⟩
      refine ⟨⟨hz', hu⟩, hz', ?_, hval⟩
      intro i
      rw [show y (Fin.natAdd m i) = w i from congrFun hyw i]
      have hui : (fun j => vrv (u j)) ∈ E := hu
      have hωi := hω _ (hEE hui) i
      simpa only [w, monomial, map_prod, map_zpow] using hωi
    · rintro ⟨⟨hz', hu⟩, -, -, hval⟩
      exact ⟨hz', hu, hval⟩
  have h := lemma_4_2_a Q βQ ω (fun s hs i => hω s (hEE hs) i) V₀ hV₀ V hQV X eX
  change _ = (chiOf S_base E : KMuHatVar) * ThetaEquiv (unitRESClass S_context V₀) * torusVar ^ β.k'' at h
  simpa only [zsmul_eq_mul, mul_assoc] using h

private theorem chart_partition {d e : ℕ} (U₀ : RVObjectOver S0_base d)
    (ρ : GammaGroundMap U₀.domain
      (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ u i, (ρ u).val i ≠ 0)
    (hpoly : ∀ {k : ℕ} {D : Set (Fin k → GammaU)}, IsRelOpenRatPolyhedron D →
      IsRationalPolyhedralSet D) :
    ∃ (N : ℕ) (P : Fin N → ValueChart e), ∀
      (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
      (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) U₀.arity))
      (hA : A.carrier ⊆ (sortedTransferRVObject definable_S_of_S0 U₀).domain.carrier)
      (_ : ∀ x, x ∈ A.carrier ↔ ∃ u : U₀.domain, u.val = x ∧ (ρ u).val ∈ T.carrier),
      ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
        (X : Fin N → RVObjectOver S_base d),
        (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
        (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
          (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
          (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
        ThetaEquiv (Eb S_context (rvModPClass
          ((sortedTransferRVObject definable_S_of_S0 U₀).restrict A hA))) =
          ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, K, f, Q, hD, hG, hd, hc⟩ := lemma_3_3_RV0_rational U₀.domain ρ
  -- Every label coordinate survives deletion of the zero coordinates.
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
  let P (i : Fin N) : ValueChart e :=
    ⟨(Q i).resArity, (Q i).valArity, (Q i).Z, (Q i).Z_subset, (Q i).D, hpoly (hD i), α i, a i⟩
  refine ⟨N, P, ?_⟩
  intro T A hA hU
  let U := (sortedTransferRVObject definable_S_of_S0 U₀).restrict A hA
  have hgraph (i : Fin N) {y : Fin (K i) → RVU} (hy : y ∈ (Q i).carrier.carrier) :
      ∃ u : U₀.domain, zeroExtend (f i) y = Fin.append u.val (ρ u).val := by
    show zeroExtend (f i) y ∈ graphSet0 U₀.domain ρ
    rw [← hc]
    exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
  let G (i : Fin N) := sortedTransferRVDomain definable_S_of_S0
    (⟨zeroExtend (f i) '' (Q i).carrier.carrier, hG i⟩ :
      GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) (U₀.arity + e)))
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
  -- Express each restricted graph piece in its residue and value coordinates.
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
      · simpa [ValueChart.zPart, P, Function.comp_def] using hm.1
      · simpa [ValueChart.uPart, P, sharp, Function.comp_def] using hm.2
      · convert hy.2 using 1
        funext j
        change ((P i).coord j _ : RV0U) = zeroExtend (f i) y.val (Fin.natAdd U₀.arity j)
        rw [← hw' i j, zeroExtend_apply_emb, ha i j y.val hy.1]
        simp [ValueChart.coord, ValueChart.zPart, ValueChart.uPart, P, Function.comp_def]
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
          (by simp [ValueChart.coord, ValueChart.zPart, ValueChart.uPart, P, Function.comp_def])
      exact ⟨⟨y, hy, hyT⟩, (hq i ⟨y, hy, hyT⟩).trans hx'⟩
  · simp only [eb_eq_native]
    rw [← map_sum]
    exact congrArg ThetaEquiv (nativeGroundRVEvaluation_finite_partition S_context.model00
      Section5.GammaQE.gamma_piecewise_rational_affine S_context.uncountable.le S_context.saturated
      ambient.hc S_base S_context.small_real S_context.small_gamma S_context.nontrivial_definable_gamma
      EulerKind.bounded U (fun i => (g i).image) hdis hcov)

open DiamondIntegral.Section8.GammaCells (ι ι_le_iff ι_one ι_prod ι_qpow ι_zpow_rat)

private theorem join_unary_eq_snoc {α : Type*} {k : ℕ} (x : Fin k → α) (s : Fin 1 → α) :
    FiniteTupleBlocks.join 1 k x s ∘ Fin.cast (Nat.add_comm k 1) = Fin.snoc x (s 0) := by
  induction k with
  | zero =>
    funext i
    have hi : i = Fin.last 0 := Fin.ext (by have h := i.isLt; omega)
    rw [hi]
    change s 0 = @Fin.snoc 0 (fun _ => α) x (s 0) (Fin.last 0)
    rw [Fin.snoc_last]
  | succ k ih =>
    have he : FiniteTupleBlocks.join 1 (k + 1) x s ∘ Fin.cast (Nat.add_comm (k + 1) 1) =
        Fin.cons (x 0) (FiniteTupleBlocks.join 1 k (Fin.tail x) s ∘ Fin.cast (Nat.add_comm k 1)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [FiniteTupleBlocks.join, Function.comp_def]
      · simp [FiniteTupleBlocks.join, Function.comp_def]
    rw [he, ih (Fin.tail x), Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]

private theorem chiOf_empty (B : Base (M := 𝕌)) {k : ℕ} :
    chiOf B (∅ : Set (Fin k → GammaU)) = 0 := by
  unfold chiOf
  split
  next h =>
    have he : GammaIndicators.indicatorFamily B ∅ h.1 = 0 := by
      apply Subtype.ext
      funext x
      simp [GammaIndicators.indicatorFamily]
    rw [he, map_zero]
  next => rfl

private def polyIndicator {k : ℕ}
    (D : Set (Fin (k + 1) → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D) :
    GammaIntegerFamilies.familySubgroup S_base (1 + k) :=
  GammaCoordinatePullback.pullback S_base (finCongr (Nat.add_comm k 1))
    (GammaIndicators.indicatorFamily S_base D hD)

private def polyPrefixIntegral {k : ℕ}
    (D : Set (Fin (k + 1) → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D) :
    GammaIntegerFamilies.familySubgroup S_base 1 :=
  GammaPrefixIntegration.integratePrefix S_context.model00 S_context.uncountable.le
    S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded 1 k
    (polyIndicator D hD)

private theorem polyPrefixIntegral_eval {k : ℕ}
    (D : Set (Fin (k + 1) → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D)
    (s : Fin 1 → GammaU) :
    (polyPrefixIntegral D hD).val s =
      chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) (polyFibre D (s 0)) := by
  have hγ := GammaParameterExtension.finite_gamma_extension_small S_context.uncountable.le S_base
    S_context.small_gamma s
  have hD' := GammaRelationLogic.preimage_definable_base S_base D hD
    (Fin.cast (Nat.add_comm k 1))
  have hs := GammaBlockSlices.slice_definable_base S_base 1 k _ hD' s
  change GammaOrderLogic.GammaDefinable _ {x | FiniteTupleBlocks.join 1 k x s ∘ Fin.cast (Nat.add_comm k 1) ∈ D} at hs
  simp_rw [join_unary_eq_snoc] at hs
  rw [polyPrefixIntegral, GammaPrefixIntegration.integratePrefix_fibre]
  unfold chiOf
  rw [dite_eq_left ⟨hs, S_context.small_real, hγ⟩]
  congr 1
  apply Subtype.ext
  funext x
  change (if FiniteTupleBlocks.join 1 k x s ∘ Fin.cast (Nat.add_comm k 1) ∈ D then (1 : ℤ) else 0) =
    if Fin.snoc x (s 0) ∈ D then (1 : ℤ) else 0
  rw [join_unary_eq_snoc]

private theorem chiOf_polyOver_eq_intChi {k : ℕ} (D : Set (Fin (k + 1) → GammaU))
    (I : Set (Fin 1 → GammaU))
    (hD : GammaOrderLogic.GammaDefinable S_base (polyOver D I)) :
    chiOf S_base (polyOver D I) = intChi S_base (polyFibreChi D I) := by
  let F := polyPrefixIntegral (polyOver D I) hD
  have hF : F.val = polyFibreChi D I := by
    funext s
    rw [polyPrefixIntegral_eval]
    have hconst : (fun _ : Fin 1 => s 0) = s := funext fun i => congrArg s (Subsingleton.elim 0 i)
    by_cases hs : s ∈ I
    · rw [polyFibreChi, ite_eq_left hs]
      congr 1
      ext x
      simp [polyFibre, polyOver, hconst, hs]
    · rw [polyFibreChi, ite_eq_right hs]
      have he : polyFibre (polyOver D I) (s 0) = ∅ := by
        ext x
        simp [polyFibre, polyOver, hconst, hs]
      rw [he, chiOf_empty]
  have hf : GammaFamilyIntegration.IntegerFamilyDefinable S_base (polyFibreChi D I) := hF ▸ F.property
  unfold chiOf intChi
  rw [dite_eq_left ⟨hD, S_context.small_real, S_context.small_gamma⟩,
    dite_eq_left ⟨hf, S_context.small_real, S_context.small_gamma⟩]
  have he : (⟨polyFibreChi D I, hf⟩ : GammaIntegerFamilies.familySubgroup S_base 1) = F :=
    Subtype.ext hF.symm
  rw [he]
  unfold F polyPrefixIntegral
  rw [← AddMonoidHom.comp_apply, ← GammaPrefixIntegration.integrateAll_factor]
  exact (GammaFubiniPermutation.integrateAll_equiv S_context.model00 S_context.uncountable.le
    S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine S_context.nontrivial_definable_gamma
    (k + 1) (1 + k) (finCongr (Nat.add_comm k 1))
    (GammaIndicators.indicatorFamily S_base (polyOver D I) hD)).symm

open DiamondIntegral.Section2.GammaStable in
private theorem halfspaceBoolean_of_definable_S {n : ℕ} {X : Set (Fin n → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    HalfspaceBoolean (substructureValues (Substructure.closure LRV (ambient.G.real : Set 𝕌))) X := by
  have hX' : GammaOrderLogic.GammaDefinable (DiamondIntegral.Section8.PuiseuxValues.base ambient) X :=
    hX.eliminate_definable_params (fun a ha => (subset_closureBase _).1 ha) ambient.hγ
  exact gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous (ambient.G.real : Set 𝕌) ambient.G.small_real X
    (DiamondIntegral.Section8.GammaCells.codeSet_definable ambient.hc _ hX')

private theorem rationalPolyhedral_of_definable_S {n : ℕ} {X : Set (Fin n → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) : IsRationalPolyhedralSet X := by
  have h := halfspaceBoolean_of_definable_S hX
  clear hX
  induction h with
  | halfspace a δ hδ =>
    obtain ⟨q, rfl⟩ := DiamondIntegral.Section8.PuiseuxValues.substructureValues_rational ambient δ hδ
    refine ⟨1, fun _ => a, fun _ => q, fun b => b 0, ?_⟩
    ext s
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    rfl
  | compl _ ih =>
    obtain ⟨N, a, q, β, rfl⟩ := ih
    refine ⟨N, a, q, fun b => !(β b), ?_⟩
    ext s
    simp
  | inter _ _ ih ih' =>
    obtain ⟨N, a, q, β, rfl⟩ := ih
    obtain ⟨M, a', q', β', rfl⟩ := ih'
    refine ⟨N + M, Fin.append a a', Fin.append q q',
      fun b => β (b ∘ Fin.castAdd M) && β' (b ∘ Fin.natAdd N), ?_⟩
    ext s
    simp [Function.comp_def]
  | univ => exact ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

private theorem polyOver_definable {k : ℕ} {D : Set (Fin (k + 1) → GammaU)}
    {I : Set (Fin 1 → GammaU)} (hD : GammaOrderLogic.GammaDefinable S_base D)
    (hI : GammaOrderLogic.GammaDefinable S_base I) :
    GammaOrderLogic.GammaDefinable S_base (polyOver D I) :=
  GammaRelationLogic.inter_definable_base S_base D _ hD
    (GammaRelationLogic.preimage_definable_base S_base I hI (fun _ : Fin 1 => Fin.last k))


open DiamondIntegral.Section2.GammaStable in
private theorem unary_definable_rational_cuts {X : Set (Fin 1 → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    ∃ pts : Finset ℚ, ∀ s s' : GammaU,
      (∀ q ∈ pts, (s < ratVal q ↔ s' < ratVal q) ∧ (s = ratVal q ↔ s' = ratVal q)) →
        ((fun _ : Fin 1 => s) ∈ X ↔ (fun _ : Fin 1 => s') ∈ X) := by
  have h := halfspaceBoolean_of_definable_S hX
  clear hX
  induction h with
  | halfspace a δ hδ =>
    obtain ⟨q, rfl⟩ := DiamondIntegral.Section8.PuiseuxValues.substructureValues_rational ambient δ hδ
    let c : ℚ := a 0
    refine ⟨{q / c}, fun s s' hss => ?_⟩
    have hcut := hss (q / c) (Finset.mem_singleton_self _)
    have hcomp : ∀ x : GammaU, x ^ a 0 ≤ ratVal q ↔ c • ι x ≤ q • ι tVal := fun x => by
      rw [← ι_le_iff, ι_zpow_rat, ι_qpow]
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_one, hcomp]
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have he : c • ι (ratVal (q / c)) = q • ι tVal := by
        rw [ι_qpow, smul_smul, show c * (q / c) = q by field_simp [ne_of_lt hc] ]
      have he' (x : GammaU) : c • ι x ≤ q • ι tVal ↔ ¬ x < ratVal (q / c) := by
        rw [← he]
        exact (smul_le_smul_iff_of_neg_left (b₁ := ι x) (b₂ := ι (ratVal (q / c))) hc).trans (ι_le_iff.trans (not_lt (a := x) (b := ratVal (q / c))).symm)
      simpa only [he'] using not_congr hcut.1
    · simp [hc]
    · have he : c • ι (ratVal (q / c)) = q • ι tVal := by
        rw [ι_qpow, smul_smul, show c * (q / c) = q by field_simp [ne_of_gt hc] ]
      have he' (x : GammaU) : c • ι x ≤ q • ι tVal ↔ x < ratVal (q / c) ∨ x = ratVal (q / c) := by
        rw [← he]
        exact (smul_le_smul_iff_of_pos_left (b₁ := ι x) (b₂ := ι (ratVal (q / c))) hc).trans (ι_le_iff.trans (le_iff_lt_or_eq (a := x) (b := ratVal (q / c))))
      simpa only [he'] using or_congr hcut.1 hcut.2
  | compl _ ih =>
    obtain ⟨pts, hp⟩ := ih
    exact ⟨pts, fun s s' hss => not_congr (hp s s' hss)⟩
  | inter _ _ ih ih' =>
    obtain ⟨pts, hp⟩ := ih
    obtain ⟨pts', hp'⟩ := ih'
    exact ⟨pts ∪ pts', fun s s' hss => and_congr
      (hp s s' fun q hq => hss q (Finset.mem_union_left _ hq))
      (hp' s s' fun q hq => hss q (Finset.mem_union_right _ hq))⟩
  | univ => exact ⟨∅, fun _ _ _ => Iff.rfl⟩

private theorem piecewiseConstantChi_of_definable {N : ℕ} (k : Fin N → ℕ)
    (D : ∀ ν, Set (Fin (k ν + 1) → GammaU))
    (hD : ∀ ν, GammaOrderLogic.GammaDefinable S_base (D ν)) :
    PiecewiseConstantChi k D := by
  let F (ν : Fin N) := polyPrefixIntegral (D ν) (hD ν)
  choose pts hpts using fun (ν : Fin N) (m : ℤ) => unary_definable_rational_cuts ((F ν).property.2 m)
  let J (ν : Fin N) := (F ν).property.1.toFinset
  refine ⟨Finset.univ.biUnion (fun ν => (J ν).biUnion (pts ν)), fun ν s s' hss => ?_⟩
  let u : Fin 1 → GammaU := fun _ => s
  let u' : Fin 1 → GammaU := fun _ => s'
  let m := (F ν).val u
  have hm : m ∈ J ν := (F ν).property.1.mem_toFinset.mpr ⟨u, rfl⟩
  have he : (F ν).val u' = m := (hpts ν m s s' fun q hq =>
    hss q (Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, hm, hq⟩⟩)).mp rfl
  have hr (x : GammaU) : Set.range (fun _ : Fin 1 => x) = {x} := Set.range_const
  rw [← hr s, ← hr s']
  exact ((polyPrefixIntegral_eval (D ν) (hD ν) u).symm.trans he.symm).trans
    (polyPrefixIntegral_eval (D ν) (hD ν) u')

private theorem monomial_snocGraph_definable {k : ℕ} {B : Set (Fin k → GammaU)}
    (hB : GammaOrderLogic.GammaDefinable S_base B) (c : Fin k → ℤ) :
    GammaOrderLogic.GammaDefinable S_base
      {p : Fin (k + 1) → GammaU | Fin.init p ∈ B ∧ p (Fin.last k) = monomial (Fin.init p) c} :=
  GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.preimage_definable_base S_base B hB Fin.castSucc)
    (GammaDefinableMaps.equal_maps_definable S_base _ _
      (GammaDefinableMaps.projection_definable S_base (Fin.last k))
      (GammaDefinableMaps.reindex_definable S_base _ (monomial_map_definable S_base c) Fin.castSucc))

private theorem chiOf_snocGraph {k : ℕ} {B : Set (Fin k → GammaU)}
    (hB : GammaOrderLogic.GammaDefinable S_base B) (c : Fin k → ℤ) :
    chiOf S_base {p : Fin (k + 1) → GammaU | Fin.init p ∈ B ∧ p (Fin.last k) = monomial (Fin.init p) c} =
      chiOf S_base B := by
  let T (x : Fin k → GammaU) : Fin (k + 1) → GammaU := Fin.snoc x (monomial x c)
  have hTinj : Function.Injective T := fun x y h => by
    simpa [T] using congrArg Fin.init h
  have himg : T '' B =
      {p : Fin (k + 1) → GammaU | Fin.init p ∈ B ∧ p (Fin.last k) = monomial (Fin.init p) c} := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [T] using hx
    · rintro ⟨hp, hlast⟩
      refine ⟨Fin.init p, hp, ?_⟩
      change Fin.snoc (Fin.init p) (monomial (Fin.init p) c) = p
      rw [← hlast]
      exact Fin.snoc_init_self p
  have hT : IsRationalAffineMap S_context T := by
    refine ⟨Fin.snoc (fun j i : Fin k => if i = j then (1 : ℚ) else 0) (fun i => (c i : ℚ)),
      fun _ => 1, fun _ => GammaGroupNames.one_definable_base S_base, ?_⟩
    intro x j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [T, Fin.snoc_last, ι_one, add_zero, AllExponent.Section3.monomial, ι_prod, ι_zpow_rat]
    · simp [T, ι_one]
  have hG := monomial_snocGraph_definable hB c
  rw [chiOf_S _ hG, chiOf_S _ hB]
  have hIm : GammaOrderLogic.GammaDefinable S_base (T '' B) := himg ▸ hG
  simpa only [himg] using chi_b_rat_affine_inj S_context B hB T hT hTinj hIm

private theorem relOpenRatPolyhedron_definable {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : AllExponent.Section3.IsRelOpenRatPolyhedron D) :
    GammaOrderLogic.GammaDefinable S_base D := by
  obtain ⟨_, E, I, rfl⟩ := hD
  have hset : {s : Fin k → GammaU |
      (∀ a ∈ E, monomial s a.1 = ratVal a.2) ∧ ∀ c ∈ I, ratVal c.2 < monomial s c.1} =
      (⋂ a : E, {s | monomial s a.val.1 = ratVal a.val.2}) ∩
      (⋂ c : I, {s | ratVal c.val.2 < monomial s c.val.1}) := by
    ext s
    simp
  rw [hset]
  refine GammaRelationLogic.inter_definable_base S_base _ _ ?_ ?_
  · refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun a => ?_
    exact GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base a.val.1)
      (GammaDefinableMaps.constant_definable S_base (ratVal a.val.2)
        ((ratVal_definable_S a.val.2).mono subset_rfl (Set.empty_subset _)))
  · refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun c => ?_
    exact GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base (ratVal c.val.2)
        ((ratVal_definable_S c.val.2).mono subset_rfl (Set.empty_subset _)))
      (monomial_map_definable S_base c.val.1)

private theorem monomial_valueRestrict_definable {k : ℕ} {B : Set (Fin k → GammaU)}
    {I : Set (Fin 1 → GammaU)} (hB : GammaOrderLogic.GammaDefinable S_base B)
    (hI : GammaOrderLogic.GammaDefinable S_base I) (c : Fin k → ℤ) :
    GammaOrderLogic.GammaDefinable S_base {x | x ∈ B ∧ (fun _ : Fin 1 => monomial x c) ∈ I} := by
  let D : Set (Fin (k + 1) → GammaU) :=
    {p | Fin.init p ∈ B ∧ p (Fin.last k) = monomial (Fin.init p) c}
  have hG := polyOver_definable (monomial_snocGraph_definable hB c) hI
  have hproj : GammaOrderLogic.GammaDefinable S_base (Fin.init '' polyOver D I) :=
    GammaQuantifierLogic.image_definable_base S_base _ hG Fin.castSucc (Fin.castSucc_injective k)
  convert hproj using 1
  ext x
  constructor
  · rintro ⟨hx, hIx⟩
    exact ⟨Fin.snoc x (monomial x c), by simp [D, polyOver, hx, hIx], Fin.init_snoc _ _⟩
  · rintro ⟨p, ⟨⟨hp, he⟩, hIp⟩, rfl⟩
    exact ⟨hp, he ▸ hIp⟩


private theorem valueCharts_volume {n e : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ValueChart e), ∀
      (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
      (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)),
      (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
      ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
        (d : Fin N → ℕ) (X : ∀ i, RVObjectOver S_base (d i)),
        (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
        (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
          (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
          (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
        VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, d, U, label, hlabel, hvol⟩ := valueLifts_volume A ρ hρ
  choose L P hP using fun i => chart_partition (U i) (label i) (hlabel i)
    (fun h => rationalPolyhedral_of_definable_S (relOpenRatPolyhedron_definable h))
  let J := Σ i : Fin N, Fin (L i)
  let b : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => P (b j).1 (b j).2, ?_⟩
  intro T D hD
  let cut (i : Fin N) := (rvLabelToS (label i)).preimage T
  have hcut (i : Fin N) (x : Fin (U i).arity → RV0U) :
      x ∈ (cut i).carrier ↔ ∃ u : (U i).domain, u.val = x ∧ (label i u).val ∈ T.carrier := by
    constructor
    · rintro ⟨u, hu, ht⟩
      exact ⟨⟨u.val, u.property⟩, hu, (rvLabelToS_val (label i) u) ▸ ht⟩
    · rintro ⟨u, hu, ht⟩
      exact ⟨⟨u.val, u.property⟩, hu, (rvLabelToS_val (label i) ⟨u.val, u.property⟩).symm ▸ ht⟩
  choose V X hb hc hsum using fun i =>
    hP i T (cut i) ((rvLabelToS (label i)).preimage_subset T) (hcut i)
  refine ⟨fun j => V (b j).1 (b j).2, fun j => d (b j).1, fun j => X (b j).1 (b j).2,
    fun j => hb (b j).1 (b j).2, fun j => hc (b j).1 (b j).2, ?_⟩
  calc
    VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (valueLiftCut (U i) (label i) T))) :=
      hvol T D hD
    _ = ∑ i, ∑ j, ThetaEquiv (Eb S_context (rvModPClass (X i j))) :=
      Finset.sum_congr rfl (fun i _ => hsum i)
    _ = ∑ j : J, ThetaEquiv (Eb S_context (rvModPClass (X j.1 j.2))) := by
      rw [Fintype.sum_sigma]
    _ = _ := (b.sum_comp (fun j => ThetaEquiv (Eb S_context (rvModPClass (X j.1 j.2))))).symm

private theorem mem_rvValueTarget_univ (B : Base (M := 𝕌)) {n : ℕ} (r : Fin n → RV0U) :
    r ∈ (rvValueTarget B Set.univ (GammaIntegerFamilies.univ_definable_base B n)).carrier ↔
      ∀ i, r i ≠ 0 := by
  rw [mem_rvValueTarget]
  constructor
  · rintro ⟨s, -, he⟩ i hi
    apply (s i).property
    rw [he i, hi, Values.infinity_eq_zero]
    exact RVOperations.vrv_zero
  · intro h
    exact ⟨fun i => vrv (Units.mk0 (r i) (h i)), Set.mem_univ _, fun _ => rfl⟩

private def milnorLabels {n : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (H φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) 2)) :=
  gammaGroundRVAppendTargets.comp
    (((rvOfVFMap S0_base 1).comp H).pair ((rvOfVFMap S0_base 1).comp φ))

private theorem milnorLabels_val {n : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (H φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (a : A) :
    (milnorLabels A H φ a).val 0 = Section2.rv 𝕌 ((H a).val 0) ∧
      (milnorLabels A H φ a).val 1 = Section2.rv 𝕌 ((φ a).val 0) := by
  constructor
  · change Fin.append (Section2.tupleRV 𝕌 (H a).val) (Section2.tupleRV 𝕌 (φ a).val)
      (Fin.castAdd 1 (0 : Fin 1)) = _
    exact Fin.append_left _ _ _
  · change Fin.append (Section2.tupleRV 𝕌 (H a).val) (Section2.tupleRV 𝕌 (φ a).val)
      (Fin.natAdd 1 (0 : Fin 1)) = _
    exact Fin.append_right _ _ _

private theorem milnorChart_value_t {P : ValueChart 2} {x : Fin (P.m + P.k) → RVU}
    (hz : P.zPart x ∈ P.Z.carrier) (ht : (P.coord 0 x).val = Section2.rv 𝕌 tElem) :
    monomial (fun i => vrv (P.uPart x i)) (P.a 0) = ratVal 1 := by
  rw [← P.coord_value 0 x hz]
  apply Subtype.ext
  change Values.vrv (P.coord 0 x).val = (ratVal 1).val
  rw [ht, ratVal_one]
  rfl

private def milnorChartBase (P : ValueChart 2) : Set (Fin P.k → GammaU) :=
  {s | s ∈ P.D ∧ monomial s (P.a 0) = ratVal 1}

private theorem milnorChartBase_definable (P : ValueChart 2) :
    GammaOrderLogic.GammaDefinable S_base (milnorChartBase P) :=
  GammaRelationLogic.inter_definable_base S_base _ _ (rationalPolyhedral_definable_S P.D_poly)
    (GammaDefinableMaps.equal_maps_definable S_base _ _ (monomial_map_definable S_base (P.a 0))
      (GammaDefinableMaps.constant_definable S_base (ratVal 1)
        ((ratVal_definable_S 1).mono subset_rfl (Set.empty_subset _))))

private def milnorChartDomain (P : ValueChart 2) (I : Set (Fin 1 → GammaU)) :
    Set (Fin P.k → GammaU) :=
  {s | s ∈ milnorChartBase P ∧ (fun _ : Fin 1 => monomial s (P.a 1)) ∈ I}

private theorem milnorChartDomain_eq (P : ValueChart 2)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    {x | P.zPart x ∈ P.Z.carrier ∧ (fun j => vrv (P.uPart x j)) ∈ P.D ∧
      (fun j => (P.coord j x : RV0U)) ∈ (milnorValueTarget I hI).carrier} =
    {x | x ∘ Fin.castAdd P.k ∈ P.Z.carrier ∧ x ∘ Fin.natAdd P.m ∈ sharp (milnorChartDomain P I) ∧
      (monomial x (Fin.append (P.α 0) (P.a 0))).val = Section2.rv 𝕌 tElem} := by
  ext x
  change (P.zPart x ∈ P.Z.carrier ∧ (fun j => vrv (P.uPart x j)) ∈ P.D ∧ _) ↔
    (P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp (milnorChartDomain P I) ∧ _)
  rw [mem_milnorValueTarget, monomial_append_value]
  change (P.zPart x ∈ P.Z.carrier ∧ (fun j => vrv (P.uPart x j)) ∈ P.D ∧
    (P.coord 0 x).val = Section2.rv 𝕌 tElem ∧ ∃ s ∈ I, (s 0).val = Values.vrv (P.coord 1 x).val) ↔
    (P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp (milnorChartDomain P I) ∧
      (P.coord 0 x).val = Section2.rv 𝕌 tElem)
  constructor
  · rintro ⟨hz, hd, ht, s, hs, he⟩
    have hσ : (fun _ : Fin 1 => monomial (fun j => vrv (P.uPart x j)) (P.a 1)) = s := by
      funext i
      rw [Subsingleton.elim i 0, ← P.coord_value 1 x hz]
      exact Subtype.ext he.symm
    refine ⟨hz, ⟨⟨hd, milnorChart_value_t hz ht⟩, hσ.symm ▸ hs⟩, ht⟩
  · rintro ⟨hz, ⟨⟨hd, -⟩, hi⟩, ht⟩
    refine ⟨hz, hd, ht, _, hi, ?_⟩
    exact congrArg Subtype.val (P.coord_value 1 x hz).symm

private theorem milnorChart_eval (P : ValueChart 2) :
    ∃ C : KMuHatVar, ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I)
      (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))),
      V.carrier = {x | P.zPart x ∈ P.Z.carrier ∧ (fun j => vrv (P.uPart x j)) ∈ P.D ∧
        (fun j => (P.coord j x : RV0U)) ∈ (milnorValueTarget I hI).carrier} →
      ∀ {d : ℕ} (X : RVObjectOver S_base d), GammaGroundBijection X.domain V →
        ThetaEquiv (Eb S_context (rvModPClass X)) = chiOf S_base (milnorChartDomain P I) • C := by
  have hC : ∃ C : KMuHatVar, ∀ I,
      IsRationalPolyhedralSet (milnorChartDomain P I) →
      (milnorChartDomain P I).Nonempty →
      ∀ (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))),
      V.carrier = {x | x ∘ Fin.castAdd P.k ∈ P.Z.carrier ∧
        x ∘ Fin.natAdd P.m ∈ sharp (milnorChartDomain P I) ∧
        (monomial x (Fin.append (P.α 0) (P.a 0))).val = Section2.rv 𝕌 tElem} →
      ∀ {d : ℕ} (X : RVObjectOver S_base d), GammaGroundBijection X.domain V →
        ThetaEquiv (Eb S_context (rvModPClass X)) = chiOf S_base (milnorChartDomain P I) • C := by
    by_cases hne : (milnorChartBase P).Nonempty
    · obtain ⟨C, hC⟩ := milnor_piece_eval P.Z P.Z_subset (P.α 0) (P.a 0) (milnorChartBase P)
        (rationalPolyhedral_of_definable_S (milnorChartBase_definable P)) hne (fun _ hs => hs.2)
      exact ⟨C, fun I hI hE => hC (milnorChartDomain P I) hI hE (fun _ hs => hs.1)⟩
    · exact ⟨0, fun _ _ ⟨s, hs⟩ => (hne ⟨s, hs.1⟩).elim⟩
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, ?_⟩
  intro I hI V hV d X eX
  have hV' := hV.trans (milnorChartDomain_eq P I hI)
  by_cases he : (milnorChartDomain P I).Nonempty
  · refine hC I (rationalPolyhedral_of_definable_S ?_) he V hV' X eX
    exact monomial_valueRestrict_definable (milnorChartBase_definable P)
      (rationalPolyhedral_definable_S hI) (P.a 1)
  · have hE := Set.not_nonempty_iff_eq_empty.mp he
    have hX : X.domain.carrier = ∅ := by
      ext x
      refine ⟨fun hx => ?_, False.elim⟩
      let v : V := eX.map ⟨x, hx⟩
      have hv := (Set.ext_iff.mp hV' v.val).mp v.property
      exact he ⟨_, hv.2.1⟩
    rw [hE, chiOf_empty, zero_smul, rvModPClass, AllExponent.Section2.rvClass,
      gammaGroundRVSemiringClass_of_empty X hX, map_zero, map_zero, map_zero, map_zero]

private theorem milnorChart_polyOver {P : ValueChart 2}
    (I : Set (Fin 1 → GammaU)) :
    polyOver {p : Fin (P.k + 1) → GammaU | Fin.init p ∈ milnorChartBase P ∧ p (Fin.last P.k) = monomial (Fin.init p) (P.a 1)} I =
      {p : Fin (P.k + 1) → GammaU | Fin.init p ∈ milnorChartDomain P I ∧
        p (Fin.last P.k) = monomial (Fin.init p) (P.a 1)} := by
  ext p
  constructor
  · rintro ⟨⟨h, he⟩, hi⟩
    exact ⟨⟨h, he ▸ hi⟩, he⟩
  · rintro ⟨⟨h, hi⟩, he⟩
    exact ⟨⟨h, he⟩, he.symm ▸ hi⟩

/-- **Lemma 4.5 (a), (b) (integration over a value coordinate).** Let `A ⊆ VF^n`, `H : A → VF`
and `φ : A → VF^×` be definable over `𝕊₀`. Then there are finitely many classes `E_ν ∈ K^μ̂ Var_ℂ`
and, for each `ν`, a definable family `(D_{ν,s})_{s ∈ Γ}` of rational polyhedra (with total space
`𝒟_ν`) such that

* (a) for every rational polyhedral set `I ⊆ Γ`,
  `𝒮_H([A ∩ {v(φ) ∈ I}]) = ∑_ν χ_b{(s', s) : s ∈ I, s' ∈ D_{ν,s}} E_ν`
  and `𝒮_H([A ∩ {v(φ) ∈ I}]) = ∫_I ∑_ν χ_b(D_{ν,s}) E_ν dχ_b(s)`;
* (b) there is a finite set `W ⊆ ℚ` such that all the numbers `χ_b(D_{ν,s})` are constant on each
  open interval of `Γ` between consecutive points of `{−∞} ∪ W ∪ {∞}`. -/
theorem lemma_4_5_ab {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (H : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hφ : ∀ x, (φ x).val 0 ≠ 0) :
    ∃ (N : ℕ) (E : Fin N → KMuHatVar) (k : Fin N → ℕ) (𝒟 : ∀ ν, Set (Fin (k ν + 1) → GammaU)),
      (∀ ν, IsRationalPolyhedralSet (𝒟 ν)) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
        milnorOp (mixedToS (valueRestrict A φ I hI))
            ((vfMapToS H).restrict (valueRestrict_subset A φ I hI)) =
          ∑ ν, chiOf S_base (polyOver (𝒟 ν) I) • E ν) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
        milnorOp (mixedToS (valueRestrict A φ I hI))
            ((vfMapToS H).restrict (valueRestrict_subset A φ I hI)) =
          ∑ ν, intChi S_base (polyFibreChi (𝒟 ν) I) • E ν) ∧
      PiecewiseConstantChi k 𝒟 := by
  let L := milnorLabels A H φ
  let W := rvValueTarget S0_base (Set.univ : Set (Fin 2 → GammaU))
    (GammaIntegerFamilies.univ_definable_base S0_base 2)
  let A₀ := L.preimage W
  have hA₀ : A₀.carrier ⊆ A.carrier := L.preimage_subset W
  let ρ := L.restrict hA₀
  have hρ : ∀ a i, (ρ a).val i ≠ 0 := by
    intro a
    obtain ⟨a', he, ht⟩ := a.property
    have he' : (⟨a.val, hA₀ a.property⟩ : A) = a' := Subtype.ext he.symm
    change ∀ i, (L ⟨a.val, hA₀ a.property⟩).val i ≠ 0
    rw [he']
    exact (mem_rvValueTarget_univ S0_base _).mp ht
  obtain ⟨N, P, hP⟩ := valueCharts_volume A₀ ρ hρ
  choose C hC using fun i => milnorChart_eval (P i)
  let k (i : Fin N) := (P i).k
  let G (i : Fin N) : Set (Fin (k i + 1) → GammaU) :=
    {p | Fin.init p ∈ milnorChartBase (P i) ∧ p (Fin.last (k i)) = monomial (Fin.init p) ((P i).a 1)}
  have hG (i : Fin N) : GammaOrderLogic.GammaDefinable S_base (G i) :=
    monomial_snocGraph_definable (milnorChartBase_definable (P i)) ((P i).a 1)
  have hfirst (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
      milnorOp (mixedToS (valueRestrict A φ I hI))
          ((vfMapToS H).restrict (valueRestrict_subset A φ I hI)) =
        ∑ i, chiOf S_base (polyOver (G i) I) • C i := by
    let D := milnorSlice (mixedToS (valueRestrict A φ I hI))
      ((vfMapToS H).restrict (valueRestrict_subset A φ I hI))
    let T := milnorValueTarget I hI
    have hD (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
        x ∈ D.carrier ↔ ∃ a : A₀, a.val = x ∧ (ρ a).val ∈ T.carrier := by
      constructor
      · rintro ⟨p, hp, htp⟩
        obtain ⟨a, ha, s, hs, hv⟩ := p.property
        have he : (⟨p.val, valueRestrict_subset A φ I hI p.property⟩ : A) = a := Subtype.ext ha.symm
        change Section2.rv 𝕌 ((H ⟨p.val, valueRestrict_subset A φ I hI p.property⟩).val 0) =
          Section2.rv 𝕌 tElem at htp
        rw [he] at htp
        obtain ⟨hL0, hL1⟩ := milnorLabels_val A H φ a
        have ht_ne : Section2.rv 𝕌 tElem ≠ 0 := by
          intro ht
          apply tVal.property
          change Values.vrv (Section2.rv 𝕌 tElem) = _
          rw [ht, Values.infinity_eq_zero]
          exact RVOperations.vrv_zero
        have hne : ∀ i, (L a).val i ≠ 0 := by
          intro i
          fin_cases i
          · change (milnorLabels A H φ a).val 0 ≠ 0
            rw [hL0, htp]
            exact ht_ne
          · change (milnorLabels A H φ a).val 1 ≠ 0
            rw [hL1]
            intro h
            apply hφ a
            exact (Section2.rv_eq_zero_iff _).mp (h.trans (Subtype.ext RVOperations.zero_val))
        have ha₀ : a.val ∈ A₀.carrier := ⟨a, rfl, (mem_rvValueTarget_univ S0_base _).mpr hne⟩
        let b : A₀ := ⟨a.val, ha₀⟩
        refine ⟨b, ha.trans hp, ?_⟩
        apply (mem_milnorValueTarget I hI _).mpr
        change ((milnorLabels A H φ a).val 0 = Section2.rv 𝕌 tElem) ∧
          ∃ s ∈ I, (s 0).val = Values.vrv ((milnorLabels A H φ a).val 1)
        rw [hL0, hL1]
        exact ⟨htp, s, hs, hv⟩
      · rintro ⟨a, rfl, ha⟩
        let b : A := ⟨a.val, hA₀ a.property⟩
        have hlabel := (mem_milnorValueTarget I hI _).mp ha
        change ((milnorLabels A H φ b).val 0 = Section2.rv 𝕌 tElem) ∧
          ∃ s ∈ I, (s 0).val = Values.vrv ((milnorLabels A H φ b).val 1) at hlabel
        rw [(milnorLabels_val A H φ b).1, (milnorLabels_val A H φ b).2] at hlabel
        obtain ⟨ht, s, hs, hv⟩ := hlabel
        let p : mixedToS (valueRestrict A φ I hI) := ⟨a.val, ⟨b, rfl, s, hs, hv⟩⟩
        exact ⟨p, rfl, ht⟩
    obtain ⟨V, d, X, hbij, hV, hvol⟩ := hP T D hD
    change VolObj (vfSetObject D) = _
    rw [hvol]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨ei⟩ := hbij i
    rw [hC i I hI (V i) (hV i) (X i) ei]
    rw [show polyOver (G i) I = _ from milnorChart_polyOver (P := P i) I]
    have hcut : GammaOrderLogic.GammaDefinable S_base (milnorChartDomain (P i) I) :=
      monomial_valueRestrict_definable (milnorChartBase_definable (P i))
        (rationalPolyhedral_definable_S hI) ((P i).a 1)
    exact congrArg (fun z : ℤ => z • C i) (chiOf_snocGraph hcut ((P i).a 1)).symm
  refine ⟨N, C, k, G, fun i => rationalPolyhedral_of_definable_S (hG i), hfirst, ?_,
    piecewiseConstantChi_of_definable k G hG⟩
  intro I hI
  rw [hfirst I hI]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chiOf_polyOver_eq_intChi (G i) I (polyOver_definable (hG i) (rationalPolyhedral_definable_S hI))]

private theorem mem_rvValueTarget_units (B : Base (M := 𝕌)) {n : ℕ}
    (I : Set (Fin n → GammaU)) (hI : GammaOrderLogic.GammaDefinable B I)
    (y : Fin n → RVU) :
    (fun j => (y j : RV0U)) ∈ (rvValueTarget B I hI).carrier ↔
      (fun j => vrv (y j)) ∈ I := by
  rw [mem_rvValueTarget]
  constructor
  · rintro ⟨s, hs, he⟩
    have h : s = fun j => vrv (y j) := funext fun j => Subtype.ext (he j)
    exact h ▸ hs
  · intro hy
    exact ⟨_, hy, fun _ => rfl⟩

/-- **Lemma 4.5 (c).** With other classes `E_ν` and families `D_{ν,s}`, (a) and (b) hold for
`Vol(A ∩ {v(φ) ∈ I})` in place of `𝒮_H([A ∩ {v(φ) ∈ I}])`. -/
theorem lemma_4_5_c {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hφ : ∀ x, (φ x).val 0 ≠ 0) :
    ∃ (N : ℕ) (E : Fin N → KMuHatVar) (k : Fin N → ℕ) (𝒟 : ∀ ν, Set (Fin (k ν + 1) → GammaU)),
      (∀ ν, IsRationalPolyhedralSet (𝒟 ν)) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
        VolObj (vfSetObject (mixedToS (valueRestrict A φ I hI))) =
          ∑ ν, chiOf S_base (polyOver (𝒟 ν) I) • E ν) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
        VolObj (vfSetObject (mixedToS (valueRestrict A φ I hI))) =
          ∑ ν, intChi S_base (polyFibreChi (𝒟 ν) I) • E ν) ∧
      PiecewiseConstantChi k 𝒟 := by
  let ρ := (rvOfVFMap S0_base 1).comp φ
  have hρ (a : A) (j : Fin 1) : (ρ a).val j ≠ 0 := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    intro h
    apply hφ a
    apply (DiamondIntegral.Section2.rv_eq_zero_iff ((φ a).val 0)).mp
    exact h.trans (Subtype.ext RVOperations.zero_val)
  obtain ⟨N, P, hcharts⟩ := valueCharts_volume A ρ hρ
  let k (i : Fin N) := (P i).k
  let E (i : Fin N) := valueVolumeCoefficient (P i).Z (P i).k
  let 𝒟 (i : Fin N) : Set (Fin (k i + 1) → GammaU) :=
    {p | Fin.init p ∈ (P i).D ∧ p (Fin.last (k i)) = monomial (Fin.init p) ((P i).a 0)}
  have hD (i : Fin N) : GammaOrderLogic.GammaDefinable S_base (𝒟 i) :=
    monomial_snocGraph_definable (rationalPolyhedral_definable_S (P i).D_poly) ((P i).a 0)
  have htotal (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
      VolObj (vfSetObject (mixedToS (valueRestrict A φ I hI))) =
        ∑ i, chiOf S_base (polyOver (𝒟 i) I) • E i := by
    let Idef := rationalPolyhedral_definable_S hI
    let T := rvValueTarget S_base I Idef
    have hmem (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
        x ∈ (mixedToS (valueRestrict A φ I hI)).carrier ↔
          ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier := by
      change (∃ a : A, a.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0)) ↔
        ∃ a : A, a.val = x ∧ (fun j => Section2.rv 𝕌 ((φ a).val j)) ∈ T.carrier
      simp only [T, mem_rvValueTarget, Fin.forall_fin_one]
      rfl
    obtain ⟨V, d, X, hbij, hV, hVol⟩ := hcharts T (mixedToS (valueRestrict A φ I hI)) hmem
    rw [hVol]
    refine Finset.sum_congr rfl fun i _ => ?_
    let B : Set (Fin (k i) → GammaU) :=
      {x | x ∈ (P i).D ∧ (fun _ : Fin 1 => monomial x ((P i).a 0)) ∈ I}
    have hB : GammaOrderLogic.GammaDefinable S_base B :=
      monomial_valueRestrict_definable (rationalPolyhedral_definable_S (P i).D_poly) Idef ((P i).a 0)
    have hcut : (V i).carrier =
        {x | (fun j => x (Fin.castAdd (P i).k j)) ∈ (P i).Z.carrier ∧
          (fun j => vrv (x (Fin.natAdd (P i).m j))) ∈ B} := by
      rw [hV i]
      ext x
      change ((P i).zPart x ∈ (P i).Z.carrier ∧
        (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
        (fun j => ((P i).coord j x : RV0U)) ∈ (rvValueTarget S_base I Idef).carrier) ↔
          (P i).zPart x ∈ (P i).Z.carrier ∧ (fun j => vrv ((P i).uPart x j)) ∈ B
      rw [mem_rvValueTarget_units]
      apply and_congr_right
      intro hz
      have he : (fun j => vrv ((P i).coord j x)) =
          fun _ : Fin 1 => monomial (fun j => vrv ((P i).uPart x j)) ((P i).a 0) := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact (P i).coord_value 0 x hz
      rw [he]
      rfl
    have hgraph : polyOver (𝒟 i) I =
        {p : Fin (k i + 1) → GammaU |
          Fin.init p ∈ B ∧ p (Fin.last (k i)) = monomial (Fin.init p) ((P i).a 0)} := by
      ext p
      change ((Fin.init p ∈ (P i).D ∧ p (Fin.last (k i)) = monomial (Fin.init p) ((P i).a 0)) ∧
        (fun _ : Fin 1 => p (Fin.last (k i))) ∈ I) ↔ _
      constructor
      · rintro ⟨⟨hp, hlast⟩, hI⟩
        exact ⟨⟨hp, hlast ▸ hI⟩, hlast⟩
      · rintro ⟨⟨hp, hI⟩, hlast⟩
        exact ⟨⟨hp, hlast⟩, hlast.symm ▸ hI⟩
    rw [hgraph, chiOf_snocGraph hB]
    exact valueChartVolume (P i).Z B hB (V i) hcut (X i) (Classical.choice (hbij i))
  refine ⟨N, E, k, 𝒟, fun i => rationalPolyhedral_of_definable_S (hD i), htotal, ?_,
    piecewiseConstantChi_of_definable k 𝒟 hD⟩
  intro I hI
  rw [htotal I hI]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : ℤ => z • E i)
      (chiOf_polyOver_eq_intChi (𝒟 i) I (polyOver_definable (hD i) (rationalPolyhedral_definable_S hI)))

end AllExponent.Section4
