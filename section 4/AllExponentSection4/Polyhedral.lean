import AllExponentSection4.Basic

/-! # Section 4.1: polyhedral Fubini (Lemma 4.1)

For a rational polyhedral set `D ⊆ Γ^n` and a piecewise rational affine map `φ : D → Γ^m` with
finitely many pieces:

* (a) `s ↦ χ_b(φ⁻¹(s))` is a constructible function (`lemma_4_1_a`): it has finitely many values,
  and its level sets are definable over `𝕊`; here `χ_b(φ⁻¹(s))` is computed over the base `𝕊`
  with the `Γ`-parameters `s` adjoined, over which the fiber is definable;
* (b) `χ_b(D) = ∫_{Γ^m} χ_b(φ⁻¹(s)) dχ_b(s)` (`lemma_4_1_b`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section4

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2

/-- The function `s ↦ χ_b(φ⁻¹(s))` on `Γ^m`, the Euler characteristic of the fiber being computed
over `𝕊` with the parameters `s` adjoined. -/
def chiFibreFun {n m : ℕ} (D : Set (Fin n → GammaU)) (φ : (Fin n → GammaU) → (Fin m → GammaU)) :
    (Fin m → GammaU) → ℤ :=
  fun s => chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) (fibreSet D φ s)

private theorem ratVal_closure_S (q : ℚ) :
    GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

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

private theorem gammaLinComb_map_definable (B : Base (M := 𝕌)) {n : ℕ} (L : Fin n → ℚ) :
    GammaDefinableMaps.MapDefinable B
      (fun x : Fin n → GammaU =>
        ∏ k : Fin n, DiamondIntegral.Section8.GammaCells.qpow (x k) (L k)) :=
  gammaProd_map_definable B Finset.univ _ fun k _ =>
    DiamondIntegral.Section8.GammaCells.qpow_map_definable B _
      (GammaDefinableMaps.projection_definable B k) (L k)

private theorem monomial_map_definable (B : Base (M := 𝕌)) {n : ℕ} (a : Fin n → ℤ) :
    GammaDefinableMaps.MapDefinable B
      (fun s : Fin n → GammaU => AllExponent.Section3.monomial s a) := by
  have h := gammaLinComb_map_definable B (fun i => (a i : ℚ))
  convert h using 1
  funext s
  simp only [AllExponent.Section3.monomial, DiamondIntegral.Section8.GammaCells.qpow_intCast]

private theorem ratHalfspace_definable {n : ℕ} (a : Fin n → ℤ) (q : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (ratHalfspace a q) := by
  have hset :
      ratHalfspace a q =
        ({s : Fin n → GammaU | ratVal q < AllExponent.Section3.monomial s a})ᶜ := by
    ext s
    simp [ratHalfspace]
  rw [hset]
  exact GammaRelationLogic.complement_definable_base S_base _
    (GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base (ratVal q) (ratVal_closure_S q))
      (monomial_map_definable S_base a))

private theorem rationalPolyhedralSet_definable {n : ℕ} {D : Set (Fin n → GammaU)}
    (hD : IsRationalPolyhedralSet D) :
    GammaOrderLogic.GammaDefinable S_base D := by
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
      rwa [heq]
  rw [hset]
  refine GammaQuantifierLogic.finite_iUnion_definable_base S_base _ fun σ => ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun i => ?_
  by_cases hσi : σ.val i = true
  · simp only [hσi, ↓reduceIte]
    exact ratHalfspace_definable (a i) (q i)
  · simp only [hσi]
    exact GammaRelationLogic.complement_definable_base S_base _ (ratHalfspace_definable (a i) (q i))

private theorem graphOn_piecewiseRationalAffine_definable {n m : ℕ}
    {D : Set (Fin n → GammaU)} (hD : IsRationalPolyhedralSet D)
    {φ : (Fin n → GammaU) → (Fin m → GammaU)} (hφ : IsPiecewiseRationalAffine D φ) :
    GammaOrderLogic.GammaDefinable S_base (GammaBijectiveRelations.graphOn D φ) := by
  obtain ⟨N, P, A, c, hP, hcov, haff⟩ := hφ
  let T : Fin N → (Fin n → GammaU) → (Fin m → GammaU) :=
    fun j x i =>
      (∏ l : Fin n, DiamondIntegral.Section8.GammaCells.qpow (x l) (A j i l)) * ratVal (c j i)
  have hT_eq : ∀ j, ∀ x ∈ D ∩ P j, φ x = T j x := by
    intro j x hx
    funext i
    apply DiamondIntegral.Section8.GammaCells.ι_injective
    rw [haff j x hx i]
    change ∑ l : Fin n, A j i l • DiamondIntegral.Section8.GammaCells.ι (x l) +
        DiamondIntegral.Section8.GammaCells.ι (ratVal (c j i)) =
      DiamondIntegral.Section8.GammaCells.ι
        ((∏ l : Fin n, DiamondIntegral.Section8.GammaCells.qpow (x l) (A j i l)) * ratVal (c j i))
    rw [DiamondIntegral.Section8.GammaCells.ι_mul, DiamondIntegral.Section8.GammaCells.ι_prod]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (DiamondIntegral.Section8.GammaCells.ι_qpow (x l) (A j i l)).symm
  have hG :
      GammaBijectiveRelations.graphOn D φ =
        ⋃ j : Fin N, GammaBijectiveRelations.graphOn (D ∩ P j) (T j) := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxD, hφx⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hxD)
      exact ⟨j, ⟨hxD, hj⟩, (hT_eq j _ ⟨hxD, hj⟩).symm.trans hφx⟩
    · rintro ⟨j, ⟨hxD, hj⟩, hTx⟩
      exact ⟨hxD, (hT_eq j _ ⟨hxD, hj⟩).trans hTx⟩
  rw [hG]
  refine GammaQuantifierLogic.finite_iUnion_definable_base S_base _ fun j => ?_
  have hDP : GammaOrderLogic.GammaDefinable S_base (D ∩ P j) :=
    GammaRelationLogic.inter_definable_base S_base D (P j)
      (rationalPolyhedralSet_definable hD) (rationalPolyhedralSet_definable (hP j))
  have hTdef : ∀ i : Fin m, GammaDefinableMaps.MapDefinable S_base (fun x => T j x i) := fun i =>
    GammaDefinableMaps.mul_definable S_base _ _
      (gammaLinComb_map_definable S_base (A j i))
      (GammaDefinableMaps.constant_definable S_base (ratVal (c j i)) (ratVal_closure_S (c j i)))
  have hpiece :
      GammaBijectiveRelations.graphOn (D ∩ P j) (T j) =
        {z : Fin (m + n) → GammaU | z ∘ FiniteTupleBlocks.headIndex m n ∈ D ∩ P j} ∩
          ⋂ i : Fin m,
            {z : Fin (m + n) → GammaU |
              T j (z ∘ FiniteTupleBlocks.headIndex m n) i =
                z (FiniteTupleBlocks.tailIndex m n i)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hpiece]
  refine GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.preimage_definable_base S_base (D ∩ P j) hDP
      (FiniteTupleBlocks.headIndex m n)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun i => ?_
  exact GammaDefinableMaps.equal_maps_definable S_base _ _
    (GammaDefinableMaps.reindex_definable S_base _ (hTdef i) (FiniteTupleBlocks.headIndex m n))
    (GammaDefinableMaps.projection_definable S_base (FiniteTupleBlocks.tailIndex m n i))

private theorem integratePrefix_graphOn_eq_chiFibreFun {n m : ℕ}
    (D : Set (Fin n → GammaU)) (φ : (Fin n → GammaU) → (Fin m → GammaU))
    (hG : GammaOrderLogic.GammaDefinable S_base (GammaBijectiveRelations.graphOn D φ)) :
    (GammaPrefixIntegration.integratePrefix S_context.model00 S_context.uncountable.le
      S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded m n
      (GammaIndicators.indicatorFamily S_base (GammaBijectiveRelations.graphOn D φ) hG)).val =
    chiFibreFun D φ := by
  funext s
  let B' := GammaBaseExtension.withGamma S_base (Set.range s)
  have hγ' : Cardinal.mk B'.gamma < ambient.G.κ :=
    GammaParameterExtension.finite_gamma_extension_small S_context.uncountable.le S_base
      S_context.small_gamma s
  have hfib_eq :
      {x : Fin n → GammaU |
          FiniteTupleBlocks.join m n x s ∈ GammaBijectiveRelations.graphOn D φ} =
        fibreSet D φ s := by
    ext x
    exact GammaBijectiveRelations.graphOn_join D φ x s
  have hfib : GammaOrderLogic.GammaDefinable B' (fibreSet D φ s) := by
    rw [← hfib_eq]
    exact GammaBlockSlices.slice_definable_base S_base m n
      (GammaBijectiveRelations.graphOn D φ) hG s
  rw [GammaPrefixIntegration.integratePrefix_fibre]
  unfold chiFibreFun chiOf
  rw [dite_eq_left ⟨hfib, S_context.small_real, hγ'⟩]
  congr 1
  apply Subtype.ext
  funext x
  change
    (if FiniteTupleBlocks.join m n x s ∈ GammaBijectiveRelations.graphOn D φ then (1 : ℤ) else 0) =
      if x ∈ fibreSet D φ s then (1 : ℤ) else 0
  rw [GammaBijectiveRelations.graphOn_join]
  rfl

/-- **Lemma 4.1 (a) (polyhedral Fubini).** Let `D ⊆ Γ^n` be a rational polyhedral set and
`φ : D → Γ^m` a piecewise rational affine map with finitely many pieces. Then `s ↦ χ_b(φ⁻¹(s))` is a
constructible function: it takes finitely many values, and its level sets are definable over `𝕊`. -/
theorem lemma_4_1_a {n m : ℕ} (D : Set (Fin n → GammaU)) (hD : IsRationalPolyhedralSet D)
    (φ : (Fin n → GammaU) → (Fin m → GammaU)) (hφ : IsPiecewiseRationalAffine D φ) :
    GammaFamilyIntegration.IntegerFamilyDefinable S_base (chiFibreFun D φ) := by
  have hG := graphOn_piecewiseRationalAffine_definable hD hφ
  rw [← integratePrefix_graphOn_eq_chiFibreFun D φ hG]
  exact (GammaPrefixIntegration.integratePrefix S_context.model00 S_context.uncountable.le
    S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded m n
    (GammaIndicators.indicatorFamily S_base (GammaBijectiveRelations.graphOn D φ) hG)).property

/-- **Lemma 4.1 (b) (polyhedral Fubini).** Under the hypotheses of Lemma 4.1,
`χ_b(D) = ∫_{Γ^m} χ_b(φ⁻¹(s)) dχ_b(s)`. -/
theorem lemma_4_1_b {n m : ℕ} (D : Set (Fin n → GammaU)) (hD : IsRationalPolyhedralSet D)
    (φ : (Fin n → GammaU) → (Fin m → GammaU)) (hφ : IsPiecewiseRationalAffine D φ) :
    chiOf S_base D = intChi S_base (chiFibreFun D φ) := by
  have hDdef : GammaOrderLogic.GammaDefinable S_base D := rationalPolyhedralSet_definable hD
  have hG : GammaOrderLogic.GammaDefinable S_base (GammaBijectiveRelations.graphOn D φ) :=
    graphOn_piecewiseRationalAffine_definable hD hφ
  let indG := GammaIndicators.indicatorFamily S_base (GammaBijectiveRelations.graphOn D φ) hG
  let F := GammaPrefixIntegration.integratePrefix S_context.model00 S_context.uncountable.le
    S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded m n indG
  have hFval : F.val = chiFibreFun D φ := integratePrefix_graphOn_eq_chiFibreFun D φ hG
  have hf : GammaFamilyIntegration.IntegerFamilyDefinable S_base (chiFibreFun D φ) :=
    hFval ▸ F.property
  unfold chiOf intChi
  rw [dite_eq_left ⟨hDdef, S_context.small_real, S_context.small_gamma⟩,
    dite_eq_left ⟨hf, S_context.small_real, S_context.small_gamma⟩]
  have hFsub : (⟨chiFibreFun D φ, hf⟩ : GammaIntegerFamilies.familySubgroup S_base m) = F :=
    Subtype.ext hFval.symm
  rw [hFsub]
  let G' : Set (Fin (n + m) → GammaU) :=
    {z | z ∘ FiniteTupleBlocks.blockSwap m n ∈ GammaBijectiveRelations.graphOn D φ}
  have hG' : GammaOrderLogic.GammaDefinable S_base G' :=
    GammaRelationLogic.preimage_definable_base S_base _ hG (FiniteTupleBlocks.blockSwap m n)
  have hjoin : ∀ (s : Fin m → GammaU) (x : Fin n → GammaU),
      FiniteTupleBlocks.join n m s x ∈ G' ↔ x ∈ D ∧ φ x = s := by
    intro s x
    change (FiniteTupleBlocks.join n m s x) ∘ FiniteTupleBlocks.blockSwap m n ∈
      GammaBijectiveRelations.graphOn D φ ↔ _
    rw [FiniteTupleBlocks.join_blockSwap, GammaBijectiveRelations.graphOn_join]
  have hflip :
      GammaCoordinatePullback.pullback S_base (FiniteTupleBlocks.blockSwap m n) indG =
        GammaIndicators.indicatorFamily S_base G' hG' := by
    apply Subtype.ext
    funext z
    rfl
  have huniq :
      GammaPrefixIntegration.integratePrefix S_context.model00 S_context.uncountable.le
        S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded n m
        (GammaIndicators.indicatorFamily S_base G' hG') =
      GammaIndicators.indicatorFamily S_base D hDdef :=
    GammaBijectiveRelations.prefix_indicator_unique S_context.model00 S_context.uncountable.le
      S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded n m
      G' hG' D hDdef
      (fun x hx s hs => hx ((hjoin s x).mp hs).1)
      (fun x hx => ⟨φ x, (hjoin (φ x) x).mpr ⟨hx, rfl⟩,
        fun s hs => ((hjoin s x).mp hs).2.symm⟩)
  have hfub := GammaBlockFubini.block_fubini S_context.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S_context.uncountable.le S_context.saturated S_base S_context.small_real S_context.small_gamma
    S_context.nontrivial_definable_gamma EulerKind.bounded m n indG
  rw [hflip, huniq] at hfub
  exact hfub.symm

end AllExponent.Section4
