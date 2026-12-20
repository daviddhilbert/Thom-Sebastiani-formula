import AllExponentSection7.AngularInputs
import AllExponentSection7.ConeCharts

/-! # Section 7: radial invariance (Lemma 7.3)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ`, a slope `q = p/r ∈ ℚ⁺` and `c ∈ ℂ^×`:

* **Lemma 7.3 (a)** (`lemma_7_3_a`): there are finitely many constructible sets `Z_ν` over `ℂ`
  (diagonal constructible objects with the trivial action), integers `k_ν ≥ 0` and relatively open
  rational cones `D_ν ⊆ Γ^{k_ν}` with positive linear functions `ℓ_ν` such that, for every rational
  polyhedral set `I ⊆ ℚ⁺`,
  `Vol({x : gf ≠ 0, rv(U(x)) = c, p v(g(x)) ∈ I}) = χ_b(I) D_q(c)`, where
  `D_q(c) = ∑_ν χ_b{t ∈ D_ν : ℓ_ν(t) = 1} [Z_ν(ℂ)] [𝔾_m]^{k_ν}`; in particular
  `Vol(Y^γ_q(c)) = D_q(c)` for every `γ ∈ ℚ⁺` (`lemma_7_3_a_gamma`), and `D_q(c)` lies in the image
  of `K Var_ℂ` (the classes with the trivial action).
* **Lemma 7.3 (b)** (`lemma_7_3_b`): `Ψ̈(B_{N,M}) = ∑_{c^d = −1} D_q(c)` for `q = N/M`,
  `d = gcd(N, M)`.

`I ⊆ ℚ⁺` is read as `I ⊆ Γ_{>0}` (`∀ s ∈ I, 1 < s 0`), as in Section 5. A linear function on
`Γ^k` is an integral vector `ℓ`, with value `monomial t ℓ = ℓ · t` (written multiplicatively). -/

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
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ### Value group, rational polyhedra, and radial invariance of `χ_b` -/

section RadialHelpers

open DiamondIntegral.Section8

private theorem ratVal_zero : ratVal 0 = 1 :=
  DiamondIntegral.Section8.Hm.qpow_zero' ambient

private theorem ratVal_le_iff {a b : ℚ} : ratVal a ≤ ratVal b ↔ a ≤ b :=
  DiamondIntegral.Section8.Hm.qpow_le_iff ambient

private theorem ratVal_lt_iff {a b : ℚ} : ratVal a < ratVal b ↔ a < b :=
  DiamondIntegral.Section8.Hm.qpow_lt_iff ambient

private theorem ratVal_inj {a b : ℚ} : ratVal a = ratVal b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm (ratVal_le_iff.mp h.le) (ratVal_le_iff.mp h.ge)
  · intro h
    rw [h]

private theorem one_lt_ratVal_iff {q : ℚ} : 1 < ratVal q ↔ 0 < q := by
  rw [← ratVal_zero, ratVal_lt_iff]

private theorem ratVal_closure_S (q : ℚ) :
    GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

private theorem ratVal_one_val : (ratVal 1).val = Values.vfValueHom tElem := by
  rw [ratVal_one]
  exact DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient

private theorem qpow_qpow (γ : GammaU) (a b : ℚ) :
    GammaCells.qpow (GammaCells.qpow γ a) b = GammaCells.qpow γ (b * a) := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_qpow, GammaCells.ι_qpow, GammaCells.ι_qpow, mul_smul]

private theorem qpow_one (γ : GammaU) : GammaCells.qpow γ 1 = γ := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_qpow, one_smul]

private theorem qpow_eq_one_iff (γ : GammaU) {r : ℚ} (hr : 0 < r) :
    GammaCells.qpow γ r = 1 ↔ γ = 1 := by
  rw [← GammaCells.ι_inj (γ := GammaCells.qpow γ r) (δ := 1),
    ← GammaCells.ι_inj (γ := γ) (δ := 1),
    GammaCells.ι_qpow, GammaCells.ι_one, smul_eq_zero]
  simp [hr.ne']

private theorem one_lt_qpow_iff (γ : GammaU) {r : ℚ} (hr : 0 < r) :
    1 < GammaCells.qpow γ r ↔ 1 < γ := by
  rw [← GammaCells.ι_lt_iff (γ := 1) (δ := GammaCells.qpow γ r),
    ← GammaCells.ι_lt_iff (γ := 1) (δ := γ),
    GammaCells.ι_qpow, GammaCells.ι_one]
  constructor
  · intro h
    have h' := smul_pos (inv_pos.mpr hr) h
    rwa [inv_smul_smul₀ hr.ne'] at h'
  · intro h
    exact smul_pos hr h

private theorem gamma_pow_eq_qpow (γ : GammaU) (p : ℕ) :
    γ ^ p = GammaCells.qpow γ (p : ℚ) := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_npow, GammaCells.ι_qpow, Nat.cast_smul_eq_nsmul]

private theorem one_lt_gamma_pow_iff (γ : GammaU) {p : ℕ} (hp : 0 < p) :
    1 < γ ^ p ↔ 1 < γ := by
  rw [gamma_pow_eq_qpow]
  exact one_lt_qpow_iff γ (Nat.cast_pos.mpr hp)

private theorem gamma_pow_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun γ : GammaU => γ ^ d) := by
  intro x y h
  have hq : GammaCells.qpow x (d : ℚ) = GammaCells.qpow y (d : ℚ) := by
    rwa [← gamma_pow_eq_qpow, ← gamma_pow_eq_qpow]
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hinv := congrArg (fun z => GammaCells.qpow z (d : ℚ)⁻¹) hq
  rwa [qpow_qpow, qpow_qpow, inv_mul_cancel₀ hd0, qpow_one, qpow_one] at hinv

private theorem ratVal_inv_pow (d : ℕ) (hd : 0 < d) :
    ratVal (1 / (d : ℚ)) ^ d = ratVal 1 := by
  rw [gamma_pow_eq_qpow, qpow_qpow]
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mul_one_div_cancel hd0]

private theorem monomial_scaleQ {k : ℕ} (r : ℚ) (t : Fin k → GammaU) (a : Fin k → ℤ) :
    monomial (fun i => GammaCells.qpow (t i) r) a = GammaCells.qpow (monomial t a) r := by
  apply GammaCells.ι_injective
  simp only [monomial, GammaCells.ι_prod, GammaCells.ι_zpow_rat, GammaCells.ι_qpow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

private theorem mem_relOpenRatCone_scaleQ {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) {r : ℚ} (hr : 0 < r) (t : Fin k → GammaU) :
    (fun i => GammaCells.qpow (t i) r) ∈ D ↔ t ∈ D := by
  obtain ⟨-, E, I, rfl⟩ := hD
  simp only [Set.mem_ofPred_eq, monomial_scaleQ, qpow_eq_one_iff _ hr, one_lt_qpow_iff _ hr]

open DiamondIntegral.Section4 in
private theorem gammaProd_map_definable (B : Base (M := 𝕌)) {m : ℕ} {α : Type*} (s : Finset α)
    (h : α → (Fin m → GammaU) → GammaU)
    (hh : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (h a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, h a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := m) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hh a (Finset.mem_insert_self a s))
      (ih fun b hb => hh b (Finset.mem_insert_of_mem hb))

open DiamondIntegral.Section4 in
private theorem monomial_map_definable (B : Base (M := 𝕌)) {m : ℕ} (a : Fin m → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin m → GammaU => monomial s a) :=
  gammaProd_map_definable B Finset.univ _ fun i _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B i) (a i)

open DiamondIntegral.Section4 in
private theorem ratHalfspace_definable_S {m : ℕ} (a : Fin m → ℤ) (q : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (ratHalfspace a q) := by
  have hset : ratHalfspace a q = ({s : Fin m → GammaU | ratVal q < monomial s a})ᶜ := by
    ext s
    simp [ratHalfspace]
  rw [hset]
  exact GammaRelationLogic.complement_definable_base S_base _
    (GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base (ratVal q) (ratVal_closure_S q))
      (monomial_map_definable S_base a))

open DiamondIntegral.Section4 in
private theorem rationalPolyhedral_definable_S {m : ℕ} {D : Set (Fin m → GammaU)}
    (hD : IsRationalPolyhedralSet D) : GammaOrderLogic.GammaDefinable S_base D := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  have hset :
      {s : Fin m → GammaU | β (fun i => decide (s ∈ ratHalfspace (a i) (q i))) = true} =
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
  refine GammaQuantifierLogic.finite_iUnion_definable_base S_base _ fun σ => ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun i => ?_
  by_cases hσi : σ.val i = true
  · rw [ite_eq_left hσi]
    exact ratHalfspace_definable_S (a i) (q i)
  · rw [ite_eq_right hσi]
    exact GammaRelationLogic.complement_definable_base S_base _
      (ratHalfspace_definable_S (a i) (q i))

open DiamondIntegral.Section4 in
private theorem relOpenRatCone_definable_S {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : GammaOrderLogic.GammaDefinable S_base D := by
  obtain ⟨-, E, I, rfl⟩ := hD
  have h1 : GammaOrderLogic.GammaDefinable S_base
      (⋂ a : E, {s : Fin k → GammaU | monomial s a.val = 1}) :=
    GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun a =>
      GammaDefinableMaps.equal_maps_definable S_base _ _ (monomial_map_definable S_base a.val)
        (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
          (GammaGroupNames.one_definable_base S_base))
  have h2 : GammaOrderLogic.GammaDefinable S_base
      (⋂ c : I, {s : Fin k → GammaU | 1 < monomial s c.val}) :=
    GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun c =>
      GammaMapOrder.lt_maps_definable S_base _ _
        (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
          (GammaGroupNames.one_definable_base S_base))
        (monomial_map_definable S_base c.val)
  convert GammaRelationLogic.inter_definable_base S_base _ _ h1 h2 using 1
  ext s
  simp

open DiamondIntegral.Section2.GammaStable DiamondIntegral.Section4 in
private theorem halfspaceBoolean_of_definable_S {k : ℕ} {X : Set (Fin k → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    HalfspaceBoolean (substructureValues (Substructure.closure LRV (ambient.G.real : Set 𝕌))) X := by
  have hX' : GammaOrderLogic.GammaDefinable (DiamondIntegral.Section8.PuiseuxValues.base ambient) X :=
    hX.eliminate_definable_params (fun a ha => (subset_closureBase _).1 ha) ambient.hγ
  exact gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous (ambient.G.real : Set 𝕌) ambient.G.small_real X
    (DiamondIntegral.Section8.GammaCells.codeSet_definable ambient.hc _ hX')

open DiamondIntegral.Section4 in
private theorem rationalPolyhedral_of_definable_S {k : ℕ} {X : Set (Fin k → GammaU)}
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

open DiamondIntegral.Section4 in
private theorem graphOn_monomialTuple_definable (B : Base (M := 𝕌)) {m r : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable B I)
    (v : Fin r → Fin m → ℤ) :
    GammaOrderLogic.GammaDefinable B
      (GammaBijectiveRelations.graphOn I (fun s j => monomial s (v j))) := by
  have hG : GammaBijectiveRelations.graphOn I (fun s j => monomial s (v j)) =
      {z : Fin (r + m) → GammaU | z ∘ FiniteTupleBlocks.headIndex r m ∈ I} ∩
      ⋂ j : Fin r, {z : Fin (r + m) → GammaU |
        monomial (z ∘ FiniteTupleBlocks.headIndex r m) (v j) =
          z (FiniteTupleBlocks.tailIndex r m j)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hG]
  refine GammaRelationLogic.inter_definable_base B _ _
    (GammaRelationLogic.preimage_definable_base B I hI (FiniteTupleBlocks.headIndex r m)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base B _ fun j => ?_
  exact GammaDefinableMaps.equal_maps_definable B _ _
    (GammaDefinableMaps.reindex_definable B _ (monomial_map_definable B (v j))
      (FiniteTupleBlocks.headIndex r m))
    (GammaDefinableMaps.projection_definable B (FiniteTupleBlocks.tailIndex r m j))

open DiamondIntegral.Section4 in
private theorem preimage_monomialTuple_definable (B : Base (M := 𝕌)) {k s : ℕ}
    {I : Set (Fin s → GammaU)} (hI : GammaOrderLogic.GammaDefinable B I)
    (v : Fin s → Fin k → ℤ) :
    GammaOrderLogic.GammaDefinable B {t : Fin k → GammaU | (fun j => monomial t (v j)) ∈ I} := by
  let G := GammaBijectiveRelations.graphOn (Set.univ : Set (Fin k → GammaU))
    (fun t j => monomial t (v j))
  have hG : GammaOrderLogic.GammaDefinable B G :=
    graphOn_monomialTuple_definable B Set.univ (GammaIntegerFamilies.univ_definable_base B k) v
  have hI' : GammaOrderLogic.GammaDefinable B
      {z : Fin (s + k) → GammaU | z ∘ FiniteTupleBlocks.tailIndex s k ∈ I} :=
    GammaRelationLogic.preimage_definable_base B I hI (FiniteTupleBlocks.tailIndex s k)
  have himg := GammaQuantifierLogic.image_definable_base B _
    (GammaRelationLogic.inter_definable_base B _ _ hG hI')
    (FiniteTupleBlocks.headIndex s k) (FiniteTupleBlocks.headIndex_injective s k)
  convert himg using 1
  ext t
  constructor
  · intro ht
    refine ⟨FiniteTupleBlocks.join s k t (fun j => monomial t (v j)),
      ⟨(GammaBijectiveRelations.graphOn_join Set.univ (fun t j => monomial t (v j)) t _).mpr
        ⟨Set.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · change (fun j => FiniteTupleBlocks.join s k t (fun j => monomial t (v j))
        (FiniteTupleBlocks.tailIndex s k j)) ∈ I
      simpa only [FiniteTupleBlocks.join_tail] using (show (fun j => monomial t (v j)) ∈ I from ht)
    · funext i
      exact FiniteTupleBlocks.join_head s k t _ i
  · rintro ⟨w, ⟨⟨-, hw2⟩, hwI⟩, rfl⟩
    change (fun j => monomial (w ∘ FiniteTupleBlocks.headIndex s k) (v j)) ∈ I
    dsimp only at hw2
    rw [hw2]
    exact hwI

open DiamondIntegral.Section4 in
private theorem graphOn_scaleQ_definable {k : ℕ} (E : Set (Fin k → GammaU))
    (hE : GammaOrderLogic.GammaDefinable S_base E) (r : ℚ) :
    GammaOrderLogic.GammaDefinable S_base
      (GammaBijectiveRelations.graphOn E (fun t i => GammaCells.qpow (t i) r)) := by
  have hG : GammaBijectiveRelations.graphOn E (fun t i => GammaCells.qpow (t i) r) =
      {z : Fin (k + k) → GammaU | z ∘ FiniteTupleBlocks.headIndex k k ∈ E} ∩
      ⋂ j : Fin k, {z : Fin (k + k) → GammaU |
        GammaCells.qpow (z (FiniteTupleBlocks.headIndex k k j)) r =
          z (FiniteTupleBlocks.tailIndex k k j)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hG]
  refine GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.preimage_definable_base S_base E hE (FiniteTupleBlocks.headIndex k k)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun j => ?_
  exact GammaDefinableMaps.equal_maps_definable S_base _ _
    (GammaCells.qpow_map_definable S_base _
      (GammaDefinableMaps.projection_definable S_base (FiniteTupleBlocks.headIndex k k j)) r)
    (GammaDefinableMaps.projection_definable S_base (FiniteTupleBlocks.tailIndex k k j))

open DiamondIntegral.Section4 in
private theorem chiOf_empty (B : Base (M := 𝕌)) {k : ℕ} :
    chiOf B (∅ : Set (Fin k → GammaU)) = 0 := by
  unfold chiOf
  split_ifs with h
  · have hzero : GammaIndicators.indicatorFamily B (∅ : Set (Fin k → GammaU)) h.1 = 0 := by
      apply Subtype.ext
      funext u
      simp [GammaIndicators.indicatorFamily]
    rw [hzero, map_zero]
  · rfl

open DiamondIntegral.Section4 in
private theorem chiOf_withGamma_eq {k m : ℕ} (s : Fin m → GammaU)
    (E : Set (Fin k → GammaU)) (hE : GammaOrderLogic.GammaDefinable S_base E) :
    chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) E = chiOf S_base E := by
  let B' := GammaBaseExtension.withGamma S_base (Set.range s)
  have hE' : GammaOrderLogic.GammaDefinable B' E :=
    GammaBaseExtension.gammaRelation_extend S_base (Set.range s) hE
  have hγ' : Cardinal.mk B'.gamma < ambient.G.κ :=
    GammaParameterExtension.finite_gamma_extension_small S_context.uncountable.le S_base
      S_context.small_gamma s
  unfold chiOf
  rw [dite_eq_left ⟨hE', S_context.small_real, hγ'⟩,
    dite_eq_left ⟨hE, S_context.small_real, S_context.small_gamma⟩]
  exact GammaIntegralCongruence.integrateAll_congr S_context.model00 S_context.uncountable.le
    S_context.saturated B' S_base S_context.small_real hγ' S_context.small_real
    S_context.small_gamma EulerKind.bounded k
    (GammaIndicators.indicatorFamily B' E hE') (GammaIndicators.indicatorFamily S_base E hE)
    (fun _ => rfl)

open DiamondIntegral.Section4 in
private theorem chiOf_ratPoint (r : ℚ) : chiOf S_base (ratPoint r) = 1 := by
  have hdef := rationalPolyhedral_definable_S (isRationalPolyhedralSet_ratPoint r)
  have hset : ratPoint r = ({fun _ : Fin 1 => ratVal r} : Set (Fin 1 → GammaU)) := by
    ext u
    constructor
    · intro hu
      funext i
      rw [Subsingleton.elim i 0]
      exact hu
    · intro hu
      exact congrFun hu 0
  rw [chiOf_S (ratPoint r) hdef]
  have hdef' : GammaOrderLogic.GammaDefinable S_base
      ({fun _ : Fin 1 => ratVal r} : Set (Fin 1 → GammaU)) := hset ▸ hdef
  have heq : chi_b S_context (ratPoint r) hdef =
      chi_b S_context ({fun _ : Fin 1 => ratVal r} : Set (Fin 1 → GammaU)) hdef' := by
    congr 1
  rw [heq]
  exact eq_2_2_point S_context (fun _ : Fin 1 => ratVal r) hdef'

open DiamondIntegral.Section4 in
private theorem intChi_const_indicator {m : ℕ} (c : ℤ) (I : Set (Fin m → GammaU))
    (hI : GammaOrderLogic.GammaDefinable S_base I) (F : (Fin m → GammaU) → ℤ)
    (hF : ∀ u, F u = if u ∈ I then c else 0) :
    intChi S_base F = c * chiOf S_base I := by
  let G : GammaIntegerFamilies.familySubgroup S_base m :=
    c • GammaIndicators.indicatorFamily S_base I hI
  have hGval : G.val = F := by
    funext u
    rw [hF u]
    change c • (if u ∈ I then (1 : ℤ) else 0) = if u ∈ I then c else 0
    by_cases hu : u ∈ I <;> simp [hu]
  have hFdef : GammaFamilyIntegration.IntegerFamilyDefinable S_base F := hGval ▸ G.property
  unfold intChi
  rw [dite_eq_left ⟨hFdef, S_context.small_real, S_context.small_gamma⟩]
  have heq : (⟨F, hFdef⟩ : GammaIntegerFamilies.familySubgroup S_base m) = G :=
    Subtype.ext hGval.symm
  rw [heq]
  dsimp only [G]
  rw [map_zsmul, zsmul_eq_mul]
  congr 1
  unfold chiOf
  rw [dite_eq_left ⟨hI, S_context.small_real, S_context.small_gamma⟩]

/-- Every nonempty rational polyhedral subset of `Γ_{>0}` contains a positive rational point. -/
private theorem exists_ratPoint_of_nonempty_pos_polyhedral
    {B : Set (Fin 1 → GammaU)} (hB : IsRationalPolyhedralSet B)
    (hBpos : ∀ s ∈ B, 1 < s 0) (hne : B.Nonempty) :
    ∃ r : ℚ, 0 < r ∧ (fun _ : Fin 1 => ratVal r) ∈ B := by
  obtain ⟨N, a, q, β, rfl⟩ := hB
  obtain ⟨s, hsB⟩ := hne
  have hspos : 1 < s 0 := hBpos s hsB
  let R : Finset ℚ := insert 0 (Finset.univ.image fun i : Fin N => q i / (a i 0 : ℚ))
  have hhalf : ∀ (r : ℚ),
      (∀ x ∈ R, (ratVal r ≤ ratVal x ↔ s 0 ≤ ratVal x) ∧
        (ratVal x ≤ ratVal r ↔ ratVal x ≤ s 0)) →
      (fun _ : Fin 1 => ratVal r) ∈
        {t : Fin 1 → GammaU | β (fun i => decide (t ∈ ratHalfspace (a i) (q i))) = true} := by
    intro r hrel
    change β (fun i => decide ((fun _ : Fin 1 => ratVal r) ∈ ratHalfspace (a i) (q i))) = true
    suffices hdec : ∀ i : Fin N,
        ((fun _ : Fin 1 => ratVal r) ∈ ratHalfspace (a i) (q i)) ↔ s ∈ ratHalfspace (a i) (q i) by
      have hfun : (fun i => decide ((fun _ : Fin 1 => ratVal r) ∈ ratHalfspace (a i) (q i))) =
          (fun i => decide (s ∈ ratHalfspace (a i) (q i))) := by
        funext i
        exact decide_eq_decide.mpr (hdec i)
      rw [hfun]
      exact hsB
    intro i
    simp only [ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one]
    rw [← GammaCells.ι_le_iff (γ := ratVal r ^ a i 0),
      ← GammaCells.ι_le_iff (γ := s 0 ^ a i 0),
      GammaCells.ι_zpow_rat, GammaCells.ι_zpow_rat]
    have hcoeff : ∀ (γ : GammaU),
        (a i 0 : ℚ) • GammaCells.ι γ ≤ GammaCells.ι (ratVal (q i)) ↔
          (if (0 : ℚ) < (a i 0 : ℚ) then γ ≤ ratVal (q i / (a i 0 : ℚ))
          else if (a i 0 : ℚ) < 0 then ratVal (q i / (a i 0 : ℚ)) ≤ γ
          else (0 : GammaCells.Hull GammaU) ≤ GammaCells.ι (ratVal (q i))) := by
      intro γ
      rcases lt_trichotomy (0 : ℚ) (a i 0 : ℚ) with hpos | hzero | hneg
      · rw [ite_eq_left hpos, ← GammaCells.ι_le_iff (γ := γ), GammaCells.ι_qpow, GammaCells.ι_qpow]
        constructor
        · intro h
          have h' := smul_le_smul_of_nonneg_left h (inv_pos.mpr hpos).le
          rw [inv_smul_smul₀ hpos.ne', smul_smul, ← div_eq_inv_mul] at h'
          exact h'
        · intro h
          have h' := smul_le_smul_of_nonneg_left h hpos.le
          rw [smul_smul, mul_div_cancel₀ _ hpos.ne'] at h'
          exact h'
      · rw [ite_eq_right (not_lt.mpr hzero.ge), ite_eq_right (not_lt.mpr hzero.le),
          ← hzero, zero_smul]
      · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg,
          ← GammaCells.ι_le_iff (γ := ratVal (q i / (a i 0 : ℚ))),
          GammaCells.ι_qpow, GammaCells.ι_qpow]
        have hpos : 0 < -(a i 0 : ℚ) := neg_pos.mpr hneg
        have hneg_a : (-(a i 0 : ℚ)) • GammaCells.ι γ = -((a i 0 : ℚ) • GammaCells.ι γ) :=
          neg_smul (a i 0 : ℚ) (GammaCells.ι γ)
        constructor
        · intro h
          have hnegle : -(q i • GammaCells.ι tVal) ≤ (-(a i 0 : ℚ)) • GammaCells.ι γ := by
            rw [hneg_a]
            exact neg_le_neg h
          have h' := smul_le_smul_of_nonneg_left hnegle (inv_pos.mpr hpos).le
          rw [inv_smul_smul₀ hpos.ne', smul_neg, smul_smul] at h'
          have hqeq : -((-(a i 0 : ℚ))⁻¹ * q i) = q i / (a i 0 : ℚ) := by
            field_simp [hneg.ne]
          rwa [← neg_smul, hqeq] at h'
        · intro h
          have h' := smul_le_smul_of_nonneg_left h hpos.le
          rw [smul_smul] at h'
          have hqeq : -(a i 0 : ℚ) * (q i / (a i 0 : ℚ)) = -q i := by
            field_simp [hneg.ne]
          rw [hqeq, neg_smul, hneg_a] at h'
          exact neg_le_neg_iff.mp h'
    rw [hcoeff (ratVal r), hcoeff (s 0)]
    have hiR : q i / (a i 0 : ℚ) ∈ R :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    split_ifs
    · exact (hrel _ hiR).1
    · exact (hrel _ hiR).2
    · rfl
  by_cases hex : ∃ x ∈ R, s 0 = ratVal x
  · obtain ⟨x, -, hsx⟩ := hex
    refine ⟨x, one_lt_ratVal_iff.mp (hsx ▸ hspos), ?_⟩
    have hseq : (fun _ : Fin 1 => ratVal x) = s := by
      funext i
      rw [Subsingleton.elim i 0, hsx]
    rwa [hseq]
  · push Not at hex
    let L := R.filter fun x => ratVal x < s 0
    let U := R.filter fun x => s 0 < ratVal x
    have h0L : (0 : ℚ) ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, by rwa [ratVal_zero]⟩
    have hLne : L.Nonempty := ⟨0, h0L⟩
    let l := L.max' hLne
    have hlL : l ∈ L := Finset.max'_mem L hLne
    have hl0 : 0 ≤ l := Finset.le_max' L 0 h0L
    have hls : ratVal l < s 0 := (Finset.mem_filter.mp hlL).2
    by_cases hUne : U.Nonempty
    · let u := U.min' hUne
      have huU : u ∈ U := Finset.min'_mem U hUne
      have hsu : s 0 < ratVal u := (Finset.mem_filter.mp huU).2
      have hlu : l < u := ratVal_lt_iff.mp (hls.trans hsu)
      let r : ℚ := (l + u) / 2
      have hlr : l < r := by dsimp only [r]; linarith
      have hru : r < u := by dsimp only [r]; linarith
      refine ⟨r, lt_of_le_of_lt hl0 hlr, hhalf r fun x hx => ?_⟩
      rcases lt_or_gt_of_ne (hex x hx) with hxs | hsx
      · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, hxs⟩
        have hux : u ≤ x := Finset.min'_le U x hxU
        have hrx : ratVal r < ratVal x := ratVal_lt_iff.mpr (lt_of_lt_of_le hru hux)
        exact ⟨by simp [hrx.le, hxs.le], by simp [hrx.not_ge, hxs.not_ge]⟩
      · have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hsx⟩
        have hxl : x ≤ l := Finset.le_max' L x hxL
        have hxr : ratVal x < ratVal r := ratVal_lt_iff.mpr (lt_of_le_of_lt hxl hlr)
        exact ⟨by simp [hxr.not_ge, hsx.not_ge], by simp [hxr.le, hsx.le]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      let r : ℚ := l + 1
      have hlr : l < r := by dsimp only [r]; linarith
      refine ⟨r, lt_of_le_of_lt hl0 hlr, hhalf r fun x hx => ?_⟩
      have hsx : ratVal x < s 0 := by
        rcases lt_or_gt_of_ne (hex x hx) with hxs | hsx
        · exfalso
          have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, hxs⟩
          rw [hUne] at hxU
          exact Finset.notMem_empty x hxU
        · exact hsx
      have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hsx⟩
      have hxl : x ≤ l := Finset.le_max' L x hxL
      have hxr : ratVal x < ratVal r := ratVal_lt_iff.mpr (lt_of_le_of_lt hxl hlr)
      exact ⟨by simp [hxr.not_ge, hsx.not_ge], by simp [hxr.le, hsx.le]⟩

open DiamondIntegral.Section4 in
/-- Radial invariance of `χ_b` on a rational cone `D` along a linear form `ℓ`:
for every rational polyhedral `I ⊆ Γ_{>0}`,
`χ_b{t ∈ D : ℓ(t) ∈ I} = χ_b(I) χ_b{t ∈ D : ℓ(t) = 1}`. -/
private theorem chiOf_cone_monomial_preimage {k : ℕ}
    (D : Set (Fin k → GammaU)) (hD : IsRelOpenRatCone D) (ℓ : Fin k → ℤ)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (hIpos : ∀ s ∈ I, 1 < s 0) :
    chiOf S_base {t ∈ D | (fun _ : Fin 1 => monomial t ℓ) ∈ I} =
      chiOf S_base I * chiOf S_base {t ∈ D | monomial t ℓ = ratVal 1} := by
  let φ : (Fin k → GammaU) → (Fin 1 → GammaU) := fun t _ => monomial t ℓ
  let E_I : Set (Fin k → GammaU) := {t ∈ D | φ t ∈ I}
  let E_r (r : ℚ) : Set (Fin k → GammaU) := {t ∈ D | monomial t ℓ = ratVal r}
  have hDdef : GammaOrderLogic.GammaDefinable S_base D := relOpenRatCone_definable_S hD
  have hIdef : GammaOrderLogic.GammaDefinable S_base I := rationalPolyhedral_definable_S hI
  have hEIdef : GammaOrderLogic.GammaDefinable S_base E_I :=
    GammaRelationLogic.inter_definable_base S_base D _ hDdef
      (preimage_monomialTuple_definable S_base hIdef (fun _ => ℓ))
  have hErdef (r : ℚ) : GammaOrderLogic.GammaDefinable S_base (E_r r) :=
    GammaRelationLogic.inter_definable_base S_base D _ hDdef
      (GammaDefinableMaps.equal_maps_definable S_base _ _ (monomial_map_definable S_base ℓ)
        (GammaDefinableMaps.constant_definable S_base (ratVal r) (ratVal_closure_S r)))
  have hDpoly : IsRationalPolyhedralSet D := rationalPolyhedral_of_definable_S hDdef
  have hEIpoly : IsRationalPolyhedralSet E_I := rationalPolyhedral_of_definable_S hEIdef
  have hφ_aff (X : Set (Fin k → GammaU)) : IsPiecewiseRationalAffine X φ := by
    refine ⟨1, fun _ => Set.univ, fun _ _ j => (ℓ j : ℚ), fun _ _ => 0,
      fun _ => ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩,
      fun _ _ => Set.mem_iUnion.mpr ⟨0, Set.mem_univ _⟩, fun _ s _ _ => ?_⟩
    simp only [φ, monomial, ratVal_zero, GammaCells.ι_one, add_zero, GammaCells.ι_prod,
      GammaCells.ι_zpow_rat]
  -- Step 1: on every positive rational `r`, scaling by `r` gives `χ_b(E_r) = χ_b(E_1)`.
  have hscale (r : ℚ) (hr : 0 < r) : chiOf S_base (E_r r) = chiOf S_base (E_r 1) := by
    rw [chiOf_S _ (hErdef r), chiOf_S _ (hErdef 1)]
    let T : (Fin k → GammaU) → (Fin k → GammaU) := fun t i => GammaCells.qpow (t i) r
    have hgraph : GammaOrderLogic.GammaDefinable S_base (GammaBijectiveRelations.graphOn (E_r 1) T) :=
      graphOn_scaleQ_definable (E_r 1) (hErdef 1) r
    have hrat_r : GammaCells.qpow (ratVal 1) r = ratVal r := by
      rw [qpow_qpow, mul_one]
    have hmem : ∀ t, T t ∈ E_r r ↔ t ∈ E_r 1 := by
      intro t
      simp only [E_r, T, Set.mem_ofPred_eq, mem_relOpenRatCone_scaleQ hD hr t, monomial_scaleQ,
        ← hrat_r]
      refine and_congr Iff.rfl ⟨fun h => ?_, fun h => congrArg (fun z => GammaCells.qpow z r) h⟩
      have hinv := congrArg (fun z => GammaCells.qpow z r⁻¹) h
      rwa [qpow_qpow, qpow_qpow, inv_mul_cancel₀ hr.ne', qpow_one, qpow_one] at hinv
    have hbij : Set.BijOn T (E_r 1) (E_r r) := by
      refine ⟨fun t ht => (hmem t).mpr ht, fun t₁ _ t₂ _ h => ?_, fun t ht => ?_⟩
      · funext i
        have hi := congrArg (fun z => GammaCells.qpow z r⁻¹) (congrFun h i)
        rwa [qpow_qpow, qpow_qpow, inv_mul_cancel₀ hr.ne', qpow_one, qpow_one] at hi
      · refine ⟨fun i => GammaCells.qpow (t i) r⁻¹, ?_, ?_⟩
        · apply (hmem _).mp
          convert ht using 1
          funext i
          dsimp only [T]
          rw [qpow_qpow, mul_inv_cancel₀ hr.ne', qpow_one]
        · funext i
          dsimp only [T]
          rw [qpow_qpow, mul_inv_cancel₀ hr.ne', qpow_one]
    exact (chi_b_definable_bijection S_context (E_r 1) (hErdef 1) (E_r r) (hErdef r) T hgraph hbij).symm
  -- Step 2: `chiFibreFun D φ` equals `chiOf S_base (E_r 1)` at every `s ∈ Γ_{>0}`.
  let c₀ : ℤ := chiOf S_base (E_r 1)
  have hconst_pos : ∀ s : Fin 1 → GammaU, 1 < s 0 → chiFibreFun D φ s = c₀ := by
    have hFam : GammaFamilyIntegration.IntegerFamilyDefinable S_base (chiFibreFun D φ) :=
      lemma_4_1_a D hDpoly φ (hφ_aff D)
    let Bad : Set (Fin 1 → GammaU) := {s | 1 < s 0} ∩ {s | chiFibreFun D φ s = c₀}ᶜ
    have hBad_def : GammaOrderLogic.GammaDefinable S_base Bad :=
      GammaRelationLogic.inter_definable_base S_base _ _
        (GammaMapOrder.lt_maps_definable S_base _ _
          (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
            (GammaGroupNames.one_definable_base S_base))
          (GammaDefinableMaps.projection_definable S_base 0))
        (GammaRelationLogic.complement_definable_base S_base _ (hFam.2 c₀))
    have hBad_poly : IsRationalPolyhedralSet Bad := rationalPolyhedral_of_definable_S hBad_def
    intro s hs
    by_contra hne
    have hBad_ne : Bad.Nonempty := ⟨s, hs, hne⟩
    obtain ⟨r, hr, hrBad⟩ :=
      exists_ratPoint_of_nonempty_pos_polyhedral hBad_poly (fun _ ht => ht.1) hBad_ne
    apply hrBad.2
    change chiOf (GammaBaseExtension.withGamma S_base (Set.range (fun _ : Fin 1 => ratVal r)))
      (fibreSet D φ (fun _ : Fin 1 => ratVal r)) = c₀
    have hfib_eq : fibreSet D φ (fun _ : Fin 1 => ratVal r) = E_r r := by
      ext t
      simp only [fibreSet, E_r, φ, Set.mem_ofPred_eq, funext_iff]
      exact and_congr Iff.rfl ⟨fun h => h 0, fun h _ => h⟩
    rw [hfib_eq, chiOf_withGamma_eq (fun _ : Fin 1 => ratVal r) (E_r r) (hErdef r), hscale r hr]
  -- Step 3: integrate `chiFibreFun E_I φ` by Lemma 4.1 (b).
  rw [lemma_4_1_b E_I hEIpoly φ (hφ_aff E_I)]
  have hF_eq : ∀ s : Fin 1 → GammaU, chiFibreFun E_I φ s = if s ∈ I then c₀ else 0 := by
    intro s
    by_cases hs : s ∈ I
    · rw [ite_eq_left hs]
      have hfib : fibreSet E_I φ s = fibreSet D φ s := by
        ext t
        simp only [fibreSet, E_I, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨htD, _⟩, hφt⟩
          exact ⟨htD, hφt⟩
        · rintro ⟨htD, hφt⟩
          exact ⟨⟨htD, hφt.symm ▸ hs⟩, hφt⟩
      unfold chiFibreFun
      rw [hfib]
      exact hconst_pos s (hIpos s hs)
    · rw [ite_eq_right hs]
      have hfib : fibreSet E_I φ s = ∅ := by
        ext t
        simp only [fibreSet, E_I, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, htI⟩, hφt⟩
        exact hs (hφt ▸ htI)
      unfold chiFibreFun
      rw [hfib, chiOf_empty]
  rw [intChi_const_indicator c₀ I hIdef (chiFibreFun E_I φ) hF_eq, mul_comm]

/-! ### Cone-chart volume evaluation, residue classes, and `Vol` helpers -/

private def rvOfVFMap (B : Base (M := 𝕌)) (k : ℕ) :
    GammaGroundMap (GammaGroundDefSet.univ ambient.hc B (rawVFSpace (M := 𝕌) k))
      (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) k)) :=
  GammaGroundMap.ofGlobal _ _ (universalTupleRVMap B.real k) (fun _ => Set.mem_univ _)

open DiamondIntegral.Section4 in
private def rvValueTarget (B : Base (M := 𝕌)) {k : ℕ} (I : Set (Fin k → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) :
    GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) k) :=
  let U := gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI)
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc B (rawRVSpace k))
    (rvUnitToRVMap (SpecialTransformations.DefinableGeometry.DefSet.univ (rawRVUnitSpace k) B.real))
    (fun _ => Set.mem_univ _)).image

open DiamondIntegral.Section4 in
private theorem mem_rvValueTarget (B : Base (M := 𝕌)) {k : ℕ} (I : Set (Fin k → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) (y : Fin k → RV0U) :
    y ∈ (rvValueTarget B I hI).carrier ↔ ∃ t ∈ I, ∀ i, (t i).val = Values.vrv (y i) := by
  change (∃ u : gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI),
      (fun i => (u.val i : RV0U)) = y) ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rvUnitTupleValues u.val, u.property, fun _ => rfl⟩
  · rintro ⟨t, ht, he⟩
    have hy (i : Fin k) : y i ≠ 0 := by
      intro hi
      apply (t i).property
      rw [he i, hi, Values.infinity_eq_zero]
      exact RVOperations.vrv_zero
    let u : Fin k → RVU := fun i => Units.mk0 (y i) (hy i)
    have hu : rvUnitTupleValues u = t := by
      funext i
      apply Subtype.ext
      exact (he i).symm
    refine ⟨⟨u, ?_⟩, ?_⟩
    · change rvUnitTupleValues u ∈ I
      rwa [hu]
    · funext i
      rfl

private def complexSetToS {m : ℕ}
    (Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m)) :
    GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) m) :=
  Z.monoBase (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) (Set.empty_subset _)

open DiamondIntegral.Section4 DiamondIntegral.Section5 in
private theorem chartVolume_eq {m k d : ℕ}
    (Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m))
    (D : Set (Fin k → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D)
    (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (m + k)))
    (hV : V.carrier =
      {x | (fun i => x (Fin.castAdd k i)) ∈ Z.carrier ∧
        (fun i => vrv (x (Fin.natAdd m i))) ∈ D})
    (X : RVObjectOver S_base d) (f : GammaGroundBijection X.domain V) :
    ThetaEquiv (Eb S_context (rvModPClass X)) =
      (chiOf S_base D : KMuHatVar) * ThetaEquiv (unitRESClass S_context (complexSetToS Z)) *
        torusVar ^ k := by
  let ZS := complexSetToS Z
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
        exact u.property.1
      · simp only [Fin.append_right]
        exact u.property.2
  let f' : GammaGroundBijection prodSet X.domain :=
    f.symm.comp (GammaGroundBijection.ofCarrierEq hprod.symm)
  have hval : Eb S_context (rvModPClass X) =
      unitRESClass S_context ZS * ((chiOf S_base D : KRESReduced S_base) * torusRES S_base ^ k) := by
    change nativeGroundRVEvaluation S_context.model00 DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
      S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
      (Section3RVClassCuts.ordinaryClass X) = _
    rw [← nativeUnitRVSetValue_object S_context.model00 DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
      S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded prodSet X f']
    change nativeUnitRVSetValue _ _ _ _ _ _ _ _ _ _
      (gammaGroundRVUnitTupleProductMap (ZS.prod (gammaGroundRVUnitGammaPreimage Ddef))).image = _
    rw [nativeUnitRVSetValue_product, nativeUnitRVSetValue_gamma, chiOf_S D hD]
    rfl
  rw [hval, map_mul, map_mul, map_intCast, map_pow, Theta_torus]
  ring

private theorem exists_trivial_dcObject {m : ℕ}
    (Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m))
    (hZ : Z.carrier ⊆ residueTorus m) :
    ∃ X : DiagonalConstructible.Object, (∀ j, X.weights j = 0) ∧
      ThetaEquiv (unitRESClass S_context (complexSetToS Z)) = dcClass X := by
  let ZS := complexSetToS Z
  have h0 : ∀ v ∈ ZS.carrier, ∀ j : Fin m, Values.vrv (v j).val = 1 := fun v hv j =>
    congrArg Subtype.val (hZ hv j)
  have hβ : ∀ v ∈ ZS.carrier, ∀ j : Fin m,
      Values.vrv (v j).val = (ratVal (((0 : Fin m → ℤ) j : ℚ) / ((1 : ℕ+) : ℕ))).val := by
    intro v hv j
    have hdiv : (((0 : Fin m → ℤ) j : ℚ) / ((1 : ℕ+) : ℕ)) = 0 := by simp
    rw [hdiv, ratVal_zero]
    exact h0 v hv j
  obtain ⟨X, hr, hw, hdom⟩ := eq_2_3_exists ZS 1 0 hβ
  have hw0 : ∀ j : Fin m, X.weights (j.cast hr.symm) = 0 := fun j => by
    simpa using hw j
  refine ⟨X, fun j => ?_, Theta_complexResidue ZS h0 X hr hw0 hdom⟩
  have hcast : ((j.cast hr).cast hr.symm) = j := by
    ext
    rfl
  rw [← hcast]
  exact hw0 (j.cast hr)

private theorem VolObj_eq_of_carrier_eq_S0
    {D₁ D₂ : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject (mixedToS D₁)) = VolObj (vfSetObject (mixedToS D₂)) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq (A := mixedToS D₁) (B := mixedToS D₂) h)

private theorem vrv_monomial {k : ℕ} (u : Fin k → RVU) (a : Fin k → ℤ) :
    vrv (monomial u a) = monomial (fun j => vrv (u j)) a := by
  simp only [monomial, map_prod, map_zpow]

private theorem vrv_coneChart_coord (P : ConeChart 1) (x : Fin (P.m + P.k) → RVU)
    (hz : P.zPart x ∈ P.Z.carrier) :
    vrv (P.coord 0 x) = monomial (fun j => vrv (P.uPart x j)) (P.a 0) := by
  change vrv (monomial (P.zPart x) (P.α 0) * monomial (P.uPart x) (P.a 0)) = _
  rw [map_mul, vrv_monomial, vrv_monomial]
  have hz1 : monomial (fun i => vrv (P.zPart x i)) (P.α 0) = 1 := by
    simp only [monomial]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [P.Z_subset hz i, one_zpow]
  rw [hz1, one_mul]

/-! ### Leading-term algebra and `Ω_{q,c}` characterization -/

private theorem vfValueHom_eq_zero_iff (x : VFU) : Values.vfValueHom x = 0 ↔ x = 0 := by
  change Values.vrv (CanonicalRV.encodedRv x) = 0 ↔ x = 0
  rw [← Values.infinity_eq_zero, Values.vrv_eq_infinity_iff]
  exact CanonicalRV.encodedRv_zero_iff x

private theorem vfValueHom_ne_zero {x : VFU} (hx : x ≠ 0) : Values.vfValueHom x ≠ 0 :=
  fun h => hx ((vfValueHom_eq_zero_iff x).mp h)

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  rw [Values.infinity_eq_zero]
  exact vfValueHom_ne_zero hx

private theorem rvU_eq_zero_iff (x : VFU) : rvU x = 0 ↔ x = 0 := by
  change CanonicalRV.encodedRv x = 0 ↔ x = 0
  rw [Subtype.ext_iff, RVOperations.zero_val]
  exact CanonicalRV.encodedRv_zero_iff x

private theorem rvU_mul (x y : VFU) : rvU (x * y) = rvU x * rvU y :=
  RVOperations.rv_mul x y

private theorem rvU_one : rvU (1 : VFU) = 1 :=
  map_one RVOperations.rvHom

private theorem rvU_pow (x : VFU) (k : ℕ) : rvU (x ^ k) = rvU x ^ k :=
  map_pow RVOperations.rvHom x k

private theorem vrv_rvU (x : VFU) : Values.vrv (rvU x) = Values.vfValueHom x := rfl

private theorem vfValueHom_pow_val {x : VFU} {γ : GammaU}
    (hγ : γ.val = Values.vfValueHom x) (k : ℕ) :
    Values.vfValueHom (x ^ k) = (γ ^ k).val := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, map_one]
    exact (Values.gamma_val_one (M := 𝕌)).symm
  | succ m ih =>
    rw [pow_succ, pow_succ, map_mul, ih, ← hγ]
    exact (Values.gamma_val_mul (γ ^ m) γ).symm

private theorem vfValueHom_pos_pow_iff {x : VFU} (hx : x ≠ 0) {p : ℕ} (hp : 0 < p) :
    1 < Values.vfValueHom (x ^ p) ↔ 1 < Values.vfValueHom x := by
  let γ : GammaU := ⟨Values.vfValueHom x, vfValueHom_ne_infinity hx⟩
  change (1 : Values.GammaTop (M := 𝕌)) < Values.vfValueHom (x ^ p) ↔
    (1 : Values.GammaTop (M := 𝕌)) < γ.val
  rw [vfValueHom_pow_val (γ := γ) rfl p]
  exact one_lt_gamma_pow_iff γ hp

private theorem mem_omegaSet_iff_radial {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0)
    (x y : VFU) :
    (![rvU x, rvU y] ∈ omegaSet q c) ↔
      x ≠ 0 ∧ y ≠ 0 ∧ 1 < Values.vfValueHom x ∧
        rvU (y ^ q.den * (x ^ q.num.natAbs)⁻¹) = rvU (cVF c) := by
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hr : 0 < q.den := q.den_pos
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc
  constructor
  · rintro ⟨hpos, heq⟩
    have hx : x ≠ 0 := fun h =>
      (hpos 0).1 (by rw [Matrix.cons_val_zero]; exact (rvU_eq_zero_iff x).mpr h)
    have hy : y ≠ 0 := fun h =>
      (hpos 1).1 (by rw [Matrix.cons_val_one, Matrix.cons_val_zero]; exact (rvU_eq_zero_iff y).mpr h)
    have hvx : 1 < Values.vfValueHom x := by
      simpa [vrv_rvU] using (hpos 0).2
    have heq' : rvU (y ^ q.den) = rvU (cVF c) * rvU (x ^ q.num.natAbs) := by
      simpa [rvU_pow] using heq
    have hinv : rvU (x ^ q.num.natAbs) * rvU ((x ^ q.num.natAbs)⁻¹) = 1 := by
      rw [← rvU_mul, mul_inv_cancel₀ (pow_ne_zero _ hx), rvU_one]
    refine ⟨hx, hy, hvx, ?_⟩
    rw [rvU_mul, heq', mul_assoc, hinv, mul_one]
  · rintro ⟨hx, hy, hvx, hratio⟩
    have heq' : rvU (y ^ q.den) = rvU (cVF c) * rvU (x ^ q.num.natAbs) := by
      have hinv : rvU ((x ^ q.num.natAbs)⁻¹) * rvU (x ^ q.num.natAbs) = 1 := by
        rw [← rvU_mul, inv_mul_cancel₀ (pow_ne_zero _ hx), rvU_one]
      calc rvU (y ^ q.den) = rvU (y ^ q.den) * 1 := (mul_one _).symm
        _ = rvU (y ^ q.den) * (rvU ((x ^ q.num.natAbs)⁻¹) * rvU (x ^ q.num.natAbs)) := by rw [hinv]
        _ = (rvU (y ^ q.den) * rvU ((x ^ q.num.natAbs)⁻¹)) * rvU (x ^ q.num.natAbs) := by rw [mul_assoc]
        _ = rvU (y ^ q.den * (x ^ q.num.natAbs)⁻¹) * rvU (x ^ q.num.natAbs) := by rw [← rvU_mul]
        _ = rvU (cVF c) * rvU (x ^ q.num.natAbs) := by rw [hratio]
    have hvy : 1 < Values.vfValueHom y := by
      have hveq : Values.vfValueHom (y ^ q.den) = Values.vfValueHom (x ^ q.num.natAbs) := by
        have h := congrArg Values.vrv heq'
        rw [vrv_rvU, RVOperations.vrv_mul, vrv_rvU, vrv_rvU, hcval, one_mul] at h
        exact h
      have hvxp : 1 < Values.vfValueHom (x ^ q.num.natAbs) :=
        (vfValueHom_pos_pow_iff hx hp).mpr hvx
      exact (vfValueHom_pos_pow_iff hy hr).mp (hveq.symm ▸ hvxp)
    refine ⟨fun i => ?_, by simpa [rvU_pow] using heq'⟩
    fin_cases i
    · exact ⟨mt (rvU_eq_zero_iff x).mp hx, hvx⟩
    · exact ⟨mt (rvU_eq_zero_iff y).mp hy, hvy⟩

private theorem ySet_carrier_eq_radialSet_ratPoint (q : ℚ) {c : ℂ} (hc : c ≠ 0) (γ : ℚ) :
    (ySet A g f q c γ).carrier =
      (radialSet A g f q c (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ)).carrier := by
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc
  ext x
  constructor
  · rintro ⟨a, rfl, hgx, hfx, hvg, -, hratio⟩
    exact ⟨a, rfl, hgx, hfx, hratio, ⟨fun _ => ratVal γ, rfl, hvg.symm⟩⟩
  · rintro ⟨a, rfl, hgx, hfx, hratio, ⟨s, hs, hsg⟩⟩
    have hvg : Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) = (ratVal γ).val := by
      rw [← hsg]
      exact congrArg Subtype.val hs
    have hvf : Values.vfValueHom ((f a).val 0 ^ q.den) = (ratVal γ).val := by
      have hvu : Values.vfValueHom ((ratioMap A g f q a).val 0) = 1 := by
        have h := congrArg Values.vrv hratio
        rw [vrv_rvU, vrv_rvU, hcval] at h
        exact h
      change Values.vfValueHom ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) = 1 at hvu
      have hgp : (g a).val 0 ^ q.num.natAbs ≠ 0 := pow_ne_zero _ hgx
      calc Values.vfValueHom ((f a).val 0 ^ q.den)
          = Values.vfValueHom ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹ *
              ((g a).val 0 ^ q.num.natAbs)) := by
                rw [inv_mul_cancel_right₀ hgp]
        _ = Values.vfValueHom ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) *
              Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) := map_mul _ _ _
        _ = 1 * (ratVal γ).val := by rw [hvu, hvg]
        _ = (ratVal γ).val := one_mul _
    exact ⟨a, rfl, hgx, hfx, hvg, hvf, hratio⟩

/-! ### Roots of `−1`, residue lifting, and `gcd` arithmetic for Lemma 7.3 (b) -/

private theorem mem_negOneRoots_iff {d : ℕ} (hd : 0 < d) (c : ℂ) :
    c ∈ negOneRoots d ↔ c ^ d = -1 := by
  simp only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd]

private theorem rvU_cVF_inj {c₁ c₂ : ℂ} (h : rvU (cVF c₁) = rvU (cVF c₂)) : c₁ = c₂ := by
  by_contra hne
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    have h0 : cVF 0 = 0 := map_zero (ambientComplexFieldHom ambient.e)
    rw [h0, (rvU_eq_zero_iff 0).mpr rfl, rvU_eq_zero_iff] at h
    exact hne ((ambientComplexFieldHom ambient.e).injective (h.trans h0.symm))
  · let C := ambientComplexFieldHom ambient.e
    have hc₂VF : C c₂ ≠ 0 := fun e => hc₂ (C.injective (e.trans (map_zero C).symm))
    have hclose := (DiamondIntegral.Section6.rv_eq_iff_value_close hc₂VF).mp h
    change Values.vfValueHom (C c₂) < Values.vfValueHom (C c₁ - C c₂) at hclose
    rw [← map_sub C, DiamondIntegral.Section8.Milnor.complex_value ambient c₂ hc₂,
      DiamondIntegral.Section8.Milnor.complex_value ambient (c₁ - c₂) (sub_ne_zero.mpr hne)] at hclose
    exact lt_irrefl _ hclose

private theorem exists_negOneRoot_of_rvU_pow_eq_neg_one {d : ℕ} (hd : 0 < d) {u : VFU}
    (hvu : Values.vfValueHom u = 1) (hpow : rvU (u ^ d) = rvU (-1 : VFU)) :
    ∃ c ∈ negOneRoots d, rvU u = rvU (cVF c) := by
  let valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
    Values.presentationValuation (M := 𝕌)
  let cVFHom : ℂ →+* VFU := ambientComplexFieldHom ambient.e
  let Q : Polynomial ℂ := Polynomial.X ^ d + 1
  have hQ : Q ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [Q, zero_pow hd.ne'] at he
  have hvalU_le (x y : VFU) : valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
    (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)
  have hvy : valU u = 1 := by
    apply le_antisymm
    · have h := (hvalU_le u 1).mpr (by rw [map_one, hvu])
      simpa only [map_one] using h
    · have h := (hvalU_le 1 u).mpr (by rw [map_one, hvu])
      simpa only [map_one] using h
  have hval_eval_ne : valU (Polynomial.eval₂ cVFHom u Q) ≠ 1 := by
    have heval : Polynomial.eval₂ cVFHom u Q = u ^ d - (-1 : VFU) := by
      simp [Q, sub_neg_eq_add]
    rw [heval]
    have hclose : Values.vfValueHom (-1 : VFU) < Values.vfValueHom (u ^ d - (-1 : VFU)) :=
      (DiamondIntegral.Section6.rv_eq_iff_value_close (neg_ne_zero.mpr one_ne_zero)).mp hpow
    have hneg1 : Values.vfValueHom (-1 : VFU) = 1 := by
      have h : (-1 : VFU) = cVFHom (-1 : ℂ) := by rw [map_neg, map_one]
      rw [h]
      exact DiamondIntegral.Section8.Milnor.complex_value ambient (-1) (neg_ne_zero.mpr one_ne_zero)
    rw [hneg1] at hclose
    have hlt : valU (u ^ d - (-1 : VFU)) < 1 := by
      rw [← not_le]
      intro hle
      have hle' := (hvalU_le 1 (u ^ d - (-1 : VFU))).mp (by simpa only [map_one] using hle)
      rw [map_one] at hle'
      exact not_le.mpr hclose hle'
    exact hlt.ne
  let cO : ℂ →+* valU.valuationSubring :=
    cVFHom.codRestrict valU.valuationSubring complex_mem_valuationSubring
  let yO : valU.valuationSubring := ⟨u, (Valuation.mem_valuationSubring_iff valU u).mpr hvy.le⟩
  let zO : valU.valuationSubring := Polynomial.eval₂ cO yO Q
  have hzO_val : (zO : VFU) = Polynomial.eval₂ cVFHom u Q := by
    change valU.valuationSubring.subtype (Polynomial.eval₂ cO yO Q) = Polynomial.eval₂ cVFHom u Q
    rw [Polynomial.hom_eval₂]
    rfl
  have hres0 : IsLocalRing.residue valU.valuationSubring zO = 0 := by
    by_contra hres_ne
    exact hval_eval_ne (hzO_val ▸ (CanonicalResidue.residue_nonzero_iff valU zO).mp hres_ne)
  have heval0 : (Q.map cRes).IsRoot (IsLocalRing.residue valU.valuationSubring yO) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    change Polynomial.eval₂ ((IsLocalRing.residue valU.valuationSubring).comp cO)
      (IsLocalRing.residue valU.valuationSubring yO) Q = 0
    rw [← Polynomial.hom_eval₂]
    exact hres0
  have hmem : IsLocalRing.residue valU.valuationSubring yO ∈ (Q.map cRes).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hQ)).mpr heval0
  rw [(IsAlgClosed.splits Q).roots_map cRes, Multiset.mem_map] at hmem
  obtain ⟨c, hc_root, hcy⟩ := hmem
  have hc_mem : c ∈ negOneRoots d := by
    rw [mem_negOneRoots_iff hd]
    have hcr := (Polynomial.mem_roots hQ).mp hc_root
    rw [Polynomial.IsRoot.def] at hcr
    simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hcr
    exact eq_neg_of_add_eq_zero_left hcr
  have htoRV := congrArg SpecialTransformations.Section4.ResiduePurity.residueRV hcy
  rw [residueRV_cRes c] at htoRV
  have hy_rv : SpecialTransformations.Section4.ResiduePurity.residueRV
      (IsLocalRing.residue valU.valuationSubring yO) = rvU u := by
    change CanonicalResidue.toRV valU Values.presentation_compatible
      (IsLocalRing.residue valU.valuationSubring yO) = CanonicalRV.encodedRv u
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction]
    simp only [yO, hvy, ↓reduceIte]
  exact ⟨c, hc_mem, hy_rv.symm.trans htoRV.symm⟩

private theorem rat_num_den_gcd (N M : ℕ+) :
    Nat.gcd N M * ((N : ℚ) / M).num.natAbs = N ∧
      Nat.gcd N M * ((N : ℚ) / M).den = M := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  let p : ℕ := q.num.natAbs
  let r : ℕ := q.den
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hp_cast : (p : ℚ) = q.num := by
    have h : (p : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    exact_mod_cast h
  have hcross_q : (p : ℚ) * (M : ℚ) = (r : ℚ) * (N : ℚ) := by
    have hnum_div : (p : ℚ) / (r : ℚ) = (N : ℚ) / (M : ℚ) := by
      rw [hp_cast]
      exact Rat.num_div_den q
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.ne_zero
    field_simp [hr0, hM0] at hnum_div
    exact hnum_div
  have hcross : p * (M : ℕ) = r * (N : ℕ) := by exact_mod_cast hcross_q
  have hNd : d * ((N : ℕ) / d) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N M)
  have hMd : d * ((M : ℕ) / d) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right N M)
  have hcross' : p * ((M : ℕ) / d) = r * ((N : ℕ) / d) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc d * (p * ((M : ℕ) / d)) = p * (d * ((M : ℕ) / d)) := by ring
      _ = p * M := by rw [hMd]
      _ = r * N := hcross
      _ = r * (d * ((N : ℕ) / d)) := by rw [hNd]
      _ = d * (r * ((N : ℕ) / d)) := by ring
  have hcop_pr : Nat.Coprime p r := q.reduced
  have hcop_NM : Nat.Coprime ((N : ℕ) / d) ((M : ℕ) / d) := Nat.coprime_div_gcd_div_gcd hd
  have hp_eq : p = (N : ℕ) / d := Nat.dvd_antisymm
    (hcop_pr.dvd_of_dvd_mul_left ⟨(M : ℕ) / d, by linarith⟩)
    (hcop_NM.dvd_of_dvd_mul_left ⟨r, by linarith⟩)
  have hr_eq : r = (M : ℕ) / d := Nat.dvd_antisymm
    (hcop_pr.symm.dvd_of_dvd_mul_left ⟨(N : ℕ) / d, by linarith⟩)
    (hcop_NM.symm.dvd_of_dvd_mul_left ⟨p, by linarith⟩)
  exact ⟨by change d * p = N; rw [hp_eq, hNd], by change d * r = M; rw [hr_eq, hMd]⟩

end RadialHelpers

/-- **Lemma 7.3 (a) (radial invariance).** Let `q = p/r ∈ ℚ⁺` and `c ∈ ℂ^×`. There are finitely many
constructible sets `Z_ν` over `ℂ` (the domains of diagonal constructible objects `Zc ν` with the
trivial action: all weights `0`), integers `k_ν ≥ 0` and relatively open rational polyhedral cones
`D_ν ⊆ Γ^{k_ν}` with linear functions `ℓ_ν` positive on `D_ν`, such that

* for every rational polyhedral set `I ⊆ ℚ⁺`,
  `Vol({x ∈ A : g(x) f(x) ≠ 0, rv(U(x)) = c, p v(g(x)) ∈ I}) = χ_b(I) D_q(c)`;
* `D_q(c) = ∑_ν χ_b{t ∈ D_ν : ℓ_ν(t) = 1} [Z_ν(ℂ)] [𝔾_m]^{k_ν}`, with the trivial actions. -/
theorem lemma_7_3_a (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0) :
    ∃ (K : ℕ) (Zc : Fin K → DiagonalConstructible.Object) (k : Fin K → ℕ)
      (D : ∀ ν, Set (Fin (k ν) → GammaU)) (ℓ : ∀ ν, Fin (k ν) → ℤ),
      (∀ ν j, (Zc ν).weights j = 0) ∧
      (∀ ν, IsRelOpenRatCone (D ν)) ∧
      (∀ ν, ∀ t ∈ D ν, 1 < monomial t (ℓ ν)) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I), (∀ s ∈ I, 1 < s 0) →
        VolObj (vfSetObject (mixedToS (radialSet A g f q c I hI))) =
          (chiOf S_base I : KMuHatVar) * dq A g f q c) ∧
      dq A g f q c = ∑ ν, (chiOf S_base {t ∈ D ν | monomial t (ℓ ν) = ratVal 1} : KMuHatVar) *
        dcClass (Zc ν) * torusVar ^ (k ν) := by
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  -- Define `S = {x ∈ A : (rv(g(x)), rv(f(x))) ∈ Ω_{q,c}}` over `ℂ` and `ρ = rv ∘ g^p`.
  let pairRV : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) :=
    gammaGroundRVAppendTargets.comp
      (((rvOfVFMap C_base 1).comp g).pair ((rvOfVFMap C_base 1).comp f))
  have hpairRV_val (a : A) : (pairRV a).val = ![rvU ((g a).val 0), rvU ((f a).val 0)] := by
    funext i
    fin_cases i
    · change Fin.append (Section2.tupleRV 𝕌 (g a).val) (Section2.tupleRV 𝕌 (f a).val)
        (Fin.castAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_left]
      rfl
    · change Fin.append (Section2.tupleRV 𝕌 (g a).val) (Section2.tupleRV 𝕌 (f a).val)
        (Fin.natAdd 1 (0 : Fin 1)) = _
      rw [Fin.append_right]
      rfl
  let S : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) :=
    ⟨{x | ∃ a : A, a.val = x ∧ (pairRV a).val ∈ omegaSet q c},
      pairRV.definable_preimage (omegaSet_definable q c)⟩
  have hS_sub : S.carrier ⊆ A.carrier := by
    rintro _ ⟨a, rfl, _⟩
    exact a.property
  let ρ : GammaGroundMap S (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 1)) :=
    (rvOfVFMap C_base 1).comp ((powMap g q.num.natAbs).restrict hS_sub)
  have hρ_val (s : S) (i : Fin 1) :
      (ρ s).val i = rvU ((g ⟨s.val, hS_sub s.property⟩).val 0 ^ q.num.natAbs) := by
    rw [Subsingleton.elim i 0]
    rfl
  have hS_prop (s : S) :
      ![rvU ((g ⟨s.val, hS_sub s.property⟩).val 0),
        rvU ((f ⟨s.val, hS_sub s.property⟩).val 0)] ∈ omegaSet q c := by
    obtain ⟨a, has, ha⟩ := s.property
    have heq : a = ⟨s.val, hS_sub s.property⟩ := Subtype.ext has
    rw [← heq, ← hpairRV_val a]
    exact ha
  have hρ_ne (s : S) (i : Fin 1) : (ρ s).val i ≠ 0 := by
    rw [hρ_val s i]
    have h := (mem_omegaSet_iff_radial hq hc _ _).mp (hS_prop s)
    exact mt (rvU_eq_zero_iff _).mp (pow_ne_zero _ h.1)
  -- Apply realized cone charts to `(S, ρ)`.
  obtain ⟨K, P, hZne, hreal, hvol⟩ := coneCharts_volume_realized S ρ hρ_ne
  -- Positivity of `ℓ_ν = (P ν).a 0` on `(P ν).D`.
  have hpos : ∀ ν, ∀ t ∈ (P ν).D, 1 < monomial t ((P ν).a 0) := by
    intro ν t ht
    obtain ⟨z, hz⟩ := hZne ν
    obtain ⟨u, hu⟩ := rvUnitTupleValues_surjective (P ν).k t
    let x : Fin ((P ν).m + (P ν).k) → RVU := Fin.append z u
    have hxZ : (P ν).zPart x ∈ (P ν).Z.carrier := by
      have : (P ν).zPart x = z := by
        funext i
        exact Fin.append_left z u i
      rwa [this]
    have hxD : (fun j => vrv ((P ν).uPart x j)) ∈ (P ν).D := by
      have : (fun j => vrv ((P ν).uPart x j)) = t := by
        rw [← hu]
        funext j
        exact congrArg vrv (Fin.append_right z u j)
      rwa [this]
    obtain ⟨s, hs⟩ := hreal ν x hxZ hxD
    have hs0 : (ρ s).val 0 = ((P ν).coord 0 x : RV0U) := congrFun hs 0
    have hv_coord : vrv ((P ν).coord 0 x) = monomial t ((P ν).a 0) := by
      rw [vrv_coneChart_coord (P ν) x hxZ]
      have : (fun j => vrv ((P ν).uPart x j)) = t := by
        rw [← hu]
        funext j
        exact congrArg vrv (Fin.append_right z u j)
      rw [this]
    have hv_rho : 1 < Values.vrv ((ρ s).val 0) := by
      rw [hρ_val s 0, vrv_rvU]
      have h := (mem_omegaSet_iff_radial hq hc _ _).mp (hS_prop s)
      exact (vfValueHom_pos_pow_iff h.1 hp).mpr h.2.2.1
    change (1 : Values.GammaTop (M := 𝕌)) < (monomial t ((P ν).a 0)).val
    rw [← hv_coord]
    change (1 : Values.GammaTop (M := 𝕌)) < Values.vrv ((P ν).coord 0 x : RV0U)
    rwa [← hs0]
  -- Construct trivial-action diagonal constructible objects `Zc ν` for `(P ν).Z`.
  have hZc_ex (ν : Fin K) := exists_trivial_dcObject (P ν).Z (P ν).Z_subset
  let Zc : Fin K → DiagonalConstructible.Object := fun ν => Classical.choose (hZc_ex ν)
  have hZc_wt (ν : Fin K) : ∀ j, (Zc ν).weights j = 0 := (Classical.choose_spec (hZc_ex ν)).1
  have hZc_eq (ν : Fin K) :
      ThetaEquiv (unitRESClass S_context (complexSetToS (P ν).Z)) = dcClass (Zc ν) :=
    (Classical.choose_spec (hZc_ex ν)).2
  let sumTerm : KMuHatVar :=
    ∑ ν, (chiOf S_base {t ∈ (P ν).D | monomial t ((P ν).a 0) = ratVal 1} : KMuHatVar) *
      dcClass (Zc ν) * torusVar ^ (P ν).k
  -- For every rational polyhedral `I ⊆ Γ_{>0}`, `Vol(radialSet I) = χ_b(I) * sumTerm`.
  have hVol_I : ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I), (∀ s ∈ I, 1 < s 0) →
      VolObj (vfSetObject (mixedToS (radialSet A g f q c I hI))) =
        (chiOf S_base I : KMuHatVar) * sumTerm := by
    intro I hI hIpos
    have hIdef := rationalPolyhedral_definable_S hI
    let T_I := rvValueTarget S_base I hIdef
    have hcar : ∀ x, x ∈ (mixedToS (radialSet A g f q c I hI)).carrier ↔
        ∃ s : S, s.val = x ∧ (ρ s).val ∈ T_I.carrier := by
      intro x
      constructor
      · rintro ⟨a, rfl, hgx, hfx, hratio, t, htI, htg⟩
        have hvgp : 1 < Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) := by
          rw [← htg]
          exact hIpos t htI
        have hvg : 1 < Values.vfValueHom ((g a).val 0) :=
          (vfValueHom_pos_pow_iff hgx hp).mp hvgp
        have haΩ : (pairRV a).val ∈ omegaSet q c := by
          rw [hpairRV_val a]
          exact (mem_omegaSet_iff_radial hq hc _ _).mpr ⟨hgx, hfx, hvg, hratio⟩
        let s : S := ⟨a.val, ⟨a, rfl, haΩ⟩⟩
        refine ⟨s, rfl, (mem_rvValueTarget S_base I hIdef _).mpr ⟨t, htI, fun i => ?_⟩⟩
        rw [Subsingleton.elim i 0, hρ_val s 0, vrv_rvU]
        exact htg
      · rintro ⟨s, rfl, hT⟩
        obtain ⟨t, htI, htval⟩ := (mem_rvValueTarget S_base I hIdef _).mp hT
        let a : A := ⟨s.val, hS_sub s.property⟩
        have h := (mem_omegaSet_iff_radial hq hc _ _).mp (hS_prop s)
        refine ⟨a, rfl, h.1, h.2.1, h.2.2.2, t, htI, ?_⟩
        simpa [hρ_val s 0, vrv_rvU] using htval 0
    obtain ⟨V, d, X, heX, hV, hVol⟩ := hvol T_I (mixedToS (radialSet A g f q c I hI)) hcar
    rw [hVol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    let E_I : Set (Fin (P ν).k → GammaU) :=
      {t ∈ (P ν).D | (fun _ : Fin 1 => monomial t ((P ν).a 0)) ∈ I}
    have hEI_def : DiamondIntegral.Section4.GammaOrderLogic.GammaDefinable S_base E_I :=
      DiamondIntegral.Section4.GammaRelationLogic.inter_definable_base S_base _ _
        (relOpenRatCone_definable_S (P ν).D_cone)
        (preimage_monomialTuple_definable S_base hIdef (fun _ => (P ν).a 0))
    have hV_eq : (V ν).carrier =
        {x | (fun i => x (Fin.castAdd (P ν).k i)) ∈ (P ν).Z.carrier ∧
          (fun j => vrv (x (Fin.natAdd (P ν).m j))) ∈ E_I} := by
      rw [hV ν]
      ext x
      change ((P ν).zPart x ∈ (P ν).Z.carrier ∧
          (fun j => vrv ((P ν).uPart x j)) ∈ (P ν).D ∧
          (fun j => ((P ν).coord j x : RV0U)) ∈ T_I.carrier) ↔
        ((P ν).zPart x ∈ (P ν).Z.carrier ∧ (fun j => vrv ((P ν).uPart x j)) ∈ E_I)
      constructor
      · rintro ⟨hz, huD, hT⟩
        obtain ⟨t, htI, htval⟩ := (mem_rvValueTarget S_base I hIdef _).mp hT
        have hteq : t = (fun _ : Fin 1 => monomial (fun j => vrv ((P ν).uPart x j)) ((P ν).a 0)) := by
          funext i
          rw [Subsingleton.elim i 0]
          apply Subtype.ext
          rw [htval 0]
          exact congrArg Subtype.val (vrv_coneChart_coord (P ν) x hz)
        exact ⟨hz, huD, hteq ▸ htI⟩
      · rintro ⟨hz, huD, huI⟩
        refine ⟨hz, huD, (mem_rvValueTarget S_base I hIdef _).mpr
          ⟨fun _ => monomial (fun j => vrv ((P ν).uPart x j)) ((P ν).a 0), huI, fun i => ?_⟩⟩
        rw [Subsingleton.elim i 0]
        exact (congrArg Subtype.val (vrv_coneChart_coord (P ν) x hz)).symm
    obtain ⟨eX⟩ := heX ν
    rw [chartVolume_eq (P ν).Z E_I hEI_def (V ν) hV_eq (X ν) eX, hZc_eq ν,
      chiOf_cone_monomial_preimage (P ν).D (P ν).D_cone ((P ν).a 0) I hI hIpos, Int.cast_mul]
    ring
  -- Take `I = {1}` to identify `sumTerm` with `D_q(c)`.
  have hdq : dq A g f q c = sumTerm := by
    unfold dq
    rw [VolObj_eq_of_carrier_eq_S0 (ySet_carrier_eq_radialSet_ratPoint A g f q hc 1),
      hVol_I (ratPoint 1) (isRationalPolyhedralSet_ratPoint 1)
        (fun s hs => by rw [hs]; exact one_lt_ratVal_iff.mpr one_pos),
      chiOf_ratPoint 1, Int.cast_one, one_mul]
  refine ⟨K, Zc, fun ν => (P ν).k, fun ν => (P ν).D, fun ν => (P ν).a 0,
    hZc_wt, fun ν => (P ν).D_cone, hpos, ?_, hdq⟩
  intro I hI hIpos
  rw [hdq]
  exact hVol_I I hI hIpos

/-- **Lemma 7.3 (a), last assertion.** `Vol(Y^γ_q(c)) = D_q(c)` for every `γ ∈ ℚ⁺`. -/
theorem lemma_7_3_a_gamma (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0) (γ : ℚ) (hγ : 0 < γ) :
    VolObj (vfSetObject (mixedToS (ySet A g f q c γ))) = dq A g f q c := by
  obtain ⟨_, _, _, _, _, _, _, _, hVol, _⟩ := lemma_7_3_a A g f q hq c hc
  rw [VolObj_eq_of_carrier_eq_S0 (ySet_carrier_eq_radialSet_ratPoint A g f q hc γ),
    hVol (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ)
      (fun s hs => by rw [hs]; exact one_lt_ratVal_iff.mpr hγ),
    chiOf_ratPoint γ, Int.cast_one, one_mul]

/-- **Lemma 7.3 (b).** For positive integers `N`, `M`, with `q = N/M` and `d = gcd(N, M)`,
`Ψ̈(B_{N,M}) = ∑_{c^d = −1} D_q(c)`. -/
theorem lemma_7_3_b (N M : ℕ+) :
    psiDdot WeightSeq.oneOne le_rfl (angularInputB A g f N M) =
      ∑ c ∈ negOneRoots (Nat.gcd N M), dq A g f ((N : ℚ) / M) c := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have h1d : (0 : ℚ) < 1 / (d : ℚ) := div_pos one_pos (Nat.cast_pos.mpr hd)
  obtain ⟨hdp, hdr⟩ := rat_num_den_gcd N M
  rw [eq_7_1_b A g f N M]
  let U := vfSetObject (mixedToS (antidiagonalLocus (gPowSlice A g f N M) (fPowSlice A g f N M)))
  let e : Fin (negOneRoots d).card ≃ negOneRoots d := (negOneRoots d).equivFin.symm
  let pieces : Fin (negOneRoots d).card →
      GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
    fun i => mixedToS (ySet A g f q (e i).val (1 / (d : ℚ)))
  -- Pairwise disjointness of the `Y^{1/d}_q(c)` for distinct `c ∈ negOneRoots d`.
  have hdisj : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨a₁, rfl, _, _, _, _, h₁⟩ ⟨a₂, ha, _, _, _, _, h₂⟩
    have haeq : a₂ = a₁ := Subtype.ext ha
    subst haeq
    exact hij (e.injective (Subtype.ext (rvU_cVF_inj (h₁.symm.trans h₂))))
  -- Covering: the antidiagonal locus is the union of the `Y^{1/d}_q(c)`, `c^d = −1`.
  have hcover : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (antidiagonalLocus (gPowSlice A g f N M) (fPowSlice A g f N M)).carrier ↔ _
    rw [antidiagonalLocus_slice_carrier A g f N M]
    have ht_ne : Values.vfValueHom tElem ≠ 0 := by
      rw [← ratVal_one_val, ← Values.infinity_eq_zero]
      exact (ratVal 1).property
    have hpow_rat (y : VFU) (hy : y ≠ 0) :
        Values.vfValueHom (y ^ d) = Values.vfValueHom tElem ↔
          Values.vfValueHom y = (ratVal (1 / (d : ℚ))).val := by
      let γ : GammaU := ⟨Values.vfValueHom y, vfValueHom_ne_infinity hy⟩
      have hγd : Values.vfValueHom (y ^ d) = (γ ^ d).val := vfValueHom_pow_val (γ := γ) rfl d
      rw [hγd, ← ratVal_one_val, ← ratVal_inv_pow d hd]
      constructor
      · intro h
        exact congrArg Subtype.val (gamma_pow_injective hd (Subtype.ext h))
      · intro h
        exact congrArg (fun z : GammaU => (z ^ d).val) (Subtype.ext h)
    constructor
    · rintro ⟨a, rfl, hvgN, hvfM, hanti⟩
      have hgx : (g a).val 0 ≠ 0 := fun h => ht_ne (by
        rw [← hvgN, h, zero_pow N.ne_zero, map_zero])
      have hfx : (f a).val 0 ≠ 0 := fun h => ht_ne (by
        rw [← hvfM, h, zero_pow M.ne_zero, map_zero])
      have hgp_pow : ((g a).val 0 ^ q.num.natAbs) ^ d = (g a).val 0 ^ (N : ℕ) := by
        rw [← pow_mul, mul_comm, hdp]
      have hfr_pow : ((f a).val 0 ^ q.den) ^ d = (f a).val 0 ^ (M : ℕ) := by
        rw [← pow_mul, mul_comm, hdr]
      have hvg : Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) = (ratVal (1 / (d : ℚ))).val :=
        (hpow_rat _ (pow_ne_zero _ hgx)).mp (hgp_pow.symm ▸ hvgN)
      have hvf : Values.vfValueHom ((f a).val 0 ^ q.den) = (ratVal (1 / (d : ℚ))).val :=
        (hpow_rat _ (pow_ne_zero _ hfx)).mp (hfr_pow.symm ▸ hvfM)
      let u : VFU := (ratioMap A g f q a).val 0
      have hu_def : u = (f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹ := rfl
      have hvu : Values.vfValueHom u = 1 := by
        have hgp : (g a).val 0 ^ q.num.natAbs ≠ 0 := pow_ne_zero _ hgx
        have hmul : Values.vfValueHom u * Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) =
            Values.vfValueHom ((f a).val 0 ^ q.den) := by
          rw [← map_mul, hu_def, inv_mul_cancel_right₀ hgp]
        rw [hvg, hvf] at hmul
        have hrat_ne : (ratVal (1 / (d : ℚ))).val ≠ 0 := by
          rw [← Values.infinity_eq_zero]
          exact (ratVal (1 / (d : ℚ))).property
        exact mul_right_cancel₀ hrat_ne (hmul.trans (one_mul _).symm)
      have hud : u ^ d = (f a).val 0 ^ (M : ℕ) * ((g a).val 0 ^ (N : ℕ))⁻¹ := by
        rw [hu_def, mul_pow, inv_pow, hgp_pow, hfr_pow]
      have hrv_pow : rvU (u ^ d) = rvU (-1 : VFU) := by
        have hanti' : rvU ((g a).val 0 ^ (N : ℕ)) = rvU (-1 : VFU) * rvU ((f a).val 0 ^ (M : ℕ)) :=
          hanti
        have hinvg : rvU ((g a).val 0 ^ (N : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹) = 1 := by
          rw [← rvU_mul, mul_inv_cancel₀ (pow_ne_zero _ hgx), rvU_one]
        have hneg1sq : rvU (-1 : VFU) * rvU (-1 : VFU) = 1 := by
          rw [← rvU_mul, neg_one_mul, neg_neg, rvU_one]
        calc rvU (u ^ d)
            = rvU ((f a).val 0 ^ (M : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹) := by
                rw [hud, rvU_mul]
          _ = (rvU (-1 : VFU) * rvU (-1 : VFU)) *
                (rvU ((f a).val 0 ^ (M : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by
                rw [hneg1sq, one_mul]
          _ = rvU (-1 : VFU) * ((rvU (-1 : VFU) * rvU ((f a).val 0 ^ (M : ℕ))) *
                rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by
                simp only [mul_assoc]
          _ = rvU (-1 : VFU) * (rvU ((g a).val 0 ^ (N : ℕ)) *
                rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by rw [← hanti']
          _ = rvU (-1 : VFU) := by rw [hinvg, mul_one]
      obtain ⟨c, hc_mem, hrc⟩ := exists_negOneRoot_of_rvU_pow_eq_neg_one hd hvu hrv_pow
      refine ⟨e.symm ⟨c, hc_mem⟩, ?_⟩
      change a.val ∈ (ySet A g f q (e (e.symm ⟨c, hc_mem⟩)).val (1 / (d : ℚ))).carrier
      rw [e.apply_symm_apply]
      exact ⟨a, rfl, hgx, hfx, hvg, hvf, hrc⟩
    · rintro ⟨i, a, rfl, hgx, hfx, hvg, hvf, hrc⟩
      have hcd : (e i).val ^ d = -1 := (mem_negOneRoots_iff hd _).mp (e i).property
      have hgp_pow : ((g a).val 0 ^ q.num.natAbs) ^ d = (g a).val 0 ^ (N : ℕ) := by
        rw [← pow_mul, mul_comm, hdp]
      have hfr_pow : ((f a).val 0 ^ q.den) ^ d = (f a).val 0 ^ (M : ℕ) := by
        rw [← pow_mul, mul_comm, hdr]
      have hvgN : Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem := by
        rw [← hgp_pow]
        exact (hpow_rat _ (pow_ne_zero _ hgx)).mpr hvg
      have hvfM : Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem := by
        rw [← hfr_pow]
        exact (hpow_rat _ (pow_ne_zero _ hfx)).mpr hvf
      have hrv_pow : rvU (((ratioMap A g f q a).val 0) ^ d) = rvU (-1 : VFU) := by
        rw [rvU_pow, hrc, ← rvU_pow, ← map_pow (ambientComplexFieldHom ambient.e), hcd,
          map_neg, map_one]
      have hud : ((ratioMap A g f q a).val 0) ^ d =
          (f a).val 0 ^ (M : ℕ) * ((g a).val 0 ^ (N : ℕ))⁻¹ := by
        change ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) ^ d = _
        rw [mul_pow, inv_pow, hgp_pow, hfr_pow]
      have hanti : Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) =
          rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (M : ℕ))) := by
        change rvU ((g a).val 0 ^ (N : ℕ)) = rvU (-1 : VFU) * rvU ((f a).val 0 ^ (M : ℕ))
        have hinvg : rvU (((g a).val 0 ^ (N : ℕ))⁻¹) * rvU ((g a).val 0 ^ (N : ℕ)) = 1 := by
          rw [← rvU_mul, inv_mul_cancel₀ (pow_ne_zero _ hgx), rvU_one]
        have hneg1sq : rvU (-1 : VFU) * rvU (-1 : VFU) = 1 := by
          rw [← rvU_mul, neg_one_mul, neg_neg, rvU_one]
        calc rvU ((g a).val 0 ^ (N : ℕ))
            = (rvU (-1 : VFU) * rvU (-1 : VFU)) * rvU ((g a).val 0 ^ (N : ℕ)) := by
                rw [hneg1sq, one_mul]
          _ = rvU (-1 : VFU) * (rvU (-1 : VFU) * rvU ((g a).val 0 ^ (N : ℕ))) := by rw [mul_assoc]
          _ = rvU (-1 : VFU) * (rvU (((ratioMap A g f q a).val 0) ^ d) *
                rvU ((g a).val 0 ^ (N : ℕ))) := by rw [hrv_pow]
          _ = rvU (-1 : VFU) * (rvU ((f a).val 0 ^ (M : ℕ)) *
                (rvU (((g a).val 0 ^ (N : ℕ))⁻¹) * rvU ((g a).val 0 ^ (N : ℕ)))) := by
                rw [hud, rvU_mul, mul_assoc]
          _ = rvU (-1 : VFU) * rvU ((f a).val 0 ^ (M : ℕ)) := by rw [hinvg, mul_one]
      exact ⟨a, rfl, hvgN, hvfM, hanti⟩
  -- Apply finite partition additivity of `Vol` and Lemma 7.3 (a) at `γ = 1/d`.
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hdisj hcover, map_sum]
  calc ∑ i : Fin (negOneRoots d).card, VolObj (vfSetObject (pieces i))
      = ∑ i : Fin (negOneRoots d).card, dq A g f q (e i).val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne0 : (e i).val ≠ 0 := by
            intro h0
            have hcd := (mem_negOneRoots_iff hd _).mp (e i).property
            rw [h0, zero_pow hd.ne'] at hcd
            exact one_ne_zero (neg_eq_zero.mp hcd.symm)
          exact lemma_7_3_a_gamma A g f q hq (e i).val hne0 (1 / (d : ℚ)) h1d
    _ = ∑ c : negOneRoots d, dq A g f q c.val :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ c ∈ negOneRoots d, dq A g f q c := Finset.sum_coe_sort (negOneRoots d) _

end AllExponent.Section7
