import AllExponentSection5.Walls

/-! # Section 5.1: slices of open orthants

For nonnegative integral weights `α, β ∈ ℕ^k` (the values on the generators `e_j` of the open orthant
`Γ_{>0}^k` of the two value functions, as in the proof of Proposition 5.1) put

  `D_s = {t ∈ Γ_{>0}^k : α · t = 1, β · t = s}` (`orthantSlice α β 1 s`).

The function `s ↦ χ_b(D_s)` is constant on the rational points of each open interval between
consecutive points of `{0} ∪ W ∪ {∞}`, where `W = {β_j / α_j : α_j β_j > 0}` is the set of column
slopes (`orthantWalls`): `orthantSlice_chi_constant`. The same holds for
`s ↦ χ_b{t ∈ Γ_{>0}^k : α · t = 1/s, β · t = 1}` (`orthantSlice_inv_chi_constant`), the slice used
for `A_f`.

This is the cone computation of the paper's proof of Proposition 5.1 (a), for one open orthant. The
sign (5.3) appears only in a private helper, for rank `2`, and (5.2) is not formalized. Proposition
5.1 is proved through Lemma 4.5 instead (`Walls`), so no other module uses this one. -/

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

/-- `{t ∈ Γ_{>0}^k : α · t = x, β · t = y}` for `α, β ∈ ℤ^k` and `x, y ∈ ℚ` (in the multiplicative
notation of `Γ`, `α · t` is the monomial `∏ t_j^{α_j}`). -/
def orthantSlice {k : ℕ} (α β : Fin k → ℤ) (x y : ℚ) : Set (Fin k → GammaU) :=
  {t | (∀ j, 1 < t j) ∧ monomial t α = ratVal x ∧ monomial t β = ratVal y}

/-- The column slopes `{β_j / α_j : α_j β_j > 0}`. -/
def orthantWalls {k : ℕ} (α β : Fin k → ℕ) : Finset ℚ :=
  (Finset.univ.filter (fun j => 0 < α j * β j)).image (fun j => (β j : ℚ) / α j)

section OrthantChiHelpers

open DiamondIntegral.Section4
open DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.PuiseuxValues (one_lt_uniformizerValue)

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

private theorem monomial_map_definable (B : Base (M := 𝕌)) {n : ℕ} (a : Fin n → ℤ) :
    GammaDefinableMaps.MapDefinable B
      (fun s : Fin n → GammaU => monomial s a) := by
  have h := gammaProd_map_definable B Finset.univ
    (fun k (s : Fin n → GammaU) => qpow (s k) (a k : ℚ)) fun k _ =>
      qpow_map_definable B _ (GammaDefinableMaps.projection_definable B k) (a k : ℚ)
  convert h using 1
  funext s
  simp only [monomial, qpow_intCast]

private theorem orthantSlice_definable {k : ℕ} (a b : Fin k → ℤ) (x y : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (orthantSlice a b x y) := by
  have hpos : GammaOrderLogic.GammaDefinable S_base {t : Fin k → GammaU | ∀ j, 1 < t j} := by
    have hset : {t : Fin k → GammaU | ∀ j, 1 < t j} =
        ⋂ j : Fin k, {t : Fin k → GammaU | 1 < t j} := by
      ext t; simp
    rw [hset]
    refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun j => ?_
    exact GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
        (GammaGroupNames.one_definable_base S_base))
      (GammaDefinableMaps.projection_definable S_base j)
  have hax : GammaOrderLogic.GammaDefinable S_base
      {t : Fin k → GammaU | monomial t a = ratVal x} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base a)
      (GammaDefinableMaps.constant_definable S_base (ratVal x) (ratVal_closure_S x))
  have hby : GammaOrderLogic.GammaDefinable S_base
      {t : Fin k → GammaU | monomial t b = ratVal y} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base b)
      (GammaDefinableMaps.constant_definable S_base (ratVal y) (ratVal_closure_S y))
  have hset : orthantSlice a b x y =
      ({t : Fin k → GammaU | ∀ j, 1 < t j} ∩
        {t : Fin k → GammaU | monomial t a = ratVal x}) ∩
      {t : Fin k → GammaU | monomial t b = ratVal y} := by
    ext t
    simp [orthantSlice, and_assoc]
  rw [hset]
  exact GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.inter_definable_base S_base _ _ hpos hax) hby

private theorem tVal_hull_pos : (0 : Hull GammaU) < ι tVal :=
  pos_ι_of_one_lt (one_lt_uniformizerValue ambient)

private theorem ι_monomial {k : ℕ} (t : Fin k → GammaU) (a : Fin k → ℤ) :
    ι (monomial t a) = ∑ j : Fin k, (a j : ℚ) • ι (t j) := by
  simp only [monomial, ι_prod, ι_zpow_rat]

private theorem ι_monomial_nat {k : ℕ} (t : Fin k → GammaU) (a : Fin k → ℕ) :
    ι (monomial t (fun j => (a j : ℤ))) = ∑ j : Fin k, (a j : ℚ) • ι (t j) := by
  simp only [ι_monomial, Int.cast_natCast]

private theorem ι_ratVal (q : ℚ) : ι (ratVal q) = q • ι tVal :=
  ι_qpow tVal q

private theorem hull_smul_pos_iff {q : ℚ} {v : Hull GammaU} (hv : 0 < v) :
    0 < q • v ↔ 0 < q := by
  rw [← zero_smul ℚ v]
  exact smul_lt_smul_iff_of_pos_right hv

private theorem hull_smul_nonneg_iff {q : ℚ} {v : Hull GammaU} (hv : 0 < v) :
    0 ≤ q • v ↔ 0 ≤ q := by
  rw [← zero_smul ℚ v]
  exact smul_le_smul_iff_of_pos_right hv

private theorem hull_smul_eq_iff {q₁ q₂ : ℚ} {v : Hull GammaU} (hv : 0 < v) :
    q₁ • v = q₂ • v ↔ q₁ = q₂ := by
  constructor
  · intro h
    exact le_antisymm
      ((smul_le_smul_iff_of_pos_right hv).mp h.le)
      ((smul_le_smul_iff_of_pos_right hv).mp h.ge)
  · intro h; rw [h]

private theorem hull_neg_smul (q : ℚ) (v : Hull GammaU) :
    (-q) • v = -(q • v) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_smul, neg_add_cancel, zero_smul]

private theorem hull_sub_smul (q₁ q₂ : ℚ) (v : Hull GammaU) :
    (q₁ - q₂) • v = q₁ • v - q₂ • v := by
  rw [sub_eq_add_neg, add_smul, hull_neg_smul, ← sub_eq_add_neg]

private theorem hull_smul_pos_of_pos {q : ℚ} (hq : 0 < q) {v : Hull GammaU} :
    0 < q • v ↔ 0 < v := by
  constructor
  · intro h
    by_contra hv
    push Not at hv
    rcases hv.eq_or_lt with rfl | hlt
    · simp at h
    · have h1 : 0 < q • (-v) := (hull_smul_pos_iff (neg_pos.mpr hlt)).mpr hq
      have h2 := add_pos h h1
      rw [smul_neg, add_neg_cancel] at h2
      exact lt_irrefl _ h2
  · intro hv
    exact (hull_smul_pos_iff hv).mpr hq

/-- If some column `(α_j, β_j)` is `(0, 0)`, the coordinate `t_j` varies freely in `(0, ∞)`,
so `χ_b(D_s) = 0`. -/
private theorem chiOf_orthantSlice_eq_zero_of_zero_col {k : ℕ} (α β : Fin k → ℕ)
    (hzero : ∃ j₀ : Fin k, α j₀ = 0 ∧ β j₀ = 0) (x y : ℚ) :
    chiOf S_base (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) x y) = 0 := by
  obtain ⟨j₀, hα0, hβ0⟩ := hzero
  cases k with
  | zero => exact Fin.elim0 j₀
  | succ m =>
    let αZ : Fin (m + 1) → ℤ := fun j => (α j : ℤ)
    let βZ : Fin (m + 1) → ℤ := fun j => (β j : ℤ)
    let D := orthantSlice αZ βZ x y
    have hD : GammaOrderLogic.GammaDefinable S_base D := orthantSlice_definable αZ βZ x y
    let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap (0 : Fin (m + 1)) j₀
    let α' : Fin m → ℤ := fun i => αZ (π i.succ)
    let β' : Fin m → ℤ := fun i => βZ (π i.succ)
    let D' := orthantSlice α' β' x y
    have hD' : GammaOrderLogic.GammaDefinable S_base D' := orthantSlice_definable α' β' x y
    have hRay : GammaOrderLogic.GammaDefinable S_base
        (GammaCounterweightedRay.positiveRay (M := 𝕌)) :=
      GammaCounterweightedRay.positiveRay_definable S_base
    have hmem : ∀ z : Fin (m + 1) → GammaU,
        z ∘ π ∈ D ↔
          z ∘ FiniteTupleBlocks.headIndex m 1 ∈ GammaCounterweightedRay.positiveRay (M := 𝕌) ∧
          z ∘ FiniteTupleBlocks.tailIndex m 1 ∈ D' := by
      intro z
      have hhead : z ∘ FiniteTupleBlocks.headIndex m 1 ∈
          GammaCounterweightedRay.positiveRay (M := 𝕌) ↔ 1 < z 0 := Iff.rfl
      have htail : z ∘ FiniteTupleBlocks.tailIndex m 1 = fun i : Fin m => z i.succ := rfl
      have hpos_iff : (∀ j : Fin (m + 1), 1 < z (π j)) ↔ (1 < z 0 ∧ ∀ i : Fin m, 1 < z i.succ) := by
        constructor
        · intro h
          refine ⟨?_, fun i => ?_⟩
          · simpa [π] using h j₀
          · simpa [π] using h (π i.succ)
        · rintro ⟨h0, hs⟩ j
          exact Fin.cases h0 hs (π j)
      have hmon : ∀ (γ : Fin (m + 1) → ℕ), γ j₀ = 0 →
          monomial (z ∘ π) (fun j => (γ j : ℤ)) =
            monomial (fun i : Fin m => z i.succ) (fun i => (γ (π i.succ) : ℤ)) := by
        intro γ hγ0
        unfold monomial
        dsimp only [Function.comp_apply]
        have hcomp : (∏ j : Fin (m + 1), (z (π j)) ^ (γ j : ℤ)) =
            ∏ j : Fin (m + 1), (z j) ^ (γ (π j) : ℤ) := by
          refine Fintype.prod_equiv π _ _ fun j => ?_
          simp [π]
        rw [hcomp, Fin.prod_univ_succ]
        have h0 : π 0 = j₀ := Equiv.swap_apply_left 0 j₀
        simp [h0, hγ0]
      rw [hhead, htail]
      change ((∀ j : Fin (m + 1), 1 < z (π j)) ∧
          monomial (z ∘ π) (fun j => (α j : ℤ)) = ratVal x ∧
          monomial (z ∘ π) (fun j => (β j : ℤ)) = ratVal y) ↔
        1 < z 0 ∧
          ((∀ i : Fin m, 1 < z i.succ) ∧
            monomial (fun i : Fin m => z i.succ) (fun i => (α (π i.succ) : ℤ)) = ratVal x ∧
            monomial (fun i : Fin m => z i.succ) (fun i => (β (π i.succ) : ℤ)) = ratVal y)
      rw [hpos_iff, hmon α hα0, hmon β hβ0]
      tauto
    have hfam :
        GammaCoordinatePullback.pullback S_base π (GammaIndicators.indicatorFamily S_base D hD) =
          GammaProductFamilies.productFamily S_base
            (GammaIndicators.indicatorFamily S_base GammaCounterweightedRay.positiveRay hRay)
            (GammaIndicators.indicatorFamily S_base D' hD') := by
      apply Subtype.ext
      funext z
      change (if z ∘ π ∈ D then (1 : ℤ) else 0) =
        (if z ∘ FiniteTupleBlocks.headIndex m 1 ∈ GammaCounterweightedRay.positiveRay (M := 𝕌)
          then (1 : ℤ) else 0) *
        (if z ∘ FiniteTupleBlocks.tailIndex m 1 ∈ D' then (1 : ℤ) else 0)
      rw [hmem z]
      by_cases h1 : z ∘ FiniteTupleBlocks.headIndex m 1 ∈
          GammaCounterweightedRay.positiveRay (M := 𝕌) <;>
        by_cases h2 : z ∘ FiniteTupleBlocks.tailIndex m 1 ∈ D' <;> simp [h1, h2]
    rw [chiOf_S D hD]
    change GammaIteratedIntegral.integrateAll S_context.model00 S_context.uncountable.le
      S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded
      (m + 1) (GammaIndicators.indicatorFamily S_base D hD) = 0
    rw [← GammaFubiniPermutation.integrateAll_permutation S_context.model00 S_context.uncountable.le
      S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded
      DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.nontrivial_definable_gamma (m + 1) π (GammaIndicators.indicatorFamily S_base D hD)]
    rw [hfam, GammaProductFamilies.integrateAll_product]
    have hray0 :
        GammaIteratedIntegral.integrateAll S_context.model00 S_context.uncountable.le
          S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded 1
          (GammaIndicators.indicatorFamily S_base GammaCounterweightedRay.positiveRay hRay) = 0 :=
      eq_2_2_positive_ray S_context
    rw [hray0, zero_mul]

/-- If the matrix `(α, β)` has rank at most `1`, then `D_s = ∅` for every `s ∈ ℚ⁺ ∖ W`. -/
private theorem orthantSlice_eq_empty_of_rank_le_one {k : ℕ} (α β : Fin k → ℕ)
    (hrank : ∀ i j : Fin k, α i * β j = α j * β i)
    {s : ℚ} (hs : 0 < s) (hsW : s ∉ orthantWalls α β) :
    orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hα, hβ⟩
  have hα' : ∑ j : Fin k, (α j : ℚ) • ι (t j) = (1 : ℚ) • ι tVal := by
    rw [← ι_monomial_nat, hα, ι_ratVal]
  have hβ' : ∑ j : Fin k, (β j : ℚ) • ι (t j) = s • ι tVal := by
    rw [← ι_monomial_nat, hβ, ι_ratVal]
  have hi : ∃ i : Fin k, 0 < α i := by
    by_contra h
    push Not at h
    have h0 : ∑ j : Fin k, (α j : ℚ) • ι (t j) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Nat.le_zero.mp (h j)]
    rw [h0, one_smul] at hα'
    exact tVal_hull_pos.ne hα'
  have hj : ∃ j : Fin k, 0 < β j := by
    by_contra h
    push Not at h
    have h0 : ∑ j : Fin k, (β j : ℚ) • ι (t j) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Nat.le_zero.mp (h j)]
    rw [h0] at hβ'
    exact ((hull_smul_pos_iff tVal_hull_pos).mpr hs).ne hβ'
  obtain ⟨i, hi_pos⟩ := hi
  obtain ⟨j', hj'_pos⟩ := hj
  have hβi_pos : 0 < β i := by
    have hmul : 0 < α i * β j' := Nat.mul_pos hi_pos hj'_pos
    rw [hrank i j'] at hmul
    exact Nat.pos_of_mul_pos_left hmul
  have hmemW : (β i : ℚ) / (α i : ℚ) ∈ orthantWalls α β := by
    simp only [orthantWalls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, Nat.mul_pos hi_pos hβi_pos, rfl⟩
  have heq : ((α i : ℚ) * s) • ι tVal = (β i : ℚ) • ι tVal := by
    rw [mul_smul, ← hβ', Finset.smul_sum]
    calc
      ∑ j : Fin k, (α i : ℚ) • (β j : ℚ) • ι (t j)
          = ∑ j : Fin k, (β i : ℚ) • (α j : ℚ) • ι (t j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, smul_smul]
            congr 1
            exact_mod_cast (hrank i j).trans (mul_comm (α j) (β i))
      _ = (β i : ℚ) • ∑ j : Fin k, (α j : ℚ) • ι (t j) := by rw [← Finset.smul_sum]
      _ = (β i : ℚ) • ι tVal := by rw [hα', one_smul]
  have hs_eq : (α i : ℚ) * s = (β i : ℚ) := (hull_smul_eq_iff tVal_hull_pos).mp heq
  have hαi_ne : (α i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi_pos.ne'
  have hs_div : s = (β i : ℚ) / (α i : ℚ) := by
    field_simp [hαi_ne]
    linarith
  exact hsW (hs_div ▸ hmemW)

/-- When `(α, β)` has rank `2` and `s > 0`, `D_s` is nonempty iff `β_j - s α_j` takes both strictly
positive and strictly negative values. -/
private theorem orthantSlice_nonempty_iff_of_rank_two {k : ℕ} (α β : Fin k → ℕ)
    (hrank : ∃ j₁ j₂ : Fin k, α j₁ * β j₂ ≠ α j₂ * β j₁) {s : ℚ} (hs : 0 < s) :
    (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s).Nonempty ↔
      (∃ j : Fin k, 0 < (β j : ℚ) - s * (α j : ℚ)) ∧
      (∃ j : Fin k, (β j : ℚ) - s * (α j : ℚ) < 0) := by
  let c : Fin k → ℚ := fun j => (β j : ℚ) - s * (α j : ℚ)
  constructor
  · rintro ⟨t, htpos, hα, hβ⟩
    have hα' : ∑ j : Fin k, (α j : ℚ) • ι (t j) = (1 : ℚ) • ι tVal := by
      rw [← ι_monomial_nat, hα, ι_ratVal]
    have hβ' : ∑ j : Fin k, (β j : ℚ) • ι (t j) = s • ι tVal := by
      rw [← ι_monomial_nat, hβ, ι_ratVal]
    have hsum0 : ∑ j : Fin k, c j • ι (t j) = 0 := by
      have hsub : ∑ j : Fin k, c j • ι (t j) =
          (∑ j : Fin k, (β j : ℚ) • ι (t j)) - s • (∑ j : Fin k, (α j : ℚ) • ι (t j)) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c]
        rw [hull_sub_smul, smul_smul]
      rw [hsub, hβ', hα', one_smul, sub_self]
    have hnot_all_zero : ¬ ∀ j : Fin k, c j = 0 := by
      intro hall
      obtain ⟨j₁, j₂, hne⟩ := hrank
      have h1 : (β j₁ : ℚ) = s * (α j₁ : ℚ) := sub_eq_zero.mp (hall j₁)
      have h2 : (β j₂ : ℚ) = s * (α j₂ : ℚ) := sub_eq_zero.mp (hall j₂)
      have heqQ : (α j₁ : ℚ) * (β j₂ : ℚ) = (α j₂ : ℚ) * (β j₁ : ℚ) := by
        rw [h1, h2]; ring
      exact hne (by exact_mod_cast heqQ)
    constructor
    · by_contra hle
      push Not at hle
      apply hnot_all_zero
      intro j
      by_contra hcj
      have hlt : c j < 0 := lt_of_le_of_ne (hle j) hcj
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), c i • ι (t i) ≤ (0 : Hull GammaU) :=
        fun i _ => by
          have hneg : (0 : Hull GammaU) ≤ (-c i) • ι (t i) :=
            (hull_smul_nonneg_iff (pos_ι_of_one_lt (htpos i))).mpr (neg_nonneg.mpr (hle i))
          rw [hull_neg_smul] at hneg
          exact neg_nonneg.mp hneg
      have h2 : c j • ι (t j) < (0 : Hull GammaU) := by
        have hneg : (0 : Hull GammaU) < (-c j) • ι (t j) :=
          (hull_smul_pos_iff (pos_ι_of_one_lt (htpos j))).mpr (neg_pos.mpr hlt)
        rw [hull_neg_smul] at hneg
        exact neg_pos.mp hneg
      have hsum_lt : ∑ i : Fin k, c i • ι (t i) < ∑ _i : Fin k, (0 : Hull GammaU) :=
        Finset.sum_lt_sum h1 ⟨j, Finset.mem_univ j, h2⟩
      rw [Finset.sum_const_zero, hsum0] at hsum_lt
      exact lt_irrefl _ hsum_lt
    · by_contra hge
      push Not at hge
      apply hnot_all_zero
      intro j
      by_contra hcj
      have hgt : 0 < c j := lt_of_le_of_ne (hge j) (Ne.symm hcj)
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : Hull GammaU) ≤ c i • ι (t i) :=
        fun i _ => (hull_smul_nonneg_iff (pos_ι_of_one_lt (htpos i))).mpr (hge i)
      have h2 : (0 : Hull GammaU) < c j • ι (t j) :=
        (hull_smul_pos_iff (pos_ι_of_one_lt (htpos j))).mpr hgt
      have hsum_gt : ∑ _i : Fin k, (0 : Hull GammaU) < ∑ i : Fin k, c i • ι (t i) :=
        Finset.sum_lt_sum h1 ⟨j, Finset.mem_univ j, h2⟩
      rw [Finset.sum_const_zero, hsum0] at hsum_gt
      exact lt_irrefl _ hsum_gt
  · rintro ⟨⟨jPos, hjPos⟩, ⟨jNeg, hjNeg⟩⟩
    have hne : jPos ≠ jNeg := fun h => by subst h; linarith
    let S : Finset (Fin k) := (Finset.univ.erase jPos).erase jNeg
    let R : ℚ := ∑ j ∈ S, c j
    let q' : Fin k → ℚ := fun j =>
      if j = jPos then (|R| + 1 - R) / c jPos
      else if j = jNeg then (|R| + 1) / (-c jNeg)
      else 1
    have hq'_pos : ∀ j : Fin k, 0 < q' j := by
      intro j
      dsimp only [q']
      split_ifs with h1 h2
      · exact div_pos (by linarith [le_abs_self R]) hjPos
      · exact div_pos (by linarith [abs_nonneg R]) (neg_pos.mpr hjNeg)
      · exact zero_lt_one
    have hαjNeg_pos : 0 < (α jNeg : ℚ) := by
      have hβnonneg : (0 : ℚ) ≤ (β jNeg : ℚ) := Nat.cast_nonneg _
      nlinarith
    let A : ℚ := ∑ j : Fin k, (α j : ℚ) * q' j
    have hA_pos : 0 < A := by
      have hterm : 0 < (α jNeg : ℚ) * q' jNeg := mul_pos hαjNeg_pos (hq'_pos jNeg)
      have hle : (α jNeg : ℚ) * q' jNeg ≤ A :=
        Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hq'_pos j).le)
          (Finset.mem_univ jNeg)
      linarith
    have hsum_c : ∑ j : Fin k, c j * q' j = 0 := by
      have hjNeg_mem : jNeg ∈ Finset.univ.erase jPos :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jNeg⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPos),
          ← Finset.add_sum_erase _ _ hjNeg_mem]
      have hS_eq : ∑ j ∈ S, c j * q' j = R := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : j ≠ jNeg := (Finset.mem_erase.mp hj).1
        have h2 : j ≠ jPos := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [q', h1, h2]
      have hpos_val : c jPos * q' jPos = |R| + 1 - R := by
        simp only [q', ↓reduceIte]
        exact mul_div_cancel₀ _ hjPos.ne'
      have hneg_val : c jNeg * q' jNeg = -(|R| + 1) := by
        simp only [q', hne.symm, ↓reduceIte]
        have hne' : c jNeg ≠ 0 := hjNeg.ne
        field_simp [hne']
      change c jPos * q' jPos + (c jNeg * q' jNeg + ∑ j ∈ S, c j * q' j) = 0
      rw [hpos_val, hneg_val, hS_eq]
      ring
    refine ⟨fun j => ratVal (q' j / A), ?_, ?_, ?_⟩
    · intro j
      rw [← ι_lt_iff, ι_one, ι_ratVal, hull_smul_pos_iff tVal_hull_pos]
      exact div_pos (hq'_pos j) hA_pos
    · apply ι_injective
      rw [ι_monomial_nat, ι_ratVal]
      have h1 : ∑ j : Fin k, (α j : ℚ) • ι (ratVal (q' j / A)) =
          (∑ j : Fin k, (α j : ℚ) * (q' j / A)) • ι tVal := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by rw [ι_ratVal, smul_smul]
      rw [h1]
      congr 1
      calc
        ∑ j : Fin k, (α j : ℚ) * (q' j / A)
            = (∑ j : Fin k, (α j : ℚ) * q' j) / A := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := div_self hA_pos.ne'
    · apply ι_injective
      rw [ι_monomial_nat, ι_ratVal]
      have h1 : ∑ j : Fin k, (β j : ℚ) • ι (ratVal (q' j / A)) =
          (∑ j : Fin k, (β j : ℚ) * (q' j / A)) • ι tVal := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by rw [ι_ratVal, smul_smul]
      rw [h1]
      congr 1
      have hβ_sum : ∑ j : Fin k, (β j : ℚ) * q' j = s * A := by
        have hdiff : (∑ j : Fin k, (β j : ℚ) * q' j) - s * A = ∑ j : Fin k, c j * q' j := by
          dsimp only [A, c]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      calc
        ∑ j : Fin k, (β j : ℚ) * (q' j / A)
            = (∑ j : Fin k, (β j : ℚ) * q' j) / A := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (s * A) / A := by rw [hβ_sum]
        _ = s := mul_div_cancel_right₀ s hA_pos.ne'

/-- On the rational points of each open interval between consecutive points of `{0} ∪ W ∪ {∞}`, the
sign of `β_j - s α_j` is constant for every column `j`. -/
private theorem slope_sign_iff_off_walls {k : ℕ} (α β : Fin k → ℕ)
    {s s' : ℚ} (hs : 0 < s) (hs' : 0 < s')
    (hsW : s ∉ orthantWalls α β) (hs'W : s' ∉ orthantWalls α β)
    (hord : ∀ w ∈ orthantWalls α β, s < w ↔ s' < w) (j : Fin k) :
    (0 < (β j : ℚ) - s * (α j : ℚ) ↔ 0 < (β j : ℚ) - s' * (α j : ℚ)) ∧
    ((β j : ℚ) - s * (α j : ℚ) < 0 ↔ (β j : ℚ) - s' * (α j : ℚ) < 0) := by
  by_cases hα : α j = 0
  · simp [hα]
  · by_cases hβ : β j = 0
    · have hα_pos : (0 : ℚ) < (α j : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
      have h1 : (0 : ℚ) - s * (α j : ℚ) < 0 := by nlinarith
      have h2 : (0 : ℚ) - s' * (α j : ℚ) < 0 := by nlinarith
      simp only [hβ, Nat.cast_zero]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => h2, fun _ => h1⟩⟩
    · have hα_pos : (0 : ℚ) < (α j : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
      have hβ_pos : 0 < β j := Nat.pos_of_ne_zero hβ
      let w : ℚ := (β j : ℚ) / (α j : ℚ)
      have hw : w ∈ orthantWalls α β := by
        simp only [orthantWalls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, Nat.mul_pos (Nat.pos_of_ne_zero hα) hβ_pos, rfl⟩
      have hpos_iff : ∀ r : ℚ, 0 < (β j : ℚ) - r * (α j : ℚ) ↔ r < w := fun r => by
        dsimp only [w]
        rw [lt_div_iff₀ hα_pos]
        constructor <;> intro h <;> linarith
      have hneg_iff : ∀ r : ℚ, (β j : ℚ) - r * (α j : ℚ) < 0 ↔ w < r := fun r => by
        dsimp only [w]
        rw [div_lt_iff₀ hα_pos]
        constructor <;> intro h <;> linarith
      have hsw : s ≠ w := fun h => hsW (h ▸ hw)
      have hs'w : s' ≠ w := fun h => hs'W (h ▸ hw)
      refine ⟨?_, ?_⟩
      · rw [hpos_iff s, hpos_iff s']
        exact hord w hw
      · rw [hneg_iff s, hneg_iff s']
        have hlt : ∀ r : ℚ, r ≠ w → (w < r ↔ ¬ r < w) := fun r hr => by
          constructor
          · intro h; exact not_lt.mpr h.le
          · intro h; exact lt_of_le_of_ne (not_lt.mp h) hr.symm
        rw [hlt s hsw, hlt s' hs'w]
        exact not_congr (hord w hw)

/-- When no column is `(0, 0)` and `(α, β)` has rank `2`, every nonempty slice `D_s` is a bounded
relatively open convex polyhedron of dimension `k - 2`, so `χ_b(D_s) = (-1)^{k - 2}`. -/
private theorem chiOf_orthantSlice_rank_two {k : ℕ} (α β : Fin k → ℕ)
    (hnozero : ∀ j : Fin k, α j ≠ 0 ∨ β j ≠ 0)
    (hrank : ∃ j₁ j₂ : Fin k, α j₁ * β j₂ ≠ α j₂ * β j₁)
    {s : ℚ}
    (hne : (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s).Nonempty) :
    chiOf S_base (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s) =
      (-1 : ℤ) ^ (k - 2) := by
  obtain ⟨j₁, j₂, hdet_nat⟩ := hrank
  have hj12 : j₁ ≠ j₂ := fun h => hdet_nat (by rw [h])
  let αZ : Fin k → ℤ := fun j => (α j : ℤ)
  let βZ : Fin k → ℤ := fun j => (β j : ℤ)
  let D := orthantSlice αZ βZ 1 s
  have hD : GammaOrderLogic.GammaDefinable S_base D := orthantSlice_definable αZ βZ 1 s
  let a₁ : ℚ := α j₁
  let a₂ : ℚ := α j₂
  let b₁ : ℚ := β j₁
  let b₂ : ℚ := β j₂
  let Δ : ℚ := a₁ * b₂ - a₂ * b₁
  have hΔ : Δ ≠ 0 := by
    intro h
    apply hdet_nat
    have heq : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp h
    dsimp only [a₁, a₂, b₁, b₂] at heq
    exact_mod_cast heq
  let S : Finset (Fin k) := (Finset.univ.erase j₁).erase j₂
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ :=
    Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j₂⟩
  have hScard : S.card = k - 2 := by
    simp [S, Finset.card_erase_of_mem, hj₂_mem, Nat.sub_sub]
  let e : Fin (k - 2) ≃ {j : Fin k // j ∈ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScard)).symm
  let idx : Fin (k - 2) → Fin k := fun l => (e l).val
  have hidx_inj : Function.Injective idx := fun l₁ l₂ h => e.injective (Subtype.ext h)
  have hidx_mem : ∀ l, idx l ∈ S := fun l => (e l).property
  have hidx_ne₁ : ∀ l, idx l ≠ j₁ := fun l =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hidx_mem l)).2).1
  have hidx_ne₂ : ∀ l, idx l ≠ j₂ := fun l => (Finset.mem_erase.mp (hidx_mem l)).1
  have hsum_split : ∀ (f : Fin k → Hull GammaU),
      ∑ j : Fin k, f j = f j₁ + f j₂ + ∑ l : Fin (k - 2), f (idx l) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ hj₂_mem, ← add_assoc]
    congr 1
    rw [← Finset.sum_coe_sort S f]
    exact (Fintype.sum_equiv e (fun l => f (idx l)) (fun x => f x.val) (fun _ => rfl)).symm
  let A : Matrix (Fin k) (Fin (k - 2)) ℚ := fun j l =>
    if j = j₁ then Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))
    else if j = j₂ then Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))
    else if j = idx l then 1 else 0
  let bQ : Fin k → ℚ := fun j =>
    if j = j₁ then Δ⁻¹ * (b₂ - a₂ * s)
    else if j = j₂ then Δ⁻¹ * (a₁ * s - b₁)
    else 0
  let b : Fin k → GammaU := fun j => ratVal (bQ j)
  let T : (Fin (k - 2) → GammaU) → (Fin k → GammaU) := fun x j =>
    (∏ l : Fin (k - 2), qpow (x l) (A j l)) * b j
  have hιT : ∀ (x : Fin (k - 2) → GammaU) (j : Fin k),
      ι (T x j) = ∑ l : Fin (k - 2), A j l • ι (x l) + ι (b j) := by
    intro x j
    simp only [T, ι_mul, ι_prod, ι_qpow]
  have haff : IsRationalAffineMap S_context T :=
    ⟨A, b, fun j => ratVal_closure_S (bQ j), hιT⟩
  have hT_idx : ∀ (x : Fin (k - 2) → GammaU) (l₀ : Fin (k - 2)), T x (idx l₀) = x l₀ := by
    intro x l₀
    apply ι_injective
    rw [hιT]
    have h1 : idx l₀ ≠ j₁ := hidx_ne₁ l₀
    have h2 : idx l₀ ≠ j₂ := hidx_ne₂ l₀
    have hb0 : ι (b (idx l₀)) = 0 := by simp [b, bQ, h1, h2, ι_ratVal]
    rw [hb0, add_zero]
    have hA : ∀ l : Fin (k - 2), A (idx l₀) l • ι (x l) = if l = l₀ then ι (x l) else 0 := by
      intro l
      dsimp only [A]
      simp only [h1, h2, ↓reduceIte]
      by_cases hl : l = l₀
      · subst hl; simp
      · have hne' : idx l₀ ≠ idx l := fun h => hl (hidx_inj h).symm
        simp [hl, hne']
    simp [hA]
  have hinj : Function.Injective T := by
    intro x y hxy
    funext l
    have h := congrFun hxy (idx l)
    rwa [hT_idx, hT_idx] at h
  have hT_j₁ : ∀ x : Fin (k - 2) → GammaU, ι (T x j₁) =
      ∑ l : Fin (k - 2), (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l) +
        (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal := by
    intro x
    rw [hιT]
    simp [A, b, bQ, ι_ratVal]
  have hT_j₂ : ∀ x : Fin (k - 2) → GammaU, ι (T x j₂) =
      ∑ l : Fin (k - 2), (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l) +
        (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal := by
    intro x
    rw [hιT]
    simp [A, b, bQ, hj12.symm, ι_ratVal]
  have hT_monα : ∀ x : Fin (k - 2) → GammaU, monomial (T x) αZ = ratVal 1 := by
    intro x
    apply ι_injective
    rw [ι_monomial_nat, ι_ratVal, hsum_split]
    have h3 : ∀ l : Fin (k - 2), ι (T x (idx l)) = ι (x l) := fun l => congrArg ι (hT_idx x l)
    simp_rw [h3]
    change a₁ • ι (T x j₁) + a₂ • ι (T x j₂) + ∑ l : Fin (k - 2), (α (idx l) : ℚ) • ι (x l) =
      (1 : ℚ) • ι tVal
    rw [hT_j₁, hT_j₂, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    have hsum_comb :
        (∑ l : Fin (k - 2), a₁ • (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l)) +
        (∑ l : Fin (k - 2), a₂ • (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l)) +
        (∑ l : Fin (k - 2), (α (idx l) : ℚ) • ι (x l)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
      have hcoeff : a₁ * (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) +
          a₂ * (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) + (α (idx l) : ℚ) = 0 := by
        dsimp only [Δ] at hΔ ⊢
        field_simp [hΔ]
        ring
      rw [hcoeff, zero_smul]
    have hconst :
        a₁ • (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal + a₂ • (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal =
          (1 : ℚ) • ι tVal := by
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      dsimp only [Δ] at hΔ ⊢
      field_simp [hΔ]
      ring
    calc
      (∑ l : Fin (k - 2), a₁ • (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l)) +
          a₁ • (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal +
        ((∑ l : Fin (k - 2), a₂ • (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l)) +
          a₂ • (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal) +
        ∑ l : Fin (k - 2), (α (idx l) : ℚ) • ι (x l)
          = ((∑ l : Fin (k - 2), a₁ • (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l)) +
             (∑ l : Fin (k - 2), a₂ • (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l)) +
              ∑ l : Fin (k - 2), (α (idx l) : ℚ) • ι (x l)) +
            (a₁ • (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal + a₂ • (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal) := by abel
      _ = 0 + (1 : ℚ) • ι tVal := by rw [hsum_comb, hconst]
      _ = (1 : ℚ) • ι tVal := zero_add _
  have hT_monβ : ∀ x : Fin (k - 2) → GammaU, monomial (T x) βZ = ratVal s := by
    intro x
    apply ι_injective
    rw [ι_monomial_nat, ι_ratVal, hsum_split]
    have h3 : ∀ l : Fin (k - 2), ι (T x (idx l)) = ι (x l) := fun l => congrArg ι (hT_idx x l)
    simp_rw [h3]
    change b₁ • ι (T x j₁) + b₂ • ι (T x j₂) + ∑ l : Fin (k - 2), (β (idx l) : ℚ) • ι (x l) =
      s • ι tVal
    rw [hT_j₁, hT_j₂, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    have hsum_comb :
        (∑ l : Fin (k - 2), b₁ • (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l)) +
        (∑ l : Fin (k - 2), b₂ • (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l)) +
        (∑ l : Fin (k - 2), (β (idx l) : ℚ) • ι (x l)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
      have hcoeff : b₁ * (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) +
          b₂ * (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) + (β (idx l) : ℚ) = 0 := by
        field_simp [hΔ]
        dsimp only [Δ]
        ring
      rw [hcoeff, zero_smul]
    have hconst :
        b₁ • (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal + b₂ • (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal =
          s • ι tVal := by
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    calc
      (∑ l : Fin (k - 2), b₁ • (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l)) +
          b₁ • (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal +
        ((∑ l : Fin (k - 2), b₂ • (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l)) +
          b₂ • (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal) +
        ∑ l : Fin (k - 2), (β (idx l) : ℚ) • ι (x l)
          = ((∑ l : Fin (k - 2), b₁ • (Δ⁻¹ * (a₂ * (β (idx l) : ℚ) - b₂ * (α (idx l) : ℚ))) • ι (x l)) +
             (∑ l : Fin (k - 2), b₂ • (Δ⁻¹ * (b₁ * (α (idx l) : ℚ) - a₁ * (β (idx l) : ℚ))) • ι (x l)) +
              ∑ l : Fin (k - 2), (β (idx l) : ℚ) • ι (x l)) +
            (b₁ • (Δ⁻¹ * (b₂ - a₂ * s)) • ι tVal + b₂ • (Δ⁻¹ * (a₁ * s - b₁)) • ι tVal) := by abel
      _ = 0 + s • ι tVal := by rw [hsum_comb, hconst]
      _ = s • ι tVal := zero_add _
  have hT_surj_eq : ∀ t : Fin k → GammaU,
      monomial t αZ = ratVal 1 → monomial t βZ = ratVal s → T (fun l => t (idx l)) = t := by
    intro t hαt hβt
    let x : Fin (k - 2) → GammaU := fun l => t (idx l)
    let d₁ : Hull GammaU := ι (T x j₁) - ι (t j₁)
    let d₂ : Hull GammaU := ι (T x j₂) - ι (t j₂)
    have hdiff_α : a₁ • d₁ + a₂ • d₂ = 0 := by
      have h1 : ι (monomial (T x) αZ) = ι (monomial t αZ) := by
        rw [hT_monα x, hαt]
      rw [ι_monomial_nat, ι_monomial_nat, hsum_split, hsum_split] at h1
      have htail : (∑ l : Fin (k - 2), (α (idx l) : ℚ) • ι (T x (idx l))) =
          ∑ l : Fin (k - 2), (α (idx l) : ℚ) • ι (t (idx l)) :=
        Finset.sum_congr rfl fun l _ => by rw [hT_idx x l]
      rw [htail] at h1
      have h2 := add_right_cancel h1
      dsimp only [d₁, d₂]
      rw [smul_sub, smul_sub]
      calc
        a₁ • ι (T x j₁) - a₁ • ι (t j₁) + (a₂ • ι (T x j₂) - a₂ • ι (t j₂))
            = (a₁ • ι (T x j₁) + a₂ • ι (T x j₂)) - (a₁ • ι (t j₁) + a₂ • ι (t j₂)) := by abel
        _ = 0 := sub_eq_zero.mpr h2
    have hdiff_β : b₁ • d₁ + b₂ • d₂ = 0 := by
      have h1 : ι (monomial (T x) βZ) = ι (monomial t βZ) := by
        rw [hT_monβ x, hβt]
      rw [ι_monomial_nat, ι_monomial_nat, hsum_split, hsum_split] at h1
      have htail : (∑ l : Fin (k - 2), (β (idx l) : ℚ) • ι (T x (idx l))) =
          ∑ l : Fin (k - 2), (β (idx l) : ℚ) • ι (t (idx l)) :=
        Finset.sum_congr rfl fun l _ => by rw [hT_idx x l]
      rw [htail] at h1
      have h2 := add_right_cancel h1
      dsimp only [d₁, d₂]
      rw [smul_sub, smul_sub]
      calc
        b₁ • ι (T x j₁) - b₁ • ι (t j₁) + (b₂ • ι (T x j₂) - b₂ • ι (t j₂))
            = (b₁ • ι (T x j₁) + b₂ • ι (T x j₂)) - (b₁ • ι (t j₁) + b₂ • ι (t j₂)) := by abel
        _ = 0 := sub_eq_zero.mpr h2
    have hd1 : d₁ = 0 := by
      have hsub : b₂ • (a₁ • d₁ + a₂ • d₂) - a₂ • (b₁ • d₁ + b₂ • d₂) = 0 := by
        rw [hdiff_α, hdiff_β, smul_zero, smul_zero, sub_self]
      have hlin : b₂ • (a₁ • d₁ + a₂ • d₂) - a₂ • (b₁ • d₁ + b₂ • d₂) = Δ • d₁ := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hmul : (b₂ * a₂) • d₂ = (a₂ * b₂) • d₂ := by rw [mul_comm]
        rw [hmul]
        have hcancel : (b₂ * a₁) • d₁ + (a₂ * b₂) • d₂ - ((a₂ * b₁) • d₁ + (a₂ * b₂) • d₂) =
            (b₂ * a₁) • d₁ - (a₂ * b₁) • d₁ := by abel
        have hΔeq : Δ = b₂ * a₁ - a₂ * b₁ := by dsimp only [Δ]; ring
        rw [hcancel, hΔeq, hull_sub_smul]
      have hΔd1 : Δ • d₁ = 0 := hlin.symm.trans hsub
      have := congrArg (fun v : Hull GammaU => Δ⁻¹ • v) hΔd1
      simpa [smul_smul, inv_mul_cancel₀ hΔ] using this
    have hd2 : d₂ = 0 := by
      have hsub : a₁ • (b₁ • d₁ + b₂ • d₂) - b₁ • (a₁ • d₁ + a₂ • d₂) = 0 := by
        rw [hdiff_α, hdiff_β, smul_zero, smul_zero, sub_self]
      have hlin : a₁ • (b₁ • d₁ + b₂ • d₂) - b₁ • (a₁ • d₁ + a₂ • d₂) = Δ • d₂ := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hmul : (a₁ * b₁) • d₁ = (b₁ * a₁) • d₁ := by rw [mul_comm]
        rw [hmul]
        have hcancel : (b₁ * a₁) • d₁ + (a₁ * b₂) • d₂ - ((b₁ * a₁) • d₁ + (b₁ * a₂) • d₂) =
            (a₁ * b₂) • d₂ - (b₁ * a₂) • d₂ := by abel
        have hΔeq : Δ = a₁ * b₂ - b₁ * a₂ := by dsimp only [Δ]; ring
        rw [hcancel, hΔeq, hull_sub_smul]
      have hΔd2 : Δ • d₂ = 0 := hlin.symm.trans hsub
      have := congrArg (fun v : Hull GammaU => Δ⁻¹ • v) hΔd2
      simpa [smul_smul, inv_mul_cancel₀ hΔ] using this
    funext j
    by_cases hj1 : j = j₁
    · subst hj1; exact ι_injective (sub_eq_zero.mp hd1)
    · by_cases hj2 : j = j₂
      · subst hj2; exact ι_injective (sub_eq_zero.mp hd2)
      · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
        let l : Fin (k - 2) := e.symm ⟨j, hjS⟩
        have hl : idx l = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
        rw [← hl, hT_idx]
  let P : Set (Fin (k - 2) → GammaU) :=
    {x | ∀ j : Fin k, ∑ l : Fin (k - 2), (-A j l) • ι (x l) < ι (b j)}
  have hP_iff : ∀ x : Fin (k - 2) → GammaU, x ∈ P ↔ ∀ j : Fin k, 1 < T x j := by
    intro x
    refine forall_congr' fun j => ?_
    have hrhs : (1 < T x j) ↔ (0 < ι (T x j)) := by rw [← ι_lt_iff, ι_one]
    rw [hrhs, hιT x j]
    have hneg : ∑ l : Fin (k - 2), (-A j l) • ι (x l) = -∑ l : Fin (k - 2), A j l • ι (x l) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => hull_neg_smul _ _
    rw [hneg, neg_lt_iff_pos_add']
  have hD_eq : D = T '' P := by
    ext t
    constructor
    · rintro ⟨htpos, hαt, hβt⟩
      refine ⟨fun l => t (idx l), ?_, hT_surj_eq t hαt hβt⟩
      rw [hP_iff, hT_surj_eq t hαt hβt]
      exact htpos
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hP_iff x).mp hx, hT_monα x, hT_monβ x⟩
  have hPne : P.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    change t ∈ D at ht
    rw [hD_eq] at ht
    obtain ⟨x, hx, _⟩ := ht
    exact ⟨x, hx⟩
  have hPpoly : IsFullDimBoundedOpenConvexPolyhedron S_context P := by
    refine ⟨⟨k, fun j l => -A j l, b, fun j => ratVal_closure_S (bQ j), rfl⟩,
      1, ratVal (max 1 s), ?_⟩
    intro x hx l
    have htD : T x ∈ D := hD_eq ▸ ⟨x, hx, rfl⟩
    obtain ⟨htpos, hαt, hβt⟩ := htD
    have hxl : x l = T x (idx l) := (hT_idx x l).symm
    refine ⟨?_, ?_⟩
    · rw [hxl]; exact (htpos (idx l)).le
    · rw [hxl, ← ι_le_iff]
      rcases hnozero (idx l) with hα_ne | hβ_ne
      · have h1le : (1 : ℚ) ≤ (α (idx l) : ℚ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hα_ne)
        have hstep1 : ι (T x (idx l)) ≤ (α (idx l) : ℚ) • ι (T x (idx l)) := by
          simpa only [one_smul] using
            (smul_le_smul_iff_of_pos_right (pos_ι_of_one_lt (htpos (idx l)))).mpr h1le
        have hstep2 : (α (idx l) : ℚ) • ι (T x (idx l)) ≤
            ∑ j : Fin k, (α j : ℚ) • ι (T x j) :=
          Finset.single_le_sum
            (fun j _ => (hull_smul_nonneg_iff (pos_ι_of_one_lt (htpos j))).mpr (Nat.cast_nonneg _))
            (Finset.mem_univ (idx l))
        have hstep3 : ∑ j : Fin k, (α j : ℚ) • ι (T x j) = ι (ratVal 1) := by
          rw [← ι_monomial_nat, hαt]
        have hstep4 : ι (ratVal 1) ≤ ι (ratVal (max 1 s)) := by
          rw [ι_ratVal, ι_ratVal]
          exact (smul_le_smul_iff_of_pos_right tVal_hull_pos).mpr (le_max_left 1 s)
        exact hstep1.trans (hstep2.trans (hstep3.le.trans hstep4))
      · have h1le : (1 : ℚ) ≤ (β (idx l) : ℚ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hβ_ne)
        have hstep1 : ι (T x (idx l)) ≤ (β (idx l) : ℚ) • ι (T x (idx l)) := by
          simpa only [one_smul] using
            (smul_le_smul_iff_of_pos_right (pos_ι_of_one_lt (htpos (idx l)))).mpr h1le
        have hstep2 : (β (idx l) : ℚ) • ι (T x (idx l)) ≤
            ∑ j : Fin k, (β j : ℚ) • ι (T x j) :=
          Finset.single_le_sum
            (fun j _ => (hull_smul_nonneg_iff (pos_ι_of_one_lt (htpos j))).mpr (Nat.cast_nonneg _))
            (Finset.mem_univ (idx l))
        have hstep3 : ∑ j : Fin k, (β j : ℚ) • ι (T x j) = ι (ratVal s) := by
          rw [← ι_monomial_nat, hβt]
        have hstep4 : ι (ratVal s) ≤ ι (ratVal (max 1 s)) := by
          rw [ι_ratVal, ι_ratVal]
          exact (smul_le_smul_iff_of_pos_right tVal_hull_pos).mpr (le_max_right 1 s)
        exact hstep1.trans (hstep2.trans (hstep3.le.trans hstep4))
  rw [chiOf_S D hD]
  exact chi_b_open_convex_polyhedron S_context (k - 2) D hD ⟨P, T, hPne, hPpoly, haff, hinj, hD_eq⟩

/-- Scaling by a positive rational `s` gives a rational linear bijection from
`{t > 0 : α · t = s⁻¹, β · t = 1}` onto `{t > 0 : α · t = 1, β · t = s}`, preserving `χ_b`. -/
private theorem chiOf_orthantSlice_inv_eq {k : ℕ} (a b : Fin k → ℤ) {s : ℚ} (hs : 0 < s) :
    chiOf S_base (orthantSlice a b s⁻¹ 1) = chiOf S_base (orthantSlice a b 1 s) := by
  let D' := orthantSlice a b s⁻¹ 1
  let D := orthantSlice a b 1 s
  have hD' : GammaOrderLogic.GammaDefinable S_base D' := orthantSlice_definable a b s⁻¹ 1
  have hD : GammaOrderLogic.GammaDefinable S_base D := orthantSlice_definable a b 1 s
  let T : (Fin k → GammaU) → (Fin k → GammaU) := fun t j => qpow (t j) s
  have hιT : ∀ (t : Fin k → GammaU) (j : Fin k), ι (T t j) = s • ι (t j) := fun t j =>
    ι_qpow (t j) s
  have haff : IsRationalAffineMap S_context T := by
    refine ⟨Matrix.diagonal (fun _ => s), fun _ => 1,
      fun _ => GammaGroupNames.one_definable_base S_base, fun t j => ?_⟩
    rw [hιT, ι_one, add_zero]
    simp [Matrix.diagonal_apply]
  have hinj : Function.Injective T := by
    intro t₁ t₂ h
    funext j
    apply ι_injective
    have hj := congrArg ι (congrFun h j)
    rw [hιT, hιT] at hj
    have hj' := congrArg (fun v : Hull GammaU => s⁻¹ • v) hj
    simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using hj'
  have hmon_scale : ∀ (t : Fin k → GammaU) (c : Fin k → ℤ),
      ι (monomial (T t) c) = s • ι (monomial t c) := by
    intro t c
    rw [ι_monomial, ι_monomial, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hιT, smul_smul, smul_smul, mul_comm]
  have hmem_iff : ∀ t : Fin k → GammaU, T t ∈ D ↔ t ∈ D' := by
    intro t
    simp only [D, D', orthantSlice, Set.mem_ofPred_eq]
    have hpos : (∀ j : Fin k, 1 < T t j) ↔ (∀ j : Fin k, 1 < t j) := by
      refine forall_congr' fun j => ?_
      have h1 : (1 < T t j) ↔ (0 < ι (T t j)) := by rw [← ι_lt_iff, ι_one]
      have h2 : (1 < t j) ↔ (0 < ι (t j)) := by rw [← ι_lt_iff, ι_one]
      rw [h1, h2, hιT, hull_smul_pos_of_pos hs]
    have ha : monomial (T t) a = ratVal 1 ↔ monomial t a = ratVal s⁻¹ := by
      have h1 : monomial (T t) a = ratVal 1 ↔ ι (monomial (T t) a) = ι (ratVal 1) := ι_inj.symm
      have h2 : monomial t a = ratVal s⁻¹ ↔ ι (monomial t a) = ι (ratVal s⁻¹) := ι_inj.symm
      rw [h1, h2, hmon_scale, ι_ratVal, ι_ratVal]
      constructor
      · intro h
        have h' := congrArg (fun v : Hull GammaU => s⁻¹ • v) h
        simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using h'
      · intro h
        rw [h, smul_smul, mul_inv_cancel₀ hs.ne']
    have hb : monomial (T t) b = ratVal s ↔ monomial t b = ratVal 1 := by
      have h1 : monomial (T t) b = ratVal s ↔ ι (monomial (T t) b) = ι (ratVal s) := ι_inj.symm
      have h2 : monomial t b = ratVal 1 ↔ ι (monomial t b) = ι (ratVal 1) := ι_inj.symm
      rw [h1, h2, hmon_scale, ι_ratVal, ι_ratVal]
      constructor
      · intro h
        have h' := congrArg (fun v : Hull GammaU => s⁻¹ • v) h
        simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using h'
      · intro h
        rw [h, smul_smul, mul_one]
    rw [hpos, ha, hb]
  have himg : T '' D' = D := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (hmem_iff t).mpr ht
    · intro hu
      let t : Fin k → GammaU := fun j => qpow (u j) s⁻¹
      have hTu : T t = u := by
        funext j
        apply ι_injective
        rw [hιT, ι_qpow, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      refine ⟨t, ?_, hTu⟩
      exact (hmem_iff t).mp (hTu.symm ▸ hu)
  rw [chiOf_S D' hD', chiOf_S D hD]
  have hTD' : GammaOrderLogic.GammaDefinable S_base (T '' D') := himg.symm ▸ hD
  have hchi := chi_b_rat_affine_inj S_context D' hD' T haff hinj hTD'
  simpa only [himg] using hchi.symm

end OrthantChiHelpers

/-- `s ↦ χ_b{t ∈ Γ_{>0}^k : α · t = 1, β · t = s}` is constant on the rational points of each open
interval between consecutive points of `{0} ∪ W ∪ {∞}`, `W = {β_j / α_j : α_j β_j > 0}`. -/
theorem orthantSlice_chi_constant {k : ℕ} (α β : Fin k → ℕ) :
    ConstantOffWalls (orthantWalls α β)
      (fun s => chiOf S_base (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s)) := by
  intro s s' hs hs' hsW hs'W hord
  dsimp only
  by_cases hzero : ∃ j₀ : Fin k, α j₀ = 0 ∧ β j₀ = 0
  · rw [chiOf_orthantSlice_eq_zero_of_zero_col α β hzero,
        chiOf_orthantSlice_eq_zero_of_zero_col α β hzero]
  · have hnozero : ∀ j : Fin k, α j ≠ 0 ∨ β j ≠ 0 := fun j => by
      by_contra h
      push Not at h
      exact hzero ⟨j, h⟩
    by_cases hrank : ∃ j₁ j₂ : Fin k, α j₁ * β j₂ ≠ α j₂ * β j₁
    · have hne_iff :
          (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s).Nonempty ↔
          (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s').Nonempty := by
        rw [orthantSlice_nonempty_iff_of_rank_two α β hrank hs,
            orthantSlice_nonempty_iff_of_rank_two α β hrank hs']
        exact and_congr
          (exists_congr fun j => (slope_sign_iff_off_walls α β hs hs' hsW hs'W hord j).1)
          (exists_congr fun j => (slope_sign_iff_off_walls α β hs hs' hsW hs'W hord j).2)
      by_cases hne : (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s).Nonempty
      · rw [chiOf_orthantSlice_rank_two α β hnozero hrank hne,
            chiOf_orthantSlice_rank_two α β hnozero hrank (hne_iff.mp hne)]
      · have hne' : ¬ (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) 1 s').Nonempty :=
          mt hne_iff.mpr hne
        rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne']
    · push Not at hrank
      rw [orthantSlice_eq_empty_of_rank_le_one α β hrank hs hsW,
          orthantSlice_eq_empty_of_rank_le_one α β hrank hs' hs'W]

/-- `s ↦ χ_b{t ∈ Γ_{>0}^k : α · t = 1/s, β · t = 1}` is constant on the rational points of each open
interval between consecutive points of `{0} ∪ W ∪ {∞}`, `W = {β_j / α_j : α_j β_j > 0}`. -/
theorem orthantSlice_inv_chi_constant {k : ℕ} (α β : Fin k → ℕ) :
    ConstantOffWalls (orthantWalls α β)
      (fun s => chiOf S_base (orthantSlice (fun j => (α j : ℤ)) (fun j => (β j : ℤ)) s⁻¹ 1)) := by
  intro s s' hs hs' hsW hs'W hord
  dsimp only
  rw [chiOf_orthantSlice_inv_eq _ _ hs, chiOf_orthantSlice_inv_eq _ _ hs']
  exact orthantSlice_chi_constant α β s s' hs hs' hsW hs'W hord

end AllExponent.Section5
