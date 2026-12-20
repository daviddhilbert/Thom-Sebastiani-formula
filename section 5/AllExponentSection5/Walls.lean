import AllExponentSection5.Basic

/-! # Section 5.1: the walls of the slice functions (Proposition 5.1)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `𝕊₀` (in the paper, the tube `𝒳` and the
functions `g`, `f`) and `s ∈ ℚ⁺`, the slice functions (5.1) are

  `A_g(s) = 𝒮_g([v(f) = s])`, `A_f(s) = 𝒮_f([v(g) = 1/s])`, `Ã_f(t') = 𝒮_f([v(g) = t']) = A_f(1/t')`

(`sliceG`, `sliceF`, `sliceFTilde`); the slices exclude infinite values.

* `ConstantOffWalls W F`: `F` is constant on the rational points of each open interval between
  consecutive points of `{0} ∪ W ∪ {∞}`.
* `stepIntegral W F I`: the integral defined in the paper before Proposition 5.1. The cells of a
  finite set `W ⊆ ℚ⁺` are the open intervals between consecutive points of `{0} ∪ W ∪ {∞}`, as subsets
  of `Γ_{>0}`, and the points of `W`; for `F : ℚ⁺ → K^μ̂ Var_ℂ` constant on the rational points of
  each cell and a rational polyhedral set `I ⊆ Γ_{>0}`,
  `∫_I F(s) dχ_b(s) = ∑_C χ_b(I ∩ C) F(C)`, the sum over the cells `C`, where `F(C) = F(r_C)` for a
  rational point `r_C ∈ C` (`cellReps`, `posCell`). It does not depend on `W`.
* **Proposition 5.1**: there is a finite set `W_sl ⊆ ℚ⁺` such that (a) `A_g` and `A_f` are constant
  on the rational points of each open interval between consecutive points of `{0} ∪ W_sl ∪ {∞}`
  (`proposition_5_1_a`; `IsSliceWallSet`), and (b) for every rational polyhedral set `I ⊆ Γ_{>0}`,
  `𝒮_g([v(f) ∈ I]) = ∫_I A_g(s) dχ_b(s)` and `𝒮_f([v(g) ∈ I]) = ∫_I Ã_f(t') dχ_b(t')`
  (`proposition_5_1_b`, for every such `W_sl`; `proposition_5_1`, both together). Both assertions
  are proved through Lemma 4.5 (`lemma_4_5_ab`), as in the paper's proof of (b).
* The jumps (5.5), for every `w ∈ ℚ⁺`: `A(w⁻)`, `A(w⁺)` are the values on the open intervals
  immediately to the left and to the right of `w` (`leftLimit`, `rightLimit`), `J_g(w) = A_g(w) − A_g(w⁻)` and
  `J_f(w) = A_f(w) − A_f(w⁺)` (`jumpG`, `jumpF`). They vanish for `w ∉ W_sl`
  (`jumpG_eq_zero_of_not_mem`, `jumpF_eq_zero_of_not_mem`).
* The set of points at which `A_g` or `A_f` is not locally constant (`nonLocallyConstant`) is
  intrinsic and contained in every `W_sl` (`nonLocallyConstant_subset`). -/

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

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))

/-! ## The slice functions (5.1) -/

/-- The slice function `A_g(s) = 𝒮_g([v(f) = s])` (5.1). -/
def sliceG (s : ℚ) : KMuHatVar :=
  milnorOnValues A g f (ratPoint s) (isRationalPolyhedralSet_ratPoint s)

/-- The slice function `A_f(s) = 𝒮_f([v(g) = 1/s])` (5.1). -/
def sliceF (s : ℚ) : KMuHatVar :=
  milnorOnValues A f g (ratPoint s⁻¹) (isRationalPolyhedralSet_ratPoint s⁻¹)

/-- `Ã_f(t') = 𝒮_f([v(g) = t'])`. -/
def sliceFTilde (t : ℚ) : KMuHatVar :=
  milnorOnValues A f g (ratPoint t) (isRationalPolyhedralSet_ratPoint t)

/-- `Ã_f(t') = A_f(1/t')`. -/
theorem sliceFTilde_eq_sliceF_inv (t : ℚ) : sliceFTilde A g f t = sliceF A g f t⁻¹ := by
  unfold sliceFTilde sliceF
  simp only [inv_inv]

/-! ## Step functions and their integrals -/

/-- `F : ℚ → X` (for instance `X = K^μ̂ Var_ℂ` or `ℤ`) is constant on the rational points of each
open interval between consecutive points of `{0} ∪ W ∪ {∞}`. -/
def ConstantOffWalls {X : Type*} (W : Finset ℚ) (F : ℚ → X) : Prop :=
  ∀ s s' : ℚ, 0 < s → 0 < s' → s ∉ W → s' ∉ W → (∀ w ∈ W, s < w ↔ s' < w) → F s = F s'

/-- A point strictly between `w` and the next point of `W` above it, or `w + 1` if there is none. -/
def cellMid (W : Finset ℚ) (w : ℚ) : ℚ :=
  if h : (W.filter (fun x => w < x)).Nonempty then (w + (W.filter (fun x => w < x)).min' h) / 2
  else w + 1

/-- Rational representatives of the cells into which the positive points of `W` cut `Γ_{>0}`: those
points themselves, and one point in each open interval between consecutive points of
`{0} ∪ W₊ ∪ {∞}`. -/
def cellReps (W : Finset ℚ) : Finset ℚ :=
  W.filter (fun x => 0 < x) ∪
    (insert 0 (W.filter (fun x => 0 < x))).image (cellMid (W.filter (fun x => 0 < x)))

/-- The cell of `Γ_{>0}` that contains the rational point `r`, for the walls `W`: the positive `s`
that lie on the same side as `r` of every positive point of `W`, and are equal to it if and only if
`r` is. -/
def posCell (W : Finset ℚ) (r : ℚ) : Set (Fin 1 → GammaU) :=
  {s | 1 < s 0 ∧ ∀ w ∈ W, 0 < w → ((s 0 < ratVal w ↔ r < w) ∧ (s 0 = ratVal w ↔ r = w))}

/-- The integral `∫_I F(s) dχ_b(s) = ∑_C χ_b(I ∩ C) F(C)` defined before Proposition 5.1, for
`F : ℚ⁺ → K^μ̂ Var_ℂ` constant on the rational points of each cell of the finite set `W ⊆ ℚ⁺`: the sum
over the cells `C` (the open intervals between consecutive points of `{0} ∪ W ∪ {∞}`, as subsets of
`Γ_{>0}`, and the points of `W`), with `F(C) = F(r_C)` for a rational point `r_C ∈ C`. -/
def stepIntegral (W : Finset ℚ) (F : ℚ → KMuHatVar) (I : Set (Fin 1 → GammaU)) : KMuHatVar :=
  ∑ r ∈ cellReps W, chiOf S_base (I ∩ posCell W r) • F r

/-! ## Proposition 5.1 -/

/-- `W` is a set of walls of the slice functions: a finite subset of `ℚ⁺` such that `A_g` and `A_f`
are constant on the rational points of each open interval between consecutive points of
`{0} ∪ W ∪ {∞}` (Proposition 5.1 (a)). -/
def IsSliceWallSet (W : Finset ℚ) : Prop :=
  (∀ w ∈ W, 0 < w) ∧ ConstantOffWalls W (sliceG A g f) ∧ ConstantOffWalls W (sliceF A g f)

/-! ### Private helpers for Proposition 5.1 -/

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
  gammaProd_map_definable B Finset.univ (fun i s => s i ^ a i) fun i _ =>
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
private theorem intChi_finset_sum_indicator {m : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (P : ι → Set (Fin m → GammaU))
    (hP : ∀ i ∈ s, GammaOrderLogic.GammaDefinable S_base (P i))
    (F : (Fin m → GammaU) → ℤ)
    (hF : ∀ u, F u = ∑ i ∈ s, if u ∈ P i then c i else 0) :
    intChi S_base F = ∑ i ∈ s, c i * chiOf S_base (P i) := by
  let term (i : ι) : GammaIntegerFamilies.familySubgroup S_base m :=
    if hi : i ∈ s then c i • GammaIndicators.indicatorFamily S_base (P i) (hP i hi) else 0
  let G : GammaIntegerFamilies.familySubgroup S_base m := ∑ i ∈ s, term i
  have hGval : G.val = F := by
    funext u
    rw [hF u]
    change (AddSubgroup.subtype _ (∑ i ∈ s, term i)) u = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [AddSubgroup.coe_subtype, term, dite_eq_left hi, AddSubgroup.coe_zsmul, Pi.smul_apply,
      zsmul_eq_mul, Int.cast_id, GammaIndicators.indicatorFamily, mul_ite, mul_one, mul_zero]
  have hFdef : GammaFamilyIntegration.IntegerFamilyDefinable S_base F := hGval ▸ G.property
  unfold intChi
  rw [dite_eq_left ⟨hFdef, S_context.small_real, S_context.small_gamma⟩]
  have heq : (⟨F, hFdef⟩ : GammaIntegerFamilies.familySubgroup S_base m) = G :=
    Subtype.ext hGval.symm
  rw [heq]
  dsimp only [G]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [term, dite_eq_left hi, map_zsmul, zsmul_eq_mul]
  congr 1
  unfold chiOf
  rw [dite_eq_left ⟨hP i hi, S_context.small_real, S_context.small_gamma⟩]

open DiamondIntegral.Section4 in
private theorem chiOf_biUnion_disjoint {m : ℕ} {ι : Type} (s : Finset ι)
    (P : ι → Set (Fin m → GammaU))
    (hP : ∀ i ∈ s, GammaOrderLogic.GammaDefinable S_base (P i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j)) :
    chiOf S_base (⋃ i ∈ s, P i) = ∑ i ∈ s, chiOf S_base (P i) := by
  have hU : GammaOrderLogic.GammaDefinable S_base (⋃ i ∈ s, P i) := by
    have heq : (⋃ i ∈ s, P i) = ⋃ i : s, P i.val := by
      ext u
      simp
    rw [heq]
    exact GammaQuantifierLogic.finite_iUnion_definable_base S_base (fun i : s => P i.val)
      (fun i : s => hP i.val i.property)
  have hind : ∀ u, (GammaIndicators.indicatorFamily S_base (⋃ i ∈ s, P i) hU).val u =
      ∑ i ∈ s, if u ∈ P i then (1 : ℤ) else 0 := by
    intro u
    change (if u ∈ ⋃ i ∈ s, P i then (1 : ℤ) else 0) = _
    by_cases hu : u ∈ ⋃ i ∈ s, P i
    · rw [ite_eq_left hu]
      simp only [Set.mem_iUnion] at hu
      obtain ⟨i₀, hi₀, hui₀⟩ := hu
      rw [Finset.sum_eq_single i₀]
      · simp [hui₀]
      · intro j hj hne
        have hnot : u ∉ P j := fun huj =>
          Set.disjoint_left.mp (hdisj i₀ hi₀ j hj hne.symm) hui₀ huj
        simp [hnot]
      · intro hnot
        exact absurd hi₀ hnot
    · rw [ite_eq_right hu]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : u ∉ P i := fun hui => hu (Set.mem_biUnion hi hui)
      simp [hnot]
  have h1 : chiOf S_base (⋃ i ∈ s, P i) =
      intChi S_base (GammaIndicators.indicatorFamily S_base (⋃ i ∈ s, P i) hU).val := by
    unfold chiOf intChi
    rw [dite_eq_left ⟨hU, S_context.small_real, S_context.small_gamma⟩,
      dite_eq_left ⟨(GammaIndicators.indicatorFamily S_base (⋃ i ∈ s, P i) hU).property,
        S_context.small_real, S_context.small_gamma⟩]
  rw [h1, intChi_finset_sum_indicator s (fun _ => 1) P hP _ hind]
  simp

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
  have hdef' : DiamondIntegral.Section4.GammaOrderLogic.GammaDefinable S_base
      ({fun _ : Fin 1 => ratVal r} : Set (Fin 1 → GammaU)) := hset ▸ hdef
  have heq : chi_b S_context (ratPoint r) hdef =
      chi_b S_context ({fun _ : Fin 1 => ratVal r} : Set (Fin 1 → GammaU)) hdef' := by
    congr 1
  rw [heq]
  exact eq_2_2_point S_context (fun _ : Fin 1 => ratVal r) hdef'

open DiamondIntegral.Section4 in
private theorem intChi_polyFibreChi_ratPoint {k : ℕ} (D : Set (Fin (k + 1) → GammaU)) (r : ℚ) :
    intChi S_base (polyFibreChi D (ratPoint r)) =
      chiOf (GammaBaseExtension.withGamma S_base {ratVal r}) (polyFibre D (ratVal r)) := by
  let c := chiOf (GammaBaseExtension.withGamma S_base {ratVal r}) (polyFibre D (ratVal r))
  have hF : ∀ u : Fin 1 → GammaU,
      polyFibreChi D (ratPoint r) u = ∑ _ ∈ ({()} : Finset Unit), if u ∈ ratPoint r then c else 0 := by
    intro u
    rw [Finset.sum_singleton]
    by_cases hu : u ∈ ratPoint r
    · have hu0 : u 0 = ratVal r := hu
      have hrange : Set.range u = {ratVal r} := by
        ext x
        simp [Fin.exists_fin_one, hu0, eq_comm]
      simp only [polyFibreChi, ite_eq_left hu, hu0, hrange, c]
    · simp only [polyFibreChi, ite_eq_right hu]
  rw [intChi_finset_sum_indicator ({()} : Finset Unit) (fun _ => c) (fun _ => ratPoint r)
    (fun _ _ => rationalPolyhedral_definable_S (isRationalPolyhedralSet_ratPoint r)) _ hF]
  rw [Finset.sum_singleton, chiOf_ratPoint, mul_one]

private theorem milnorOp_eq_of_carrier_eq {m : ℕ}
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)}
    {h₁ : GammaGroundMap D₁ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₂ : GammaGroundMap D₂ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    (hD : D₁.carrier = D₂.carrier)
    (hh : ∀ (a₁ : D₁) (a₂ : D₂), a₁.val = a₂.val → (h₁ a₁).val = (h₂ a₂).val) :
    milnorOp D₁ h₁ = milnorOp D₂ h₂ := by
  have hslice : (milnorSlice D₁ h₁).carrier = (milnorSlice D₂ h₂).carrier := by
    ext x
    constructor
    · rintro ⟨a₁, rfl, hrv⟩
      let a₂ : D₂ := ⟨a₁.val, hD ▸ a₁.property⟩
      refine ⟨a₂, rfl, ?_⟩
      rw [← hh a₁ a₂ rfl]
      exact hrv
    · rintro ⟨a₂, rfl, hrv⟩
      let a₁ : D₁ := ⟨a₂.val, hD.symm ▸ a₂.property⟩
      refine ⟨a₁, rfl, ?_⟩
      rw [hh a₁ a₂ rfl]
      exact hrv
  unfold milnorOp VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq hslice)

private theorem milnorOnValues_decomposition {m : ℕ}
    (B : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) m 0))
    (h φ : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    ∃ (N : ℕ) (E : Fin N → KMuHatVar) (k : Fin N → ℕ) (𝒟 : ∀ ν, Set (Fin (k ν + 1) → GammaU)),
      (∀ ν, IsRationalPolyhedralSet (𝒟 ν)) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
        milnorOnValues B h φ I hI = ∑ ν, chiOf S_base (polyOver (𝒟 ν) I) • E ν) ∧
      (∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
        milnorOnValues B h φ I hI = ∑ ν, intChi S_base (polyFibreChi (𝒟 ν) I) • E ν) ∧
      PiecewiseConstantChi k 𝒟 := by
  have hUniv : IsRationalPolyhedralSet (Set.univ : Set (Fin 1 → GammaU)) :=
    ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩
  let B' := valueRestrict B φ Set.univ hUniv
  have hB' : B'.carrier ⊆ B.carrier := valueRestrict_subset B φ Set.univ hUniv
  let h' := h.restrict hB'
  let φ' := φ.restrict hB'
  have hφ' : ∀ x : B', (φ' x).val 0 ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, s, _, hs⟩ := x.property
    have he : (⟨x.val, hB' x.property⟩ : B) = a := Subtype.ext ha.symm
    have hφa : (φ a).val 0 = 0 := by
      have hval : (φ' x).val 0 = (φ ⟨x.val, hB' x.property⟩).val 0 := rfl
      rw [he] at hval
      exact hval.symm.trans hx
    apply (s 0).property
    rw [hs, hφa]
    change Values.vrv (CanonicalRV.encodedRv (0 : VFU)) = Values.infinity
    rw [Values.vrv_eq_infinity_iff]
    exact (CanonicalRV.encodedRv_zero_iff (0 : VFU)).mpr rfl
  obtain ⟨N, E, k, 𝒟, h𝒟, h1, h2, hpw⟩ := lemma_4_5_ab B' h' φ' hφ'
  have hmilnor : ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I),
      milnorOnValues B h φ I hI =
        milnorOp (mixedToS (valueRestrict B' φ' I hI))
          ((vfMapToS h').restrict (valueRestrict_subset B' φ' I hI)) := by
    intro I hI
    unfold milnorOnValues
    refine milnorOp_eq_of_carrier_eq ?_ ?_
    · ext x
      change (∃ a : B, a.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0)) ↔
        (∃ a' : B', a'.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ' a').val 0))
      constructor
      · rintro ⟨a, rfl, s, hsI, hs⟩
        let a' : B' := ⟨a.val, ⟨a, rfl, s, Set.mem_univ _, hs⟩⟩
        exact ⟨a', rfl, s, hsI, hs⟩
      · rintro ⟨a', rfl, s, hsI, hs⟩
        exact ⟨⟨a'.val, hB' a'.property⟩, rfl, s, hsI, hs⟩
    · intro a₁ a₂ ha
      have he : (⟨a₁.val, valueRestrict_subset B φ I hI a₁.property⟩ : B) =
          ⟨a₂.val, hB' (valueRestrict_subset B' φ' I hI a₂.property)⟩ := Subtype.ext ha
      change (h ⟨a₁.val, valueRestrict_subset B φ I hI a₁.property⟩).val =
        (h ⟨a₂.val, hB' (valueRestrict_subset B' φ' I hI a₂.property)⟩).val
      rw [he]
  exact ⟨N, E, k, 𝒟, h𝒟, fun I hI => (hmilnor I hI).trans (h1 I hI),
    fun I hI => (hmilnor I hI).trans (h2 I hI), hpw⟩

private theorem cellMid_gt (W : Finset ℚ) (w : ℚ) : w < cellMid W w := by
  unfold cellMid
  split_ifs with h
  · have hm : w < (W.filter (fun x => w < x)).min' h :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    linarith
  · linarith

private theorem cellMid_lt_iff {W : Finset ℚ} {w v : ℚ} (hv : v ∈ W) :
    cellMid W w < v ↔ w < v := by
  constructor
  · intro hlt
    exact (cellMid_gt W w).trans hlt
  · intro hwv
    have hmem : v ∈ W.filter (fun x => w < x) := Finset.mem_filter.mpr ⟨hv, hwv⟩
    have hne : (W.filter (fun x => w < x)).Nonempty := ⟨v, hmem⟩
    unfold cellMid
    rw [dite_eq_left hne]
    have hle : (W.filter (fun x => w < x)).min' hne ≤ v := Finset.min'_le _ v hmem
    have hgt : w < (W.filter (fun x => w < x)).min' hne :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    linarith

private theorem cellMid_not_mem (W : Finset ℚ) (w : ℚ) : cellMid W w ∉ W := by
  intro hmem
  have hlt := (cellMid_lt_iff hmem).mpr (cellMid_gt W w)
  exact lt_irrefl _ hlt

private theorem cellReps_pos {W : Finset ℚ} {r : ℚ} (hr : r ∈ cellReps W) : 0 < r := by
  unfold cellReps at hr
  rcases Finset.mem_union.mp hr with hrW | hrI
  · exact (Finset.mem_filter.mp hrW).2
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hrI
    have hw0 : 0 ≤ w := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact le_rfl
      · exact (Finset.mem_filter.mp hw').2.le
    exact lt_of_le_of_lt hw0 (cellMid_gt _ w)

private theorem ratVal_mem_posCell {W : Finset ℚ} {r : ℚ} (hr : 0 < r) :
    (fun _ : Fin 1 => ratVal r) ∈ posCell W r := by
  refine ⟨one_lt_ratVal_iff.mpr hr, fun w _ _ => ?_⟩
  exact ⟨ratVal_lt_iff, ratVal_inj⟩

private theorem posCell_eq_of_inter {W : Finset ℚ} {r₁ r₂ : ℚ}
    (hr₁ : r₁ ∈ cellReps W) (hr₂ : r₂ ∈ cellReps W) {s : Fin 1 → GammaU}
    (hs₁ : s ∈ posCell W r₁) (hs₂ : s ∈ posCell W r₂) : r₁ = r₂ := by
  let Wp := W.filter (fun x => 0 < x)
  have hrel : ∀ w ∈ Wp, (r₁ < w ↔ r₂ < w) ∧ (r₁ = w ↔ r₂ = w) := by
    intro w hw
    obtain ⟨hwW, hwpos⟩ := Finset.mem_filter.mp hw
    have h1 := hs₁.2 w hwW hwpos
    have h2 := hs₂.2 w hwW hwpos
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  by_cases h1 : r₁ ∈ Wp
  · exact ((hrel r₁ h1).2.mp rfl).symm
  · by_cases h2 : r₂ ∈ Wp
    · exact (hrel r₂ h2).2.mpr rfl
    · have hm1 : r₁ ∈ (insert 0 Wp).image (cellMid Wp) := by
        rcases Finset.mem_union.mp hr₁ with h | h
        · exact absurd h h1
        · exact h
      have hm2 : r₂ ∈ (insert 0 Wp).image (cellMid Wp) := by
        rcases Finset.mem_union.mp hr₂ with h | h
        · exact absurd h h2
        · exact h
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hm2
      have hw₁0 : 0 ≤ w₁ := by
        rcases Finset.mem_insert.mp hw₁ with rfl | h
        · exact le_rfl
        · exact (Finset.mem_filter.mp h).2.le
      have hw₂0 : 0 ≤ w₂ := by
        rcases Finset.mem_insert.mp hw₂ with rfl | h
        · exact le_rfl
        · exact (Finset.mem_filter.mp h).2.le
      rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
      · have hw₂p : w₂ ∈ Wp := by
          rcases Finset.mem_insert.mp hw₂ with rfl | h
          · linarith
          · exact h
        have hlt1 : cellMid Wp w₁ < w₂ := (cellMid_lt_iff hw₂p).mpr hlt
        have hlt2 : cellMid Wp w₂ < w₂ := (hrel w₂ hw₂p).1.mp hlt1
        exact absurd hlt2 (not_lt.mpr (cellMid_gt Wp w₂).le)
      · rw [heq]
      · have hw₁p : w₁ ∈ Wp := by
          rcases Finset.mem_insert.mp hw₁ with rfl | h
          · linarith
          · exact h
        have hlt2 : cellMid Wp w₂ < w₁ := (cellMid_lt_iff hw₁p).mpr hgt
        have hlt1 : cellMid Wp w₁ < w₁ := (hrel w₁ hw₁p).1.mpr hlt2
        exact absurd hlt1 (not_lt.mpr (cellMid_gt Wp w₁).le)

private theorem posCell_disjoint {W : Finset ℚ} {r₁ r₂ : ℚ}
    (hr₁ : r₁ ∈ cellReps W) (hr₂ : r₂ ∈ cellReps W) (hne : r₁ ≠ r₂) :
    Disjoint (posCell W r₁) (posCell W r₂) :=
  Set.disjoint_left.mpr fun _ hs₁ hs₂ => hne (posCell_eq_of_inter hr₁ hr₂ hs₁ hs₂)

private theorem exists_mem_posCell (W : Finset ℚ) {s : Fin 1 → GammaU} (hs : 1 < s 0) :
    ∃ r ∈ cellReps W, s ∈ posCell W r := by
  let Wp := W.filter (fun x => 0 < x)
  by_cases hex : ∃ w ∈ Wp, s 0 = ratVal w
  · obtain ⟨w, hw, hsw⟩ := hex
    refine ⟨w, Finset.mem_union_left _ hw, hs, fun v _ _ => ?_⟩
    rw [hsw]
    exact ⟨ratVal_lt_iff, ratVal_inj⟩
  · push Not at hex
    let S := (insert 0 Wp).filter (fun w => ratVal w < s 0)
    have h0S : (0 : ℚ) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 Wp, by rwa [ratVal_zero]⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let w₀ := S.max' hSne
    have hw₀S : w₀ ∈ S := Finset.max'_mem S hSne
    obtain ⟨hw₀_ins, hw₀_lt⟩ := Finset.mem_filter.mp hw₀S
    refine ⟨cellMid Wp w₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw₀_ins), hs,
      fun v hvW hvpos => ?_⟩
    have hvp : v ∈ Wp := Finset.mem_filter.mpr ⟨hvW, hvpos⟩
    have hne_s : s 0 ≠ ratVal v := hex v hvp
    have hne_m : cellMid Wp w₀ ≠ v := fun he => cellMid_not_mem Wp w₀ (he ▸ hvp)
    refine ⟨?_, by simp [hne_s, hne_m]⟩
    rw [cellMid_lt_iff hvp]
    constructor
    · intro hsv
      exact ratVal_lt_iff.mp (hw₀_lt.trans hsv)
    · intro hwv
      have hnot : ¬ (ratVal v < s 0) := by
        intro hvs
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvp, hvs⟩
        exact not_lt.mpr (Finset.le_max' S v hvS) hwv
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne_s

open DiamondIntegral.Section4 in
private theorem posCell_definable (W : Finset ℚ) (r : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (posCell W r) := by
  let Wp := W.filter (fun x => 0 < x)
  have hpos : GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | 1 < s 0} :=
    GammaMapOrder.lt_maps_definable S_base (fun _ => 1) (fun s => s 0)
      (GammaDefinableMaps.constant_definable S_base 1 (GammaGroupNames.one_definable_base S_base))
      (GammaDefinableMaps.projection_definable S_base 0)
  have hcond : ∀ w : Wp, GammaOrderLogic.GammaDefinable S_base
      {s : Fin 1 → GammaU | (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} := by
    intro w
    rcases lt_trichotomy r w.val with hlt | heq | hgt
    · have hset : {s : Fin 1 → GammaU |
          (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} =
          {s : Fin 1 → GammaU | s 0 < ratVal w.val} := by
        ext s
        simp only [Set.mem_ofPred_eq, hlt, ne_of_lt hlt, iff_true, iff_false]
        exact ⟨fun h => h.1, fun h => ⟨h, ne_of_lt h⟩⟩
      rw [hset]
      exact GammaMapOrder.lt_maps_definable S_base (fun s => s 0) (fun _ => ratVal w.val)
        (GammaDefinableMaps.projection_definable S_base 0)
        (GammaDefinableMaps.constant_definable S_base (ratVal w.val) (ratVal_closure_S w.val))
    · have hset : {s : Fin 1 → GammaU |
          (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} =
          ratPoint w.val := by
        ext s
        simp only [Set.mem_ofPred_eq, ratPoint, heq, lt_irrefl, iff_false, iff_true]
        exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
      rw [hset]
      exact rationalPolyhedral_definable_S (isRationalPolyhedralSet_ratPoint w.val)
    · have hset : {s : Fin 1 → GammaU |
          (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} =
          {s : Fin 1 → GammaU | ratVal w.val < s 0} := by
        ext s
        simp only [Set.mem_ofPred_eq, not_lt.mpr hgt.le, ne_of_gt hgt, iff_false]
        exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.1) (Ne.symm h.2),
          fun h => ⟨not_lt.mpr h.le, ne_of_gt h⟩⟩
      rw [hset]
      exact GammaMapOrder.lt_maps_definable S_base (fun _ => ratVal w.val) (fun s => s 0)
        (GammaDefinableMaps.constant_definable S_base (ratVal w.val) (ratVal_closure_S w.val))
        (GammaDefinableMaps.projection_definable S_base 0)
  have hall : posCell W r = {s : Fin 1 → GammaU | 1 < s 0} ∩
      ⋂ w : Wp, {s : Fin 1 → GammaU |
        (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} := by
    ext s
    simp only [posCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Wp,
      Finset.mem_filter, and_imp]
  rw [hall]
  exact GammaRelationLogic.inter_definable_base S_base _ _ hpos
    (GammaQuantifierLogic.finite_iInter_definable_base S_base _ hcond)

private theorem constantOffWalls_mono {X : Type*} {W W' : Finset ℚ} (hsub : W ⊆ W')
    {F : ℚ → X} (hF : ConstantOffWalls W F) : ConstantOffWalls W' F :=
  fun s s' hs hs' hsW' hs'W' hside =>
    hF s s' hs hs' (fun h => hsW' (hsub h)) (fun h => hs'W' (hsub h))
      (fun w hw => hside w (hsub hw))

private theorem constantOffWalls_inv {X : Type*} {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    {F : ℚ → X} (hF : ConstantOffWalls W F) :
    ConstantOffWalls (W.image (·⁻¹)) (fun t => F t⁻¹) := by
  intro t t' ht ht' htW ht'W hside
  have ht_inv : t⁻¹ ∉ W := fun h => htW (by simpa [inv_inv] using Finset.mem_image_of_mem (·⁻¹) h)
  have ht'_inv : t'⁻¹ ∉ W := fun h => ht'W (by simpa [inv_inv] using Finset.mem_image_of_mem (·⁻¹) h)
  refine hF t⁻¹ t'⁻¹ (inv_pos.mpr ht) (inv_pos.mpr ht') ht_inv ht'_inv fun w hw => ?_
  have hwpos : 0 < w := hW w hw
  have hwinv : w⁻¹ ∈ W.image (·⁻¹) := Finset.mem_image_of_mem (·⁻¹) hw
  have hne : t ≠ w⁻¹ := fun h => htW (h ▸ hwinv)
  have hne' : t' ≠ w⁻¹ := fun h => ht'W (h ▸ hwinv)
  have hlt : t < w⁻¹ ↔ t' < w⁻¹ := hside w⁻¹ hwinv
  rw [inv_lt_comm₀ ht hwpos, inv_lt_comm₀ ht' hwpos]
  constructor
  · intro h
    have hnot : ¬ (t < w⁻¹) := not_lt.mpr h.le
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mpr hnot)) hne'.symm
  · intro h
    have hnot : ¬ (t' < w⁻¹) := not_lt.mpr h.le
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mp hnot)) hne.symm

open DiamondIntegral.Section4 in
private theorem stepIntegral_refine {W W' : Finset ℚ} (hsub : W ⊆ W')
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F)
    {I : Set (Fin 1 → GammaU)} (hI : GammaOrderLogic.GammaDefinable S_base I) :
    stepIntegral W F I = stepIntegral W' F I := by
  let sub (r : ℚ) : Finset ℚ :=
    (cellReps W').filter (fun r' => (fun _ : Fin 1 => ratVal r') ∈ posCell W r)
  have hmem_iff : ∀ r ∈ cellReps W, ∀ r' ∈ cellReps W', ∀ s ∈ posCell W' r',
      s ∈ posCell W r ↔ (fun _ : Fin 1 => ratVal r') ∈ posCell W r := by
    intro r _ r' hr' s hs'
    have hr'pos : 0 < r' := cellReps_pos hr'
    constructor
    · intro hs
      refine ⟨one_lt_ratVal_iff.mpr hr'pos, fun w hwW hwpos => ?_⟩
      have h1 := hs.2 w hwW hwpos
      have h2 := hs'.2 w (hsub hwW) hwpos
      rw [ratVal_lt_iff, ratVal_inj]
      exact ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
    · intro hrat
      refine ⟨hs'.1, fun w hwW hwpos => ?_⟩
      have h1 := hrat.2 w hwW hwpos
      have h2 := hs'.2 w (hsub hwW) hwpos
      rw [ratVal_lt_iff, ratVal_inj] at h1
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  have hcell_union : ∀ r ∈ cellReps W,
      I ∩ posCell W r = ⋃ r' ∈ sub r, (I ∩ posCell W' r') := by
    intro r hr
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iUnion, sub, Finset.mem_filter]
    constructor
    · rintro ⟨hsI, hs⟩
      obtain ⟨r', hr', hs'⟩ := exists_mem_posCell W' hs.1
      exact ⟨r', ⟨hr', (hmem_iff r hr r' hr' s hs').mp hs⟩, hsI, hs'⟩
    · rintro ⟨r', ⟨hr', hrat⟩, hsI, hs'⟩
      exact ⟨hsI, (hmem_iff r hr r' hr' s hs').mpr hrat⟩
  have hF_eq : ∀ r ∈ cellReps W, ∀ r' ∈ sub r, F r' = F r := by
    intro r hr r' hr'sub
    obtain ⟨hr', hrat⟩ := Finset.mem_filter.mp hr'sub
    have hrpos : 0 < r := cellReps_pos hr
    have hr'pos : 0 < r' := cellReps_pos hr'
    by_cases hrW : r ∈ W
    · have heq : r' = r :=
        ratVal_inj.mp ((hrat.2 r hrW hrpos).2.mpr rfl)
      rw [heq]
    · have hr'W : r' ∉ W := by
        intro hmem
        have heq : r = r' := (hrat.2 r' hmem hr'pos).2.mp rfl
        exact hrW (heq ▸ hmem)
      refine hF r' r hr'pos hrpos hr'W hrW fun w hw => ?_
      by_cases hwpos : 0 < w
      · exact ratVal_lt_iff.symm.trans (hrat.2 w hw hwpos).1
      · have hwle : w ≤ 0 := le_of_not_gt hwpos
        simp [not_lt.mpr (hwle.trans hr'pos.le), not_lt.mpr (hwle.trans hrpos.le)]
  have hstep1 : stepIntegral W F I =
      ∑ r ∈ cellReps W, ∑ r' ∈ sub r, chiOf S_base (I ∩ posCell W' r') • F r' := by
    unfold stepIntegral
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hcell_union r hr, chiOf_biUnion_disjoint (sub r) (fun r' => I ∩ posCell W' r')
      (fun r' _ => GammaRelationLogic.inter_definable_base S_base _ _ hI (posCell_definable W' r'))
      (fun r₁ hr₁ r₂ hr₂ hne =>
        (posCell_disjoint (Finset.mem_filter.mp hr₁).1 (Finset.mem_filter.mp hr₂).1 hne).mono
          Set.inter_subset_right Set.inter_subset_right)]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun r' hr' => by rw [hF_eq r hr r' hr']
  rw [hstep1]
  unfold stepIntegral
  have hdisj_sub : (cellReps W : Set ℚ).PairwiseDisjoint sub := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (sub r₁) (sub r₂)
    rw [Finset.disjoint_left]
    intro r' hr'1 hr'2
    exact hne (posCell_eq_of_inter hr₁ hr₂ (Finset.mem_filter.mp hr'1).2 (Finset.mem_filter.mp hr'2).2)
  have hbiUnion : (cellReps W).biUnion sub = cellReps W' := by
    ext r'
    simp only [Finset.mem_biUnion, sub, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hr', _⟩
      exact hr'
    · intro hr'
      obtain ⟨r, hr, hrat⟩ := exists_mem_posCell W (s := fun _ => ratVal r')
        (one_lt_ratVal_iff.mpr (cellReps_pos hr'))
      exact ⟨r, hr, hr', hrat⟩
  rw [← Finset.sum_biUnion hdisj_sub, hbiUnion]

private theorem exists_walls_milnorOnValues {m : ℕ}
    (B : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) m 0))
    (h φ : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    ∃ W : Finset ℚ, (∀ w ∈ W, 0 < w) ∧
      ConstantOffWalls W
        (fun s => milnorOnValues B h φ (ratPoint s) (isRationalPolyhedralSet_ratPoint s)) := by
  obtain ⟨N, E, k, 𝒟, _, _, h_int, pts, hpts⟩ := milnorOnValues_decomposition B h φ
  refine ⟨pts.filter (fun q => 0 < q), fun w hw => (Finset.mem_filter.mp hw).2, ?_⟩
  intro s s' hs hs' hsW hs'W hside
  dsimp only
  rw [h_int (ratPoint s) (isRationalPolyhedralSet_ratPoint s),
    h_int (ratPoint s') (isRationalPolyhedralSet_ratPoint s')]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [intChi_polyFibreChi_ratPoint, intChi_polyFibreChi_ratPoint]
  congr 1
  refine hpts ν (ratVal s) (ratVal s') fun q hq => ?_
  rw [ratVal_lt_iff, ratVal_lt_iff, ratVal_inj, ratVal_inj]
  by_cases hqpos : 0 < q
  · have hqW : q ∈ pts.filter (fun x => 0 < x) := Finset.mem_filter.mpr ⟨hq, hqpos⟩
    have hns : s ≠ q := fun h => hsW (h ▸ hqW)
    have hns' : s' ≠ q := fun h => hs'W (h ▸ hqW)
    exact ⟨hside q hqW, by simp [hns, hns']⟩
  · have hqle : q ≤ 0 := le_of_not_gt hqpos
    have hns : s ≠ q := ne_of_gt (lt_of_le_of_lt hqle hs)
    have hns' : s' ≠ q := ne_of_gt (lt_of_le_of_lt hqle hs')
    simp [not_lt.mpr (hqle.trans hs.le), not_lt.mpr (hqle.trans hs'.le), hns, hns']

open DiamondIntegral.Section4 in
private theorem milnorOnValues_eq_stepIntegral {m : ℕ}
    (B : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) m 0))
    (h φ : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (W : Finset ℚ)
    (hconst : ConstantOffWalls W
      (fun s => milnorOnValues B h φ (ratPoint s) (isRationalPolyhedralSet_ratPoint s)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (hIpos : ∀ s ∈ I, 1 < s 0) :
    milnorOnValues B h φ I hI =
      stepIntegral W
        (fun s => milnorOnValues B h φ (ratPoint s) (isRationalPolyhedralSet_ratPoint s)) I := by
  obtain ⟨N, E, k, 𝒟, _, _, h_int, pts, hpts⟩ := milnorOnValues_decomposition B h φ
  let W' : Finset ℚ := W ∪ pts.filter (fun q => 0 < q)
  have hIdef : GammaOrderLogic.GammaDefinable S_base I := rationalPolyhedral_definable_S hI
  rw [stepIntegral_refine Finset.subset_union_left hconst hIdef]
  let c (ν : Fin N) (r : ℚ) : ℤ :=
    chiOf (GammaBaseExtension.withGamma S_base {ratVal r}) (polyFibre (𝒟 ν) (ratVal r))
  have hc_const : ∀ (ν : Fin N), ∀ r ∈ cellReps W', ∀ s ∈ posCell W' r,
      chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) (polyFibre (𝒟 ν) (s 0)) = c ν r := by
    intro ν r hr s hs
    have hrange : Set.range s = {s 0} := by
      ext x
      simp [Fin.exists_fin_one, eq_comm]
    rw [hrange]
    refine hpts ν (s 0) (ratVal r) fun q hq => ?_
    have hrpos : 0 < r := cellReps_pos hr
    by_cases hqpos : 0 < q
    · have hqW' : q ∈ W' := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hqpos⟩)
      have hcell := hs.2 q hqW' hqpos
      rw [ratVal_lt_iff, ratVal_inj]
      exact hcell
    · have hqle : q ≤ 0 := le_of_not_gt hqpos
      have hq1 : ratVal q ≤ 1 := by
        rw [← ratVal_zero]
        exact ratVal_le_iff.mpr hqle
      have hlt_s : ratVal q < s 0 := lt_of_le_of_lt hq1 hs.1
      have hlt_r : ratVal q < ratVal r := ratVal_lt_iff.mpr (lt_of_le_of_lt hqle hrpos)
      simp [not_lt.mpr hlt_s.le, not_lt.mpr hlt_r.le, ne_of_gt hlt_s, ne_of_gt hlt_r]
  have h_int_ν : ∀ ν : Fin N,
      intChi S_base (polyFibreChi (𝒟 ν) I) =
        ∑ r ∈ cellReps W', c ν r * chiOf S_base (I ∩ posCell W' r) := by
    intro ν
    refine intChi_finset_sum_indicator (cellReps W') (c ν) (fun r => I ∩ posCell W' r)
      (fun r _ => GammaRelationLogic.inter_definable_base S_base _ _ hIdef (posCell_definable W' r))
      _ fun s => ?_
    by_cases hsI : s ∈ I
    · obtain ⟨r₀, hr₀, hsr₀⟩ := exists_mem_posCell W' (hIpos s hsI)
      rw [Finset.sum_eq_single r₀]
      · simp only [polyFibreChi, Set.mem_inter_iff, hsI, hsr₀, and_self, ite_true]
        exact hc_const ν r₀ hr₀ s hsr₀
      · intro r hr hne
        have hnot : s ∉ posCell W' r := fun hsr =>
          Set.disjoint_left.mp (posCell_disjoint hr₀ hr hne.symm) hsr₀ hsr
        simp [hnot]
      · intro hnot
        exact absurd hr₀ hnot
    · simp only [polyFibreChi, ite_eq_right hsI]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [hsI]
  rw [h_int I hI]
  calc
    ∑ ν, intChi S_base (polyFibreChi (𝒟 ν) I) • E ν
        = ∑ ν, (∑ r ∈ cellReps W', c ν r * chiOf S_base (I ∩ posCell W' r)) • E ν :=
          Finset.sum_congr rfl fun ν _ => by rw [h_int_ν ν]
    _ = ∑ ν, ∑ r ∈ cellReps W', (chiOf S_base (I ∩ posCell W' r) * c ν r) • E ν :=
          Finset.sum_congr rfl fun ν _ => by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]
    _ = ∑ r ∈ cellReps W', ∑ ν, chiOf S_base (I ∩ posCell W' r) • (c ν r • E ν) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ν _ => mul_smul _ _ _
    _ = ∑ r ∈ cellReps W', chiOf S_base (I ∩ posCell W' r) • (∑ ν, c ν r • E ν) :=
          Finset.sum_congr rfl fun r _ => (Finset.smul_sum).symm
    _ = stepIntegral W'
          (fun s => milnorOnValues B h φ (ratPoint s) (isRationalPolyhedralSet_ratPoint s)) I := by
          unfold stepIntegral
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          dsimp only
          rw [h_int (ratPoint r) (isRationalPolyhedralSet_ratPoint r)]
          exact Finset.sum_congr rfl fun ν _ => by rw [intChi_polyFibreChi_ratPoint]

/-- **Proposition 5.1 (a) (the walls of the slice functions).** There is a finite set
`W_sl = W_sl(g, f) ⊆ ℚ⁺` such that `A_g` and `A_f` are constant on the rational points of each open
interval between consecutive points of `{0} ∪ W_sl ∪ {∞}`. -/
theorem proposition_5_1_a : ∃ W : Finset ℚ, IsSliceWallSet A g f W := by
  obtain ⟨Wg, hWg_pos, hWg_const⟩ := exists_walls_milnorOnValues A g f
  obtain ⟨Wf', hWf'_pos, hWf'_const⟩ := exists_walls_milnorOnValues A f g
  let Wf := Wf'.image (·⁻¹)
  have hWf_pos : ∀ w ∈ Wf, 0 < w := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact inv_pos.mpr (hWf'_pos v hv)
  have hWf_const : ConstantOffWalls Wf (sliceF A g f) :=
    constantOffWalls_inv hWf'_pos hWf'_const
  refine ⟨Wg ∪ Wf, ?_, constantOffWalls_mono Finset.subset_union_left hWg_const,
    constantOffWalls_mono Finset.subset_union_right hWf_const⟩
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · exact hWg_pos w hw
  · exact hWf_pos w hw

/-- **Proposition 5.1 (b).** For every finite set `W ⊆ ℚ⁺` and every rational polyhedral set
`I ⊆ Γ_{>0}`:

* if `A_g` is constant on the rational points of each open interval between consecutive points of
  `{0} ∪ W ∪ {∞}`, then `𝒮_g([v(f) ∈ I]) = ∫_I A_g(s) dχ_b(s)`, the integral computed with `W`;
* if `A_f` is constant on the rational points of each open interval between consecutive points of
  `{0} ∪ W ∪ {∞}`, then `𝒮_f([v(g) ∈ I]) = ∫_I Ã_f(t') dχ_b(t')`, the integral computed with
  `W⁻¹ = {1/w : w ∈ W}`, off which `Ã_f` is constant.

Since `W` is arbitrary, the integral does not depend on it. -/
theorem proposition_5_1_b (W : Finset ℚ) (hW : ∀ w ∈ W, 0 < w) :
    (ConstantOffWalls W (sliceG A g f) →
      ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I), (∀ s ∈ I, 1 < s 0) →
        milnorOnValues A g f I hI = stepIntegral W (sliceG A g f) I) ∧
    (ConstantOffWalls W (sliceF A g f) →
      ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I), (∀ s ∈ I, 1 < s 0) →
        milnorOnValues A f g I hI = stepIntegral (W.image (·⁻¹)) (sliceFTilde A g f) I) := by
  constructor
  · intro hconst I hI hIpos
    exact milnorOnValues_eq_stepIntegral A g f W hconst I hI hIpos
  · intro hconst I hI hIpos
    have hconst' : ConstantOffWalls (W.image (·⁻¹)) (sliceFTilde A g f) := by
      have hinv := constantOffWalls_inv hW hconst
      have hfun : (fun t => sliceF A g f t⁻¹) = sliceFTilde A g f :=
        funext fun t => (sliceFTilde_eq_sliceF_inv A g f t).symm
      rwa [hfun] at hinv
    exact milnorOnValues_eq_stepIntegral A f g (W.image (·⁻¹)) hconst' I hI hIpos

/-- **Proposition 5.1 (the walls of the slice functions).** There is a finite set
`W_sl = W_sl(g, f) ⊆ ℚ⁺` such that

* (a) `A_g` and `A_f` are constant on the rational points of each open interval between consecutive
  points of `{0} ∪ W_sl ∪ {∞}`;
* (b) for every rational polyhedral set `I ⊆ Γ_{>0}`,
  `𝒮_g([v(f) ∈ I]) = ∫_I A_g(s) dχ_b(s)` and `𝒮_f([v(g) ∈ I]) = ∫_I Ã_f(t') dχ_b(t')`. -/
theorem proposition_5_1 : ∃ W : Finset ℚ, IsSliceWallSet A g f W ∧
    ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I), (∀ s ∈ I, 1 < s 0) →
      milnorOnValues A g f I hI = stepIntegral W (sliceG A g f) I ∧
        milnorOnValues A f g I hI = stepIntegral (W.image (·⁻¹)) (sliceFTilde A g f) I := by
  obtain ⟨W, hW⟩ := proposition_5_1_a A g f
  obtain ⟨hG, hF⟩ := proposition_5_1_b A g f W hW.1
  exact ⟨W, hW, fun I hI hIpos => ⟨hG hW.2.1 I hI hIpos, hF hW.2.2 I hI hIpos⟩⟩

/-! ## The jumps (5.5) -/

/-- `F(w⁻)`: the value of `F` on the rational points immediately to the left of `w`, if `F` is
constant on some interval `(w − ε, w)` (and `0` otherwise). -/
def leftLimit (F : ℚ → KMuHatVar) (w : ℚ) : KMuHatVar :=
  if h : ∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w - ε < s → s < w → F s = c then h.choose
  else 0

/-- `F(w⁺)`: the value of `F` on the rational points immediately to the right of `w`, if `F` is
constant on some interval `(w, w + ε)` (and `0` otherwise). -/
def rightLimit (F : ℚ → KMuHatVar) (w : ℚ) : KMuHatVar :=
  if h : ∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w < s → s < w + ε → F s = c then h.choose
  else 0

/-- The jump `J_g(w) = A_g(w) − A_g(w⁻)` (5.5). -/
def jumpG (w : ℚ) : KMuHatVar := sliceG A g f w - leftLimit (sliceG A g f) w

/-- The jump `J_f(w) = A_f(w) − A_f(w⁺)` (5.5). -/
def jumpF (w : ℚ) : KMuHatVar := sliceF A g f w - rightLimit (sliceF A g f) w

private theorem exists_nhd_const_of_not_mem {W : Finset ℚ} {w : ℚ} (hw : 0 < w) (hwW : w ∉ W) :
    ∃ ε : ℚ, 0 < ε ∧ ε < w ∧ (∀ v ∈ W, ε < |v - w|) ∧
      (∀ {X : Type*} {F : ℚ → X}, ConstantOffWalls W F → ∀ s : ℚ, |s - w| ≤ ε → F s = F w) := by
  let D : Finset ℚ := insert w (W.image (fun v => |v - w|))
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hw
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd'
      have hne : v ≠ w := fun h => hwW (h ▸ hv)
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
  let m := D.min' hDne
  have hm_pos : 0 < m := hDpos m (Finset.min'_mem D hDne)
  have hm_le_w : m ≤ w := Finset.min'_le D w (Finset.mem_insert_self _ _)
  refine ⟨m / 2, by linarith, by linarith, ?_, ?_⟩
  · intro v hv
    have hm_le : m ≤ |v - w| :=
      Finset.min'_le D |v - w| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
    linarith
  · intro X F hF s hs
    have hsw : |s - w| < w := by linarith
    have hspos : 0 < s := by
      have := (abs_lt.mp hsw).1
      linarith
    have hsW : s ∉ W := by
      intro hmem
      have hm_le : m ≤ |s - w| :=
        Finset.min'_le D |s - w| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
      linarith
    refine hF s w hspos hw hsW hwW fun v hv => ?_
    have hm_le : m ≤ |v - w| :=
      Finset.min'_le D |v - w| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
    have hlt_abs : |s - w| < |v - w| := by linarith
    have hne : v ≠ w := fun h => hwW (h ▸ hv)
    rcases lt_or_gt_of_ne hne with hvw | hwv
    · have habs : |v - w| = w - v := by
        rw [abs_of_neg (sub_neg.mpr hvw), neg_sub]
      have hs1 := (abs_lt.mp (habs ▸ hlt_abs)).1
      have hvs : v < s := by linarith
      simp [not_lt.mpr hvs.le, not_lt.mpr hvw.le]
    · have habs : |v - w| = v - w := abs_of_pos (sub_pos.mpr hwv)
      have hs2 := (abs_lt.mp (habs ▸ hlt_abs)).2
      have hsv : s < v := by linarith
      simp [hsv, hwv]

/-- If `F` is constant off the walls `W` and no point of `W` lies in `[s, w)`, with `0 < s < w`, then
`F(w⁻) = F(s)`. -/
theorem leftLimit_eq {W : Finset ℚ} {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) {w s : ℚ}
    (hs : 0 < s) (hsw : s < w) (hgap : ∀ v ∈ W, ¬ (s ≤ v ∧ v < w)) : leftLimit F w = F s := by
  have hconst : ∀ t : ℚ, w - (w - s) < t → t < w → F t = F s := by
    intro t hst htw
    have hst' : s < t := by linarith
    have hsW : s ∉ W := fun h => hgap s h ⟨le_rfl, hsw⟩
    have htW : t ∉ W := fun h => hgap t h ⟨hst'.le, htw⟩
    refine hF t s (hs.trans hst') hs htW hsW fun v hv => ?_
    constructor
    · intro htv
      exact hst'.trans htv
    · intro hsv
      have hvw : w ≤ v := le_of_not_gt fun hlt => hgap v hv ⟨hsv.le, hlt⟩
      exact htw.trans_le hvw
  have hex : ∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, w - ε < t → t < w → F t = c :=
    ⟨F s, w - s, sub_pos.mpr hsw, hconst⟩
  unfold leftLimit
  rw [dite_eq_left hex]
  obtain ⟨ε₂, hε₂, hF₂⟩ := hex.choose_spec
  let δ := min (w - s) ε₂ / 2
  have hδ_pos : 0 < δ := by
    have : 0 < min (w - s) ε₂ := lt_min (sub_pos.mpr hsw) hε₂
    dsimp only [δ]
    linarith
  have hδ_le1 : δ < w - s := by
    have : min (w - s) ε₂ ≤ w - s := min_le_left _ _
    dsimp only [δ]
    linarith
  have hδ_le2 : δ < ε₂ := by
    have : min (w - s) ε₂ ≤ ε₂ := min_le_right _ _
    dsimp only [δ]
    linarith
  have h1 := hF₂ (w - δ) (by linarith) (by linarith)
  have h2 := hconst (w - δ) (by linarith) (by linarith)
  exact h1.symm.trans h2

/-- If `F` is constant off the walls `W` and no point of `W` lies in `(w, s]`, with `0 ≤ w < s`, then
`F(w⁺) = F(s)`. -/
theorem rightLimit_eq {W : Finset ℚ} {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) {w s : ℚ}
    (hw : 0 ≤ w) (hws : w < s) (hgap : ∀ v ∈ W, ¬ (w < v ∧ v ≤ s)) : rightLimit F w = F s := by
  have hconst : ∀ t : ℚ, w < t → t < w + (s - w) → F t = F s := by
    intro t hwt hts
    have hts' : t < s := by linarith
    have hsW : s ∉ W := fun h => hgap s h ⟨hws, le_rfl⟩
    have htW : t ∉ W := fun h => hgap t h ⟨hwt, hts'.le⟩
    refine hF t s (lt_of_le_of_lt hw hwt) (lt_of_le_of_lt hw hws) htW hsW fun v hv => ?_
    constructor
    · intro htv
      exact lt_of_not_ge fun hvs => hgap v hv ⟨hwt.trans htv, hvs⟩
    · intro hsv
      exact hts'.trans hsv
  have hex : ∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, w < t → t < w + ε → F t = c :=
    ⟨F s, s - w, sub_pos.mpr hws, hconst⟩
  unfold rightLimit
  rw [dite_eq_left hex]
  obtain ⟨ε₂, hε₂, hF₂⟩ := hex.choose_spec
  let δ := min (s - w) ε₂ / 2
  have hδ_pos : 0 < δ := by
    have : 0 < min (s - w) ε₂ := lt_min (sub_pos.mpr hws) hε₂
    dsimp only [δ]
    linarith
  have hδ_le1 : δ < s - w := by
    have : min (s - w) ε₂ ≤ s - w := min_le_left _ _
    dsimp only [δ]
    linarith
  have hδ_le2 : δ < ε₂ := by
    have : min (s - w) ε₂ ≤ ε₂ := min_le_right _ _
    dsimp only [δ]
    linarith
  have h1 := hF₂ (w + δ) (by linarith) (by linarith)
  have h2 := hconst (w + δ) (by linarith) (by linarith)
  exact h1.symm.trans h2

/-- The jump `J_g(w)` vanishes for `w ∉ W_sl`. -/
theorem jumpG_eq_zero_of_not_mem {W : Finset ℚ} (hW : IsSliceWallSet A g f W) {w : ℚ} (hw : 0 < w)
    (hwW : w ∉ W) : jumpG A g f w = 0 := by
  obtain ⟨ε, hε0, hεw, hgap, hconst⟩ := exists_nhd_const_of_not_mem hw hwW
  unfold jumpG
  have hlim : leftLimit (sliceG A g f) w = sliceG A g f (w - ε) := by
    refine leftLimit_eq hW.2.1 (by linarith) (by linarith) fun v hv h => ?_
    have hlt := hgap v hv
    have habs : |v - w| = w - v := by
      rw [abs_of_neg (sub_neg.mpr h.2), neg_sub]
    linarith
  rw [hlim, hconst hW.2.1 (w - ε) (by simp [abs_of_pos hε0]), sub_self]

/-- The jump `J_f(w)` vanishes for `w ∉ W_sl`. -/
theorem jumpF_eq_zero_of_not_mem {W : Finset ℚ} (hW : IsSliceWallSet A g f W) {w : ℚ} (hw : 0 < w)
    (hwW : w ∉ W) : jumpF A g f w = 0 := by
  obtain ⟨ε, hε0, _, hgap, hconst⟩ := exists_nhd_const_of_not_mem hw hwW
  unfold jumpF
  have hlim : rightLimit (sliceF A g f) w = sliceF A g f (w + ε) := by
    refine rightLimit_eq hW.2.2 hw.le (by linarith) fun v hv h => ?_
    have hlt := hgap v hv
    have habs : |v - w| = v - w := abs_of_pos (sub_pos.mpr h.1)
    linarith
  rw [hlim, hconst hW.2.2 (w + ε) (by simp [abs_of_pos hε0]), sub_self]

/-! ## The intrinsic walls -/

/-- The set of points `w ∈ ℚ⁺` at which `A_g` or `A_f` is not locally constant. -/
def nonLocallyConstant : Set ℚ :=
  {w | 0 < w ∧ ¬ ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, 0 < s → |s - w| < ε →
    sliceG A g f s = sliceG A g f w ∧ sliceF A g f s = sliceF A g f w}

/-- The set of points at which `A_g` or `A_f` is not locally constant is contained in every set
`W_sl` of Proposition 5.1. -/
theorem nonLocallyConstant_subset {W : Finset ℚ} (hW : IsSliceWallSet A g f W) :
    nonLocallyConstant A g f ⊆ ↑W := by
  intro w hw
  by_contra hwW
  obtain ⟨ε, hε0, _, _, hconst⟩ := exists_nhd_const_of_not_mem hw.1 hwW
  exact hw.2 ⟨ε, hε0, fun s _ hs => ⟨hconst hW.2.1 s hs.le, hconst hW.2.2 s hs.le⟩⟩

end AllExponent.Section5
