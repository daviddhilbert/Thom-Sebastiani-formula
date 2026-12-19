import AllExponentSection5

/-! # Section 6: common definitions

Data over `ℂ` (the paper's tube `𝒳`, the functions `g`, `f`, `h`, `φ`) are sets
`A ⊆ VF^n` and maps definable over `ℂ` (`C_base`). They are regarded over `𝕊₀ = ℂ ∪ ℚ` by
`setCToS0`, `mapCToS0` (Section 5), and over `𝕊 = ℂ((t))` by `mixedToS`, `vfMapToS` (Section 4).

* Sets of values: the open ray `(q, ∞)` (`ratIoi`), the half-open interval `(a, b]` (`ratIoc`), and
  `mI = {m s : s ∈ I}` for `I ⊆ Γ^s` (`scaleSet`; in the multiplicative notation of `Γ`, `s ↦ s^m`
  coordinatewise). All three are rational polyhedral.
* `valueRestrictTuple A φ I`: `A ∩ {v(φ) ∈ I}` for a tuple `φ = (φ_1, …, φ_s) : A → VF^s` and a
  rational polyhedral set `I ⊆ Γ^s`; `milnorOnValuesTuple A h φ I = 𝒮_h([A ∩ {v(φ) ∈ I}])`. For
  `s = 1` these are Section 4's `valueRestrict` and Section 5's `milnorOnValues`.
* `powMap h m = h^m`, for `h` over `ℂ`.
* `milnorOpC A h = 𝒮_h([A])` and `milnorOpZero A h φ = 𝒮_h([Z_φ])`, with the zero set
  `Z_φ = zeroLocusC A φ = {x ∈ A : φ(x) = 0}` (Section 2's `zeroLocus`, kept over `ℂ`), for `A`,
  `h`, `φ` over `ℂ`.
* `regionLt A h₁ h₂ a b`: the region `a v(h₁) < b v(h₂)` of `A` (`a, b ∈ ℤ⁺`), with `v(0) = ∞`, written
  `v(h₁^a) < v(h₂^b)`. So `h₁ ≠ 0` on it, and `h₂ = 0` is allowed.
* `sumPowMap g f N M = g^N + f^M` (over `𝕊₀`, with Section 4's `sumMap`), and the tails of
  Proposition 6.2: `tailG A g f N M = T_g` and `tailF A g f N M = T_f`, the contributions to
  `𝒮_{g^N + f^M}` of the regions `N v(g) < M v(f)` and `M v(f) < N v(g)`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section6

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5

/-! ## Sets of values -/

/-- The open ray `(q, ∞) = {s ∈ Γ : s > q}`. -/
def ratIoi (q : ℚ) : Set (Fin 1 → GammaU) := {s | ratVal q < s 0}

/-- The half-open interval `(a, b] = {s ∈ Γ : a < s ≤ b}`. -/
def ratIoc (a b : ℚ) : Set (Fin 1 → GammaU) := {s | ratVal a < s 0 ∧ s 0 ≤ ratVal b}

/-- The open ray `(q, ∞)` is a rational polyhedral set. -/
theorem isRationalPolyhedralSet_ratIoi (q : ℚ) : IsRationalPolyhedralSet (ratIoi q) := by
  refine ⟨1, ![![1] ], ![q], fun b => !(b 0), ?_⟩
  ext s
  simp only [ratIoi, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, zpow_one, Bool.not_eq_true', decide_eq_false_iff_not, not_le]

/-- The half-open interval `(a, b]` is a rational polyhedral set. -/
theorem isRationalPolyhedralSet_ratIoc (a b : ℚ) : IsRationalPolyhedralSet (ratIoc a b) := by
  refine ⟨2, ![![1], ![1] ], ![a, b], fun c => !(c 0) && c 1, ?_⟩
  ext s
  simp only [ratIoc, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_le]

/-- `mI = {m s : s ∈ I}` for `I ⊆ Γ^s` and `m ∈ ℤ⁺`. In the multiplicative notation of `Γ`, the
`m`-th power of every coordinate. -/
def scaleSet {s : ℕ} (m : ℕ+) (I : Set (Fin s → GammaU)) : Set (Fin s → GammaU) :=
  (fun t i => t i ^ (m : ℕ)) '' I

private theorem ratVal_pnatMul (m : ℕ+) (q : ℚ) :
    ratVal ((m : ℚ) * q) = ratVal q ^ (m : ℕ) := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, DiamondIntegral.Section8.GammaCells.ι_npow,
    mul_smul, DiamondIntegral.Section8.GammaCells.ι_qpow]
  simpa only [PNat.val_ofNat] using
    Nat.cast_smul_eq_nsmul ℚ (m : ℕ) (q • DiamondIntegral.Section8.GammaCells.ι tVal)

private theorem gamma_pow_strictMono (m : ℕ+) :
    StrictMono (fun x : GammaU => x ^ (m : ℕ)) := by
  intro x y hxy
  have h : ∀ k : ℕ, (k + 1) • DiamondIntegral.Section8.GammaCells.ι x <
      (k + 1) • DiamondIntegral.Section8.GammaCells.ι y := by
    intro k
    induction k with
    | zero =>
      simpa only [zero_add, one_smul] using
        DiamondIntegral.Section8.GammaCells.ι_lt_iff.mpr hxy
    | succ k ih =>
      rw [add_nsmul _ (k + 1) 1, add_nsmul _ (k + 1) 1, one_nsmul, one_nsmul]
      exact add_lt_add ih (DiamondIntegral.Section8.GammaCells.ι_lt_iff.mpr hxy)
  rw [← DiamondIntegral.Section8.GammaCells.ι_lt_iff,
    DiamondIntegral.Section8.GammaCells.ι_npow, DiamondIntegral.Section8.GammaCells.ι_npow]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  rw [hk]
  exact h k

private theorem monomial_pow {s : ℕ} (t : Fin s → GammaU) (a : Fin s → ℤ) (m : ℕ) :
    monomial (fun i => t i ^ m) a = monomial t a ^ m := by
  unfold monomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [← zpow_natCast (t i) m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- `mI` is rational polyhedral if `I` is. -/
theorem isRationalPolyhedralSet_scaleSet {s : ℕ} (m : ℕ+) (I : Set (Fin s → GammaU))
    (hI : IsRationalPolyhedralSet I) : IsRationalPolyhedralSet (scaleSet m I) := by
  obtain ⟨N, a, q, β, rfl⟩ := hI
  refine ⟨N, a, fun i => (m : ℚ) * q i, β, ?_⟩
  have hmem (u : Fin s → GammaU) (i : Fin N) :
      ((fun j => u j ^ (m : ℕ)) ∈ ratHalfspace (a i) ((m : ℚ) * q i)) ↔
        u ∈ ratHalfspace (a i) (q i) := by
    simp only [ratHalfspace, Set.mem_ofPred_eq, monomial_pow, ratVal_pnatMul,
      (gamma_pow_strictMono m).le_iff_le]
  ext t
  simp only [scaleSet, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa only [hmem u] using hu
  · intro ht
    let u : Fin s → GammaU := fun j => RootableBy.root (t j) (m : ℕ)
    have hu : (fun j => u j ^ (m : ℕ)) = t :=
      funext fun j => RootableBy.root_cancel (t j) m.ne_zero
    refine ⟨u, ?_, hu⟩
    rw [← hu] at ht
    simpa only [hmem u] using ht

/-- `m (q, ∞) = (m q, ∞)`. -/
theorem scaleSet_ratIoi (m : ℕ+) (q : ℚ) : scaleSet m (ratIoi q) = ratIoi ((m : ℚ) * q) := by
  ext t
  simp only [scaleSet, ratIoi, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [ratVal_pnatMul]
    exact gamma_pow_strictMono m hu
  · intro ht
    let u : Fin 1 → GammaU := fun i => RootableBy.root (t i) (m : ℕ)
    have hu : (fun i => u i ^ (m : ℕ)) = t :=
      funext fun i => RootableBy.root_cancel (t i) m.ne_zero
    refine ⟨u, ?_, hu⟩
    rw [← (gamma_pow_strictMono m).lt_iff_lt, ← ratVal_pnatMul, congrFun hu 0]
    exact ht

/-- `m (a, b] = (m a, m b]`. -/
theorem scaleSet_ratIoc (m : ℕ+) (a b : ℚ) :
    scaleSet m (ratIoc a b) = ratIoc ((m : ℚ) * a) ((m : ℚ) * b) := by
  ext t
  simp only [scaleSet, ratIoc, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨ha, hb⟩, rfl⟩
    rw [ratVal_pnatMul, ratVal_pnatMul]
    exact ⟨gamma_pow_strictMono m ha, (gamma_pow_strictMono m).monotone hb⟩
  · rintro ⟨ha, hb⟩
    let u : Fin 1 → GammaU := fun i => RootableBy.root (t i) (m : ℕ)
    have hu : (fun i => u i ^ (m : ℕ)) = t :=
      funext fun i => RootableBy.root_cancel (t i) m.ne_zero
    refine ⟨u, ⟨?_, ?_⟩, hu⟩
    · rw [← (gamma_pow_strictMono m).lt_iff_lt, ← ratVal_pnatMul, congrFun hu 0]
      exact ha
    · rw [← (gamma_pow_strictMono m).le_iff_le, ← ratVal_pnatMul, congrFun hu 0]
      exact hb

/-! ## Value restrictions for tuples of functions -/

variable {n : ℕ}

open DiamondIntegral.Section4 in
private theorem gammaProdMap_definable (B : Base (M := 𝕌)) {m : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin m → GammaU) → GammaU)
    (hf : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (f a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := m) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

open DiamondIntegral.Section4 in
private theorem monomialMap_definable (B : Base (M := 𝕌)) {m : ℕ} (a : Fin m → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin m → GammaU => monomial s a) :=
  gammaProdMap_definable B Finset.univ (fun i s => s i ^ a i) fun i _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B i) (a i)

open DiamondIntegral.Section4 in
private theorem ratHalfspace_definable_base (B : Base (M := 𝕌))
    (hrat : ∀ q : ℚ, GammaDefinableClosureAtBase B (ratVal q))
    {m : ℕ} (a : Fin m → ℤ) (q : ℚ) :
    GammaOrderLogic.GammaDefinable B (ratHalfspace a q) := by
  have hset : ratHalfspace a q = ({s : Fin m → GammaU | ratVal q < monomial s a})ᶜ := by
    ext s
    simp [ratHalfspace]
  rw [hset]
  exact GammaRelationLogic.complement_definable_base B _
    (GammaMapOrder.lt_maps_definable B _ _
      (GammaDefinableMaps.constant_definable B (ratVal q) (hrat q))
      (monomialMap_definable B a))

open DiamondIntegral.Section4 in
private theorem rationalPolyhedral_definable_base (B : Base (M := 𝕌))
    (hrat : ∀ q : ℚ, GammaDefinableClosureAtBase B (ratVal q))
    {m : ℕ} {D : Set (Fin m → GammaU)} (hD : IsRationalPolyhedralSet D) :
    GammaOrderLogic.GammaDefinable B D := by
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
  refine GammaQuantifierLogic.finite_iUnion_definable_base B _ fun σ => ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base B _ fun i => ?_
  by_cases hσi : σ.val i = true
  · rw [ite_eq_left hσi]
    exact ratHalfspace_definable_base B hrat (a i) (q i)
  · rw [ite_eq_right hσi]
    exact GammaRelationLogic.complement_definable_base B _
      (ratHalfspace_definable_base B hrat (a i) (q i))

private def rvOfVFMapS6 (B : Base (M := 𝕌)) (m : ℕ) :
    GammaGroundMap (GammaGroundDefSet.univ ambient.hc B (rawVFSpace (M := 𝕌) m))
      (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) m)) :=
  GammaGroundMap.ofGlobal _ _ (universalTupleRVMap B.real m) (fun _ => Set.mem_univ _)

open DiamondIntegral.Section4 SpecialTransformations.DefinableGeometry in
private def rvValueTargetS6 (B : Base (M := 𝕌)) {m : ℕ} (I : Set (Fin m → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) :
    GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) m) :=
  let U := gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI)
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc B (rawRVSpace m))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace m) B.real)) (fun _ => Set.mem_univ _)).image

open DiamondIntegral.Section4 in
private theorem mem_rvValueTargetS6 (B : Base (M := 𝕌)) {m : ℕ} (I : Set (Fin m → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) (y : Fin m → RV0U) :
    y ∈ (rvValueTargetS6 B I hI).carrier ↔ ∃ t ∈ I, ∀ i, (t i).val = Values.vrv (y i) := by
  change (∃ u : gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI),
      (fun i => (u.val i : RV0U)) = y) ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rvUnitTupleValues u.val, u.property, fun _ => rfl⟩
  · rintro ⟨t, ht, he⟩
    have hy (i : Fin m) : y i ≠ 0 := by
      intro hi
      apply (t i).property
      rw [he i, hi, Values.infinity_eq_zero]
      exact RVOperations.vrv_zero
    let u : Fin m → AllExponent.Section3.RVU := fun i => Units.mk0 (y i) (hy i)
    have hu : rvUnitTupleValues u = t := by
      funext i
      exact Subtype.ext (he i).symm
    refine ⟨⟨u, ?_⟩, rfl⟩
    change rvUnitTupleValues u ∈ I
    rwa [hu]

/-- The set `{x ∈ A : v(φ(x)) ∈ I}` is definable over `𝕊₀`, for a tuple `φ : A → VF^s` definable
over `𝕊₀` and a rational polyhedral set `I ⊆ Γ^s`. -/
theorem valueRestrictTuple_definable {s : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) s)))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ ∃ t ∈ I, ∀ i, (t i).val = Values.vfValueHom ((φ a).val i)} := by
  have hdef := rationalPolyhedral_definable_base S0_base
    (fun q => gamma_name_definable S0_base (ratVal q) (Set.mem_range_self q)) hI
  let T := rvValueTargetS6 S0_base I hdef
  apply ((rvOfVFMapS6 S0_base s).comp φ).definable_preimage T.definable |>.congr
  intro x
  change (∃ a : A, a.val = x ∧
    (fun i => Section2.rv 𝕌 ((φ a).val i)) ∈ T.carrier) ↔ _
  simp only [T, mem_rvValueTargetS6]
  rfl

/-- `A ∩ {v(φ) ∈ I} = {x ∈ A : v(φ(x)) ∈ I}`, for `φ = (φ_1, …, φ_s) : A → VF^s` and a rational
polyhedral set `I ⊆ Γ^s`. Since `I ⊆ Γ^s`, the points where some `φ_i` vanishes are excluded. -/
def valueRestrictTuple {s : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) s)))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ ∃ t ∈ I, ∀ i, (t i).val = Values.vfValueHom ((φ a).val i)}
  definable := valueRestrictTuple_definable A φ I hI

theorem valueRestrictTuple_subset {s : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) s)))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) :
    (valueRestrictTuple A φ I hI).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- `𝒮_h([A ∩ {v(φ) ∈ I}])`, for `A ⊆ VF^n`, `h : A → VF` and `φ : A → VF^s` definable over `𝕊₀`
and a rational polyhedral set `I ⊆ Γ^s`. -/
def milnorOnValuesTuple {s : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) s)))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) : KMuHatVar :=
  milnorOp (mixedToS (valueRestrictTuple A φ I hI))
    ((vfMapToS h).restrict (valueRestrictTuple_subset A φ I hI))

/-! ## Powers -/

open SpecialTransformations.Milestone0.Transfer in
private def vfPowCode : ℕ → 𝕌 → 𝕌
  | 0, _ => iVFOne
  | m + 1, x => iVFMul (vfPowCode m x) x

open SpecialTransformations.Milestone0.Transfer in
private theorem vfPowCode_val (m : ℕ) (x : VFU) : (x ^ m).val = vfPowCode m x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    change iVFMul (x ^ m).val x.val = iVFMul (vfPowCode m x.val) x.val
    rw [ih]

private theorem vfPowCode_definableFun (S : Set 𝕌) (m : ℕ) :
    S.DefinableFun LRV (fun z : Fin 1 → 𝕌 => vfPowCode m (z 0)) := by
  induction m with
  | zero =>
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfOne)).comp
      (show S.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => Fin.elim0) from fun j => j.elim0)
  | succ m ih =>
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfMul)).comp
      (show S.DefinableMap LRV (fun z : Fin 1 → 𝕌 => ![vfPowCode m (z 0), z 0]) from by
        intro j
        fin_cases j
        · exact ih
        · exact Set.DefinableFun.proj LRV)

private def vfPowMap (S : Set 𝕌) (m : ℕ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : P.Carrier := fun _ => x 0 ^ m
  let F (z : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => vfPowCode m (z 0)
  have hF : S.DefinableMap LRV F := fun _ => vfPowCode_definableFun S m
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change ((P.decode c 0) ^ m).val = F c.val i
    rw [vfPowCode_val]
    change vfPowCode m (vfValues (P.decode c) 0) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

/-- The graph of `x ↦ h(x)^m` is definable over `ℂ`. -/
theorem powMap_graph_definable
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (m : ℕ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧ (fun _ : Fin 1 => (h a).val 0 ^ m) = z.2} := by
  let pw := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfPowMap C_base.real m) (fun _ => Set.mem_univ _)
  exact (pw.comp h).graph_definable

/-- The map `h^m : A → VF`, for `h : A → VF` definable over `ℂ`. -/
def powMap {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (m : ℕ) : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (h a).val 0 ^ m, Set.mem_univ _⟩
  graph_definable := powMap_graph_definable h m

/-! ## Milnor fibers of data over `ℂ` -/

/-- `𝒮_h([A])`, for `A ⊆ VF^n` and `h : A → VF` definable over `ℂ`. -/
def milnorOpC (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    KMuHatVar :=
  milnorOp (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h))

private theorem vfValues_preimage_definableS6 {m : ℕ} {S : Set 𝕌}
    (R : Set (Fin m → 𝕌)) (hR : S.Definable LRV R) :
    (rawVFSpace (M := 𝕌) m).Definable S {p | vfValues p ∈ R} := by
  let P := rawVFSpace (M := 𝕌) m
  change S.Definable LRV (P.preimage {p | vfValues p ∈ R})
  convert (P.definable_domain S).inter hR using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R at hzR
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z :=
      SpecialTransformations.DefinableGeometry.Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact ⟨hz, hcode ▸ hzR⟩
  · rintro ⟨hz, hzR⟩
    refine ⟨hz, ?_⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z :=
      SpecialTransformations.DefinableGeometry.Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact hcode.symm ▸ hzR

/-- The zero set `{x ∈ A : φ(x) = 0}` is definable over `ℂ`. -/
theorem zeroLocusC_definable (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (φ a).val 0 = 0} := by
  have hzero : C_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (0 : VFU).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfZero)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => Fin.elim0) from fun j => j.elim0)
  have hR : C_base.real.Definable LRV {z : Fin 1 → 𝕌 | z 0 = (0 : VFU).val} := by
    convert (Set.DefinableFun.proj LRV (A := C_base.real) (i := (0 : Fin 1))).ofPred_eq hzero using 1
  have hT : GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
      {y : Fin 1 → VFU | y 0 = 0} := by
    refine GammaGroundDefinable.of_real ?_
    convert vfValues_preimage_definableS6 _ hR using 1
    ext y
    exact Subtype.ext_iff
  exact φ.definable_preimage hT

/-- The zero set `Z_φ = {x ∈ A : φ(x) = 0}`, for `φ : A → VF` definable over `ℂ` (Section 2's
`zeroLocus`, kept over `ℂ`). -/
def zeroLocusC (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (φ a).val 0 = 0}
  definable := zeroLocusC_definable A φ

theorem zeroLocusC_subset (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    (zeroLocusC A φ).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- `𝒮_h([Z_φ])`, with `Z_φ = {x ∈ A : φ(x) = 0}`, for `A ⊆ VF^n` and `h, φ : A → VF` definable
over `ℂ`. -/
def milnorOpZero (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    KMuHatVar :=
  milnorOp (mixedToS (setCToS0 (zeroLocusC A φ)))
    ((vfMapToS (mapCToS0 h)).restrict (zeroLocusC_subset A φ))

/-! ## The regions of unequal order and the two tails -/

/-- The set `{x ∈ A : v(h₁(x)^a) < v(h₂(x)^b)}` is definable over `ℂ`. -/
theorem regionLt_definable (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (a b : ℕ+) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧
        Values.vfValueHom ((h₁ y).val 0 ^ (a : ℕ)) < Values.vfValueHom ((h₂ y).val 0 ^ (b : ℕ))} := by
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  let p := append.comp ((powMap h₁ (a : ℕ)).pair (powMap h₂ (b : ℕ)))
  let F (z : Fin 2 → 𝕌) : Fin 2 → 𝕌 := ![iRv (z 1), iRv (z 0)]
  have hF : C_base.real.DefinableMap LRV F := by
    intro i
    fin_cases i
    · exact DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real (1 : Fin 2)
    · exact DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real (0 : Fin 2)
  have hR : C_base.real.Definable LRV {z : Fin 2 → 𝕌 | ¬ iLe (iRv (z 1)) (iRv (z 0))} :=
    ((raw_le_definable C_base.real).preimage_map hF).compl
  have hT : GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 2)
      {y : Fin 2 → VFU | Values.vfValueHom (y 0) < Values.vfValueHom (y 1)} := by
    refine GammaGroundDefinable.of_real ?_
    convert vfValues_preimage_definableS6 _ hR using 1
    ext y
    change Values.vfValueHom (y 0) < Values.vfValueHom (y 1) ↔
      ¬ iLe (iRv (y 1).val) (iRv (y 0).val)
    rw [← not_le]
    exact not_congr (Values.vrv_le_iff (CanonicalRV.encodedRv (y 1)) (CanonicalRV.encodedRv (y 0)))
  apply (p.definable_preimage hT).congr
  intro x
  rfl

/-- The region `a v(h₁) < b v(h₂)` of `A`, for positive integers `a`, `b`, with `v(0) = ∞`: the
points where `v(h₁^a) < v(h₂^b)`. On it `h₁ ≠ 0`; the zeros of `h₂` (where `h₁ ≠ 0`) belong to it. -/
def regionLt (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (a b : ℕ+) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ y : A, y.val = x ∧
    Values.vfValueHom ((h₁ y).val 0 ^ (a : ℕ)) < Values.vfValueHom ((h₂ y).val 0 ^ (b : ℕ))}
  definable := regionLt_definable A h₁ h₂ a b

theorem regionLt_subset (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (a b : ℕ+) : (regionLt A h₁ h₂ a b).carrier ⊆ A.carrier := by
  rintro _ ⟨y, rfl, _⟩
  exact y.property

/-- `g^N + f^M : A → VF`, for `g, f` definable over `ℂ`, regarded over `𝕊₀`. -/
def sumPowMap {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N M : ℕ) : GammaGroundMap (setCToS0 A) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
  sumMap (mapCToS0 (powMap g N)) (mapCToS0 (powMap f M))

/-- `𝒮_{g^N + f^M} = 𝒮_{g^N + f^M}([A])`. -/
def milnorSumPow (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N M : ℕ) : KMuHatVar :=
  milnorOp (mixedToS (setCToS0 A)) (vfMapToS (sumPowMap g f N M))

/-- The tail `T_g`: the contribution to `𝒮_{g^N + f^M}` of the region `N v(g) < M v(f)`, that is,
`Vol({x ∈ A : N v(g(x)) < M v(f(x)), rv(g(x)^N + f(x)^M) = rv(t)})`. -/
def tailG (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N M : ℕ+) : KMuHatVar :=
  milnorOp (mixedToS (setCToS0 (regionLt A g f N M)))
    ((vfMapToS (sumPowMap g f N M)).restrict (regionLt_subset A g f N M))

/-- The tail `T_f`: the contribution to `𝒮_{g^N + f^M}` of the region `M v(f) < N v(g)`, that is,
`Vol({x ∈ A : M v(f(x)) < N v(g(x)), rv(g(x)^N + f(x)^M) = rv(t)})`. -/
def tailF (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N M : ℕ+) : KMuHatVar :=
  milnorOp (mixedToS (setCToS0 (regionLt A f g M N)))
    ((vfMapToS (sumPowMap g f N M)).restrict (regionLt_subset A f g M N))

end AllExponent.Section6
