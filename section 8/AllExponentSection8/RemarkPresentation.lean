import AllExponentSection8.RemarkCells
import AllExponentSection7.ContactSubdivision

/-! # Section 8: Remark 8.2, the presentation of `𝒞_{q,c;m}(α)` by the classes `E_ν(m)`

"A presentation as in Proposition 7.5, retaining the value `α`, is uniform over `(0, 1)`: it
expresses `𝒞_{q,c;m}(α)` as a combination of the fixed classes `E_ν(m)` with coefficients that are
constructible functions of `α`."

* `ContactSliceFormula A g f q c P`: for pieces `P ν = Z_ν × D_ν^♯` with functions `G_ν`, `H_ν`, for
  every `m ∈ ℤ⁺` and every rational `α`,
  `𝒞_{q,c;m}(α) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α} E_ν(m)`, where `E_ν(m)` is
  the class of Corollary 4.3 for `G_ν^m H_ν`, exactly as in Section 7's `ContactFormula`
  (Proposition 7.5 (a)).
* `ContactPresentation.contactSliceFormula`: every presentation of Proposition 7.5
  (`ContactPresentation`) satisfies it.
* **Remark 8.2, the presentation** (`remark_8_2_presentation`): if `v(g) > 0` on `A` (as on the
  tube), there is a presentation of Proposition 7.5 whose value functions `α_ν`, `e_ν` are positive
  on `D_ν`, satisfying both Proposition 7.5 (a) (`ContactFormula`) and `ContactSliceFormula`, with
  the same pieces and classes, whose coefficients `α ↦ χ_b{…}` are constructible functions of `α`:
  for each `m`, constant on the cells cut out by finitely many rational points (from
  `contactSliceCell_piecewiseConstant`, `RemarkCells`, which holds for every piece).

`ContactSliceFormula` quantifies over the factorizations `m a_{ν,0} + a_{ν,1} = e_ν a₀_ν` with `a₀_ν`
primitive, as `ContactFormula` does; such a factorization exists when `m a_{ν,0} + a_{ν,1} ≠ 0`. The
positivity of `α_ν`, `e_ν` on the (nonempty) cone `D_ν`, which is where `v(g) > 0` enters, excludes
`m a_{ν,0} + a_{ν,1} = 0`, so that the formulas are not vacuous. The statements for every
presentation and every piece need no hypothesis. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section8

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- The formula of Remark 8.2 for pieces `P`, retaining the value `α`: for every `m ∈ ℤ⁺` and every
rational `α`,
`𝒞_{q,c;m}(α) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α} E_ν(m)`, where
`E_ν(m) = [X_{h,e}] [𝔾_m]^{k_ν − 1}` is the class of Corollary 4.3 for `G_ν^m H_ν`, as in
`ContactFormula`: `m a_{ν,0} + a_{ν,1} = e_ν a₀_ν` with `a₀_ν` primitive, and `X_{h,e}` has the
weights `0` on `z` and `1/e_ν` on `c`. -/
def ContactSliceFormula (q : ℚ) (c : ℂ) {K : ℕ} (P : Fin K → ConePiece 2) : Prop :=
  ∀ (m : ℕ+) (e : Fin K → ℕ+) (a₀ : ∀ ν, Fin (P ν).k → ℤ),
    (∀ ν, (m : ℤ) • (P ν).a 0 + (P ν).a 1 = (e ν : ℤ) • a₀ ν) →
    (∀ ν, IsPrimitiveVector (a₀ ν)) →
    ∀ (X : Fin K → DiagonalConstructible.Object) (hr : ∀ ν, (X ν).arity = (P ν).m + 1),
    (∀ ν j, (X ν).weights (j.cast (hr ν).symm) =
      Fin.append (fun _ : Fin (P ν).m => (0 : ℚ)) (fun _ : Fin 1 => 1 / ((e ν : ℕ) : ℚ)) j) →
    (∀ ν, (X ν).domain = contactKummerDomain (P ν) m (e ν) (hr ν)) →
    ∀ α : ℚ, contactSlice A g f q c m α =
      ∑ ν, (chiOf S_base (contactSliceCell (P ν) m α) : KMuHatVar) * dcClass (X ν) *
        torusVar ^ ((P ν).k - 1)

private theorem monomial_add_rp {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a b : Fin N → ℤ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, zpow_add, Finset.prod_mul_distrib]

private theorem monomial_neg_rp {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a : Fin N → ℤ) : monomial x (-a) = (monomial x a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem monomial_smul_rp {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (c : ℤ) (a : Fin N → ℤ) : monomial x (c • a) = (monomial x a) ^ c := by
  rw [monomial, monomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem monomial_map_rp {G H : Type*} [CommGroup G] [CommGroup H] {N : ℕ}
    (h : G →* H) (x : Fin N → G) (a : Fin N → ℤ) :
    h (monomial x a) = monomial (fun i => h (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem monomial_value_rp {N : ℕ} (x : Fin N → RVU) (a : Fin N → ℤ) :
    vrv (monomial x a) = monomial (fun i => vrv (x i)) a :=
  monomial_map_rp vrv x a

private theorem ratVal_zero_rp : ratVal 0 = 1 := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, zero_smul,
    DiamondIntegral.Section8.GammaCells.ι_one]

private theorem ratVal_zpow_rp (q : ℚ) (c : ℤ) : ratVal q ^ c = ratVal (c * q) := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
    DiamondIntegral.Section8.GammaCells.ι_qpow, mul_smul, Int.cast_smul_eq_zsmul]

private theorem ratVal_neg_rp (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  simpa using (ratVal_zpow_rp q (-1)).symm

private theorem gamma_pow_eq_ratVal_iff_rp (m : ℕ+) (α : ℚ) (γ : GammaU) :
    γ ^ (m : ℕ) = ratVal α ↔ γ = ratVal (α / (m : ℕ)) := by
  have hm : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have hpow : ratVal (α / (m : ℕ)) ^ (m : ℕ) = ratVal α := by
    rw [← zpow_natCast, ratVal_zpow_rp, Int.cast_natCast, mul_div_cancel₀ α hm]
  constructor
  · intro h
    apply DiamondIntegral.Section8.GammaCells.ι_injective
    have hι := congrArg DiamondIntegral.Section8.GammaCells.ι (h.trans hpow.symm)
    rw [← zpow_natCast, ← zpow_natCast, DiamondIntegral.Section8.GammaCells.ι_zpow,
      DiamondIntegral.Section8.GammaCells.ι_zpow] at hι
    have hm' : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hι
    exact smul_right_injective _ hm' hι
  · rintro rfl
    exact hpow

private def vfGamma_rp (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp
    ((Values.vrv_eq_infinity_iff _).mp h))⟩

private theorem vfValueHom_pow_eq_ratVal_iff_rp {x : VFU} (hx : x ≠ 0) (m : ℕ+) (α : ℚ) :
    Values.vfValueHom (x ^ (m : ℕ)) = (ratVal α).val ↔
      Values.vrv (rvU x) = (ratVal (α / (m : ℕ))).val := by
  have hpow : (vfGamma_rp x hx ^ (m : ℕ)).val = Values.vfValueHom (x ^ (m : ℕ)) :=
    (map_pow Values.gammaValHom (vfGamma_rp x hx) (m : ℕ)).trans
      (map_pow Values.vfValueHom x (m : ℕ)).symm
  rw [← hpow, ← Subtype.ext_iff, gamma_pow_eq_ratVal_iff_rp m α (vfGamma_rp x hx), Subtype.ext_iff]
  rfl

private theorem rvScalarT_one_rp : rvScalarT 1 = Section2.rv 𝕌 tElem := by
  simp only [rvScalarT, cVF, map_one, one_mul]

private theorem rvU_zero_rp : rvU 0 = 0 :=
  map_zero RVOperations.rvHom

private theorem rvU_mul_rp (x y : VFU) : rvU (x * y) = rvU x * rvU y :=
  RVOperations.rv_mul x y

private theorem rvU_pow_rp (x : VFU) (k : ℕ) : rvU (x ^ k) = rvU x ^ k :=
  map_pow RVOperations.rvHom x k

private theorem rv_tElem_ne_zero_rp : Section2.rv 𝕌 tElem ≠ 0 := by
  intro hz
  have hval : (Section2.rv 𝕌 tElem).val = iRVZero :=
    (congrArg Subtype.val hz).trans RVOperations.zero_val
  have hv : Values.vrv (Section2.rv 𝕌 tElem) = (ratVal 1).val := by
    change Values.vfValueHom tElem = (ratVal 1).val
    rw [DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]
  exact (ratVal 1).property (hv.symm.trans ((Values.vrv_eq_infinity_iff _).mpr hval))

private theorem isRationalPolyhedralSet_univ_rp {k : ℕ} :
    IsRationalPolyhedralSet (Set.univ : Set (Fin k → GammaU)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

private theorem isRationalPolyhedralSet_ratHalfspace_rp {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet (ratHalfspace a q) := by
  refine ⟨1, fun _ => a, fun _ => q, fun b => b 0, ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_compl_rp {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRationalPolyhedralSet D) : IsRationalPolyhedralSet Dᶜ := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  refine ⟨N, a, q, fun b => !(β b), ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_inter_rp {k : ℕ} {D₁ D₂ : Set (Fin k → GammaU)}
    (h₁ : IsRationalPolyhedralSet D₁) (h₂ : IsRationalPolyhedralSet D₂) :
    IsRationalPolyhedralSet (D₁ ∩ D₂) := by
  obtain ⟨N, a, q, β, rfl⟩ := h₁
  obtain ⟨M, a', q', β', rfl⟩ := h₂
  refine ⟨N + M, Fin.append a a', Fin.append q q',
    fun b => β (b ∘ Fin.castAdd M) && β' (b ∘ Fin.natAdd N), ?_⟩
  ext s
  simp [Function.comp_def]

private theorem isRationalPolyhedralSet_biInter_rp {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin k → GammaU)) (hF : ∀ i ∈ s, IsRationalPolyhedralSet (F i)) :
    IsRationalPolyhedralSet (⋂ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      isRationalPolyhedralSet_univ_rp
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact isRationalPolyhedralSet_inter_rp (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem isRationalPolyhedralSet_monomial_eq_rp {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | monomial s a = ratVal q} := by
  have hset : {s : Fin k → GammaU | monomial s a = ratVal q} =
      ratHalfspace a q ∩ ratHalfspace (-a) (-q) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ratHalfspace, monomial_neg_rp, ratVal_neg_rp,
      inv_le_inv_iff, le_antisymm_iff]
  rw [hset]
  exact isRationalPolyhedralSet_inter_rp
    (isRationalPolyhedralSet_ratHalfspace_rp a q) (isRationalPolyhedralSet_ratHalfspace_rp (-a) (-q))

private theorem isRationalPolyhedralSet_one_lt_monomial_rp {k : ℕ} (a : Fin k → ℤ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | 1 < monomial s a} := by
  have hset : {s : Fin k → GammaU | 1 < monomial s a} = (ratHalfspace a 0)ᶜ := by
    ext s
    simp [ratHalfspace, ratVal_zero_rp]
  rw [hset]
  exact isRationalPolyhedralSet_compl_rp (isRationalPolyhedralSet_ratHalfspace_rp a 0)

private theorem isRationalPolyhedralSet_of_relOpenRatCone_rp {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : IsRationalPolyhedralSet D := by
  obtain ⟨-, EqSet, IneqSet, rfl⟩ := hD
  have hset :
      {s : Fin k → GammaU | (∀ a ∈ EqSet, monomial s a = 1) ∧ ∀ c ∈ IneqSet, 1 < monomial s c} =
        (⋂ a ∈ EqSet, {s : Fin k → GammaU | monomial s a = ratVal 0}) ∩
          (⋂ c ∈ IneqSet, {s : Fin k → GammaU | 1 < monomial s c}) := by
    ext s
    simp [ratVal_zero_rp]
  rw [hset]
  exact isRationalPolyhedralSet_inter_rp
    (isRationalPolyhedralSet_biInter_rp EqSet _ fun a _ => isRationalPolyhedralSet_monomial_eq_rp a 0)
    (isRationalPolyhedralSet_biInter_rp IneqSet _ fun c _ =>
      isRationalPolyhedralSet_one_lt_monomial_rp c)

private theorem isRationalPolyhedralSet_contactSliceCell_rp (P : ConePiece 2) (m : ℕ) (α : ℚ) :
    IsRationalPolyhedralSet (contactSliceCell P m α) := by
  have hset : contactSliceCell P m α =
      P.D ∩ ({t | monomial t ((m : ℤ) • P.a 0 + P.a 1) = ratVal 1} ∩
        {t | monomial t ((m : ℤ) • P.a 0) = ratVal α}) := by
    ext t
    rfl
  rw [hset]
  exact isRationalPolyhedralSet_inter_rp (isRationalPolyhedralSet_of_relOpenRatCone_rp P.D_cone)
    (isRationalPolyhedralSet_inter_rp
      (isRationalPolyhedralSet_monomial_eq_rp ((m : ℤ) • P.a 0 + P.a 1) 1)
      (isRationalPolyhedralSet_monomial_eq_rp ((m : ℤ) • P.a 0) α))

open DiamondIntegral.Section4 in
private theorem chiOf_empty_rp {k : ℕ} :
    chiOf S_base (∅ : Set (Fin k → GammaU)) = 0 := by
  unfold chiOf
  split
  next h =>
    have he : GammaIndicators.indicatorFamily S_base ∅ h.1 = 0 := by
      apply Subtype.ext
      funext x
      simp [GammaIndicators.indicatorFamily]
    rw [he, map_zero]
  next => rfl

open SpecialTransformations.DefinableGeometry in
private theorem rvMonomial_eq_t_definable_rp {k : ℕ} (a : Fin k → ℤ) :
    GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) k)
      {x | (monomial x a).val = Section2.rv 𝕌 tElem} := by
  have hT : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => Section2.rv 𝕌 tElem} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  let h := (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 1) S_base.real)).comp
    (rvUnitRectangularMonomialMap S_base.real (fun _ : Fin 1 => a))
  refine (hT.preimage h).congr fun x => ?_
  change (fun _ : Fin 1 => (monomial x a).val) ∈
    ({fun _ : Fin 1 => Section2.rv 𝕌 tElem} : Set (Fin 1 → RV0U)) ↔ _
  rw [Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  rfl

open SpecialTransformations.DefinableGeometry in
private def contactTarget_rp (m : ℕ+) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  let U : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 2) :=
    ⟨{u | (monomial u ![(m : ℤ), 1]).val = Section2.rv 𝕌 tElem},
      rvMonomial_eq_t_definable_rp ![(m : ℤ), 1]⟩
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 2) S_base.real))
    (fun _ => Set.mem_univ _)).image

private theorem mem_contactTarget_rp (m : ℕ+) (y : Fin 2 → RV0U) :
    y ∈ (contactTarget_rp m).carrier ↔ y 0 ^ (m : ℕ) * y 1 = Section2.rv 𝕌 tElem := by
  change (∃ u : {u : Fin 2 → RVU | (monomial u ![(m : ℤ), 1]).val = Section2.rv 𝕌 tElem},
      (fun i : Fin 2 => (u.val i : RV0U)) = y) ↔ _
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    simpa only [Set.mem_ofPred_eq, monomial, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zpow_natCast, zpow_one, Units.val_mul,
      Units.val_pow_eq_pow_val] using hu
  · intro hy
    have hy0 : y 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow m.ne_zero, zero_mul] at hy
      exact rv_tElem_ne_zero_rp hy.symm
    have hy1 : y 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero] at hy
      exact rv_tElem_ne_zero_rp hy.symm
    let u : Fin 2 → RVU := ![Units.mk0 (y 0) hy0, Units.mk0 (y 1) hy1]
    refine ⟨⟨u, ?_⟩, ?_⟩
    · simpa only [Set.mem_ofPred_eq, monomial, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zpow_natCast, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, u,
        Units.val_mk0] using hy
    · funext i
      fin_cases i <;> rfl

open SpecialTransformations.DefinableGeometry in
private def contactSliceTarget_rp (m : ℕ+) (α : ℚ) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  let R := DefSet.univ (rawRVSpace (M := 𝕌) 2) S_base.real
  let hS := (DiamondIntegral.Section5.sortedTransferRVDomain definable_S_of_S0
    (ratSharp (α / (m : ℕ)))).definable
  ⟨(contactTarget_rp m).carrier ∩
      {y : Fin 2 → RV0U | Values.vrv (y 0) = (ratVal (α / (m : ℕ))).val},
    (contactTarget_rp m).definable.inter
      (hS.preimage (rvSelectCoordinates (fun _ : Fin 1 => (0 : Fin 2)) R))⟩

private theorem mem_contactSliceTarget_rp (m : ℕ+) (α : ℚ) (y : Fin 2 → RV0U) :
    y ∈ (contactSliceTarget_rp m α).carrier ↔
      y 0 ^ (m : ℕ) * y 1 = Section2.rv 𝕌 tElem ∧
      Values.vrv (y 0) = (ratVal (α / (m : ℕ))).val := by
  change y ∈ (contactTarget_rp m).carrier ∧ Values.vrv (y 0) = (ratVal (α / (m : ℕ))).val ↔ _
  rw [mem_contactTarget_rp]

private theorem contactSliceFormula_of_cone {q : ℚ} {c : ℂ} {K : ℕ}
    (P : Fin K → ConePiece 2)
    (hvol : IsConePresentation (contactDomain A g f q c) (contactLabels A g f q c) P) :
    ContactSliceFormula A g f q c P := by
  intro m e a₀ ha ha₀ X hr hw hdom α
  rw [contactSlice_eq_contactSliceClass A g f q c (m : ℕ) α]
  let D := milnorSlice (mixedToS (contactSliceSet A g f q c (m : ℕ) α))
    ((vfMapToS (mapCToS0 (contactMap A g f q c (m : ℕ)))).restrict
      (contactSliceSet_subset A g f q c (m : ℕ) α))
  have hD : ∀ x, x ∈ D.carrier ↔
      ∃ a : contactDomain A g f q c, a.val = x ∧
        (contactLabels A g f q c a).val ∈ (contactSliceTarget_rp m α).carrier := by
    intro x
    constructor
    · rintro ⟨a, rfl, hrv⟩
      obtain ⟨a₁, ha₁_eq, hg₁, hpos₁, hval₁⟩ := a.property
      have ha_sub : (⟨a.val, contactSliceSet_subset A g f q c (m : ℕ) α a.property⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      change rvU ((g ⟨a.val, contactSliceSet_subset A g f q c (m : ℕ) α a.property⟩).val 0 ^
          (m : ℕ) *
          ((ratioMap A g f q
            ⟨a.val, contactSliceSet_subset A g f q c (m : ℕ) α a.property⟩).val 0 - cVF c)) =
        Section2.rv 𝕌 tElem at hrv
      rw [ha_sub] at hrv
      have huc₁ : (ratioMap A g f q a₁).val 0 - cVF c ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hrv
        exact rv_tElem_ne_zero_rp (hrv.symm.trans rvU_zero_rp)
      have hmem : a.val ∈ (contactDomain A g f q c).carrier :=
        ⟨a₁, ha₁_eq, hg₁, huc₁, hpos₁⟩
      refine ⟨⟨a.val, hmem⟩, rfl, ?_⟩
      rw [mem_contactSliceTarget_rp]
      have ha_sub' : (⟨a.val, contactDomain_subset A g f q c hmem⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      constructor
      · change rvU ((g ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0) ^ (m : ℕ) *
            rvU ((ratioMap A g f q
              ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0 - cVF c) =
          Section2.rv 𝕌 tElem
        rw [ha_sub', ← rvU_pow_rp, ← rvU_mul_rp]
        exact hrv
      · change Values.vrv (rvU ((g ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0)) =
          (ratVal (α / (m : ℕ))).val
        rw [ha_sub']
        exact (vfValueHom_pow_eq_ratVal_iff_rp hg₁ m α).mp hval₁
    · rintro ⟨a, rfl, hT⟩
      obtain ⟨a₁, ha₁_eq, hg₁, -, hpos₁⟩ := a.property
      rw [mem_contactSliceTarget_rp] at hT
      have ha_sub : (⟨a.val, contactDomain_subset A g f q c a.property⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      have hT1 : rvU ((g ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0) ^ (m : ℕ) *
          rvU ((ratioMap A g f q
            ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0 - cVF c) =
        Section2.rv 𝕌 tElem := hT.1
      have hT2 : Values.vrv (rvU ((g ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0)) =
        (ratVal (α / (m : ℕ))).val := hT.2
      rw [ha_sub] at hT1 hT2
      have hval₁ : Values.vfValueHom ((g a₁).val 0 ^ (m : ℕ)) = (ratVal α).val :=
        (vfValueHom_pow_eq_ratVal_iff_rp hg₁ m α).mpr hT2
      have hmem : a.val ∈ (contactSliceSet A g f q c (m : ℕ) α).carrier :=
        ⟨a₁, ha₁_eq, hg₁, hpos₁, hval₁⟩
      refine ⟨⟨a.val, hmem⟩, rfl, ?_⟩
      have ha_sub' : (⟨a.val, contactSliceSet_subset A g f q c (m : ℕ) α hmem⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      change rvU ((g ⟨a.val, contactSliceSet_subset A g f q c (m : ℕ) α hmem⟩).val 0 ^ (m : ℕ) *
          ((ratioMap A g f q
            ⟨a.val, contactSliceSet_subset A g f q c (m : ℕ) α hmem⟩).val 0 - cVF c)) =
        Section2.rv 𝕌 tElem
      rw [ha_sub', rvU_mul_rp, rvU_pow_rp]
      exact hT1
  obtain ⟨V, d, Y, hbij, hV, hsum⟩ := hvol (contactSliceTarget_rp m α) D hD
  change VolObj (vfSetObject D) = _
  rw [hsum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  let Pν := P ν
  let E : Set (Fin Pν.k → GammaU) := contactSliceCell Pν (m : ℕ) α
  have hV' : (V ν).carrier =
      {x : Fin (Pν.m + Pν.k) → RVU | Pν.zPart x ∈ Pν.Z.carrier ∧ Pν.uPart x ∈ sharp E ∧
        (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
          monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)).val = rvScalarT 1} := by
    rw [hV ν]
    ext x
    simp only [Set.mem_ofPred_eq, mem_contactSliceTarget_rp, rvScalarT_one_rp]
    have hprod : (Pν.coord 0 x : RV0U) ^ (m : ℕ) * (Pν.coord 1 x : RV0U) =
        (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
          monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)).val := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      change (monomial (Pν.zPart x) (Pν.α 0) * monomial (Pν.uPart x) (Pν.a 0)) ^ (m : ℕ) *
          (monomial (Pν.zPart x) (Pν.α 1) * monomial (Pν.uPart x) (Pν.a 1)) = _
      rw [mul_pow, mul_mul_mul_comm, ← zpow_natCast, ← zpow_natCast,
        ← monomial_smul_rp, ← monomial_smul_rp, ← monomial_add_rp, ← monomial_add_rp]
    have hv0_iff (hz : Pν.zPart x ∈ Pν.Z.carrier) :
        Values.vrv (Pν.coord 0 x : RV0U) = (ratVal (α / (m : ℕ))).val ↔
          monomial (fun i => vrv (Pν.uPart x i)) ((m : ℤ) • Pν.a 0) = ratVal α := by
      have hz1 : ∀ l, vrv (Pν.zPart x l) = 1 := Pν.Z_subset hz
      have hcoord0 : vrv (Pν.coord 0 x) = monomial (fun i => vrv (Pν.uPart x i)) (Pν.a 0) := by
        change vrv (monomial (Pν.zPart x) (Pν.α 0) * monomial (Pν.uPart x) (Pν.a 0)) = _
        rw [map_mul, monomial_value_rp, monomial_value_rp]
        simp [monomial, hz1]
      rw [show Values.vrv (Pν.coord 0 x : RV0U) = (vrv (Pν.coord 0 x)).val from rfl,
        ← Subtype.ext_iff, hcoord0, ← gamma_pow_eq_ratVal_iff_rp m α,
        ← zpow_natCast, ← monomial_smul_rp]
    rw [hprod]
    constructor
    · rintro ⟨hz, hDmem, hEq, hv0⟩
      have hv1 : monomial (fun i => vrv (Pν.uPart x i)) ((m : ℤ) • Pν.a 0 + Pν.a 1) = ratVal 1 := by
        have hz1 : ∀ l, vrv (Pν.zPart x l) = 1 := Pν.Z_subset hz
        have hval : vrv (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
            monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)) =
            monomial (fun i => vrv (Pν.uPart x i)) ((m : ℤ) • Pν.a 0 + Pν.a 1) := by
          rw [map_mul, monomial_value_rp, monomial_value_rp]
          simp [monomial, hz1]
        rw [← hval]
        apply Subtype.ext
        change Values.vrv _ = (ratVal 1).val
        rw [hEq]
        change Values.vfValueHom tElem = (ratVal 1).val
        rw [DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]
      exact ⟨hz, ⟨hDmem, hv1, (hv0_iff hz).mp hv0⟩, hEq⟩
    · rintro ⟨hz, ⟨hDmem, -, hvα⟩, hEq⟩
      exact ⟨hz, hDmem, hEq, (hv0_iff hz).mpr hvα⟩
  obtain ⟨eY⟩ := hbij ν
  by_cases hne : E.Nonempty
  · let Q : PreparedPiece :=
      { m := Pν.m
        k := Pν.k
        Z := Pν.Z
        Z_subset := Pν.Z_subset
        E := E
        E_nonempty := hne
        E_poly := isRationalPolyhedralSet_contactSliceCell_rp Pν (m : ℕ) α
        J := 1
        h := fun _ => gammaGroundRVUnitRectangularMonomialMap Pν.Z
          (fun _ : Fin 1 => (m : ℤ) • Pν.α 0 + Pν.α 1)
        h_residue := fun _ z => by
          change vrv (monomial z.val ((m : ℤ) • Pν.α 0 + Pν.α 1)) = 1
          rw [monomial_value_rp]
          have hz1 : ∀ l, vrv (z.val l) = 1 := Pν.Z_subset z.property
          simp [monomial, hz1]
        a := fun _ => (m : ℤ) • Pν.a 0 + Pν.a 1
        a_const := fun _ s₁ hs₁ s₂ hs₂ => hs₁.2.1.trans hs₂.2.1.symm }
    have hV_prep : (V ν).carrier =
        {x | x ∈ Q.carrier ∧ (Q.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
      rw [hV']
      ext x
      simp only [Set.mem_ofPred_eq, PreparedPiece.carrier, PreparedPiece.H, Q]
      change (Pν.zPart x ∈ Pν.Z.carrier ∧ Pν.uPart x ∈ sharp E ∧
          (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
            monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)).val = rvScalarT 1) ↔
        ((Pν.zPart x ∈ Pν.Z.carrier ∧ Pν.uPart x ∈ sharp E) ∧
          (if hz : Pν.zPart x ∈ Pν.Z.carrier then
            monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
              monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)
            else 1).val = rvScalarT 1)
      constructor
      · rintro ⟨hz, hu, hEq⟩
        exact ⟨⟨hz, hu⟩, by simp only [hz, ↓reduceDIte]; exact hEq⟩
      · rintro ⟨⟨hz, hu⟩, hEq⟩
        simp only [hz, ↓reduceDIte] at hEq
        exact ⟨hz, hu, hEq⟩
    have hdom_eq : kummerSingleDomain Q ⟨0, Nat.zero_lt_one⟩ (e ν) (hr ν) =
        contactKummerDomain Pν m (e ν) (hr ν) := by
      have hQh (z : Q.Z) : (Q.h ⟨0, Nat.zero_lt_one⟩ z).val 0 =
          monomial z.val ((m : ℤ) • Pν.α 0 + Pν.α 1) := rfl
      ext w
      simp only [kummerSingleDomain, contactKummerDomain, hQh, Set.mem_ofPred_eq, Subtype.exists,
        exists_prop]
      rfl
    exact corollary_4_3 Q rfl (fun t ht => ht.2.1) (e ν) (a₀ ν) (ha ν) (ha₀ ν) 1 one_ne_zero
      (V ν) hV_prep (Y ν) eY (X ν) (hr ν) (hw ν) ((hdom ν).trans hdom_eq.symm)
  · have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hY_empty : (Y ν).domain.carrier = ∅ := by
      ext x
      refine ⟨fun hx => ?_, False.elim⟩
      let v : V ν := eY.map ⟨x, hx⟩
      have hv := (Set.ext_iff.mp hV' v.val).mp v.property
      exact hne ⟨_, hv.2.1⟩
    change ThetaEquiv (Eb S_context (rvModPClass (Y ν))) =
      (chiOf S_base E : KMuHatVar) * dcClass (X ν) * torusVar ^ (Pν.k - 1)
    rw [hE_empty, chiOf_empty_rp, Int.cast_zero, zero_mul, zero_mul,
      rvModPClass, AllExponent.Section2.rvClass,
      gammaGroundRVSemiringClass_of_empty (Y ν) hY_empty,
      map_zero, map_zero, map_zero, map_zero]

/-- **Remark 8.2 (the presentation retaining `α`), for every presentation.** Every presentation of
Proposition 7.5 (`ContactPresentation`) expresses `𝒞_{q,c;m}(α)`, for every `m ∈ ℤ⁺` and every
rational `α`, as `∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α} E_ν(m)`, with the classes
`E_ν(m)` of Proposition 7.5 (a). -/
theorem ContactPresentation.contactSliceFormula {q : ℚ} {c : ℂ}
    (PR : ContactPresentation A g f q c) :
    ContactSliceFormula A g f q c PR.piece :=
  contactSliceFormula_of_cone A g f PR.piece (ContactPresentation.isConePresentation A g f PR)

/-- **Remark 8.2 (the presentation retaining `α`).** Let `v(g) > 0` on `A` (as on the tube). A
presentation as in Proposition 7.5, retaining the value `α`, is uniform: there is a presentation
(pieces `Z_ν × D_ν^♯` with functions `G_ν`, `H_ν` representing `rv(g)`, `rv(U − c)`, independent of
`m` and `α`) such that the value functions `α_ν(t) = a_{ν,0} · t` and `e_ν(t) = a_{ν,1} · t` are
positive on `D_ν`, and, with the same classes `E_ν(m)`:

* (a) `C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)` for every `m ∈ ℤ⁺`
  (Proposition 7.5 (a));
* (b) `𝒞_{q,c;m}(α) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α} E_ν(m)` for every
  `m ∈ ℤ⁺` and every rational `α`;
* (c) the coefficients in (b) are constructible functions of `α`: for each `m`, there are finitely
  many rational points such that `α ↦ χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α}` is
  constant, for every `ν`, on each cell of the partition of `ℚ` that they cut out. -/
theorem remark_8_2_presentation (q : ℚ) (c : ℂ)
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) :
    ∃ PR : ContactPresentation A g f q c,
      (∀ ν, ∀ t ∈ (PR.piece ν).D,
        1 < monomial t ((PR.piece ν).a 0) ∧ 1 < monomial t ((PR.piece ν).a 1)) ∧
      ContactFormula A g f q c PR.piece ∧ ContactSliceFormula A g f q c PR.piece ∧
      ∀ m : ℕ, ∃ pts : Finset ℚ, ∀ ν, ∀ α α' : ℚ,
        (∀ w ∈ pts, (α < w ↔ α' < w) ∧ (α = w ↔ α' = w)) →
          chiOf S_base (contactSliceCell (PR.piece ν) m α) =
            chiOf S_base (contactSliceCell (PR.piece ν) m α') := by
  obtain ⟨PR⟩ := contactPresentation_nonempty A g f q c
  refine ⟨PR, ContactPresentation.value_pos A g f PR hg, ContactPresentation.contactFormula A g f PR,
    ContactPresentation.contactSliceFormula A g f PR, fun m => ?_⟩
  choose pts hpts using fun ν => contactSliceCell_piecewiseConstant (PR.piece ν) m
  refine ⟨Finset.univ.biUnion pts, fun ν α α' h => hpts ν α α' fun w hw => h w ?_⟩
  exact Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, hw⟩

end AllExponent.Section8
