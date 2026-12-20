import AllExponentSection9.Basic

/-! # Section 9: the analogue of Lemma 7.3 (b) for `B^{c_2}_{N,M}`

For positive integers `N`, `M`, `q = N/M`, `d = gcd(N, M)` and `c_2 ∈ ℂ^×`,
`Ψ̈(B^{c_2}_{N,M}) = ∑_{c_2 c^d = −1} D_q(c)` (proof of Proposition 9.1: "holds with the same
proof" as Lemma 7.3 (b)). By Lemma 4.7 (b), `Ψ̈(B^{c_2}_{N,M})` is the volume of the antidiagonal
locus `{N v(g) = M v(f) = 1, rv(g^N) = −c_2 rv(f^M)}`, which is the disjoint union of the sets
`Y^{1/d}_q(c)`, `c_2 c^d = −1`, each of volume `D_q(c)` by Lemma 7.3 (a). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section9

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

section PolyRadialHelpers

open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8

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

private theorem gamma_pow_eq_qpow (γ : GammaU) (p : ℕ) :
    γ ^ p = GammaCells.qpow γ (p : ℚ) := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_npow, GammaCells.ι_qpow, Nat.cast_smul_eq_nsmul]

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

private theorem cVF_pow (c : ℂ) (k : ℕ) : cVF (c ^ k) = cVF c ^ k :=
  map_pow (ambientComplexFieldHom ambient.e) c k

private theorem cVF_neg_inv_mul {c₂ : ℂ} (hc₂ : c₂ ≠ 0) :
    cVF (-c₂⁻¹) * ((-1 : VFU) * cVF c₂) = 1 := by
  have h1 : (-1 : VFU) * cVF c₂ = cVF (-c₂) := by
    change (-1 : VFU) * ambientComplexFieldHom ambient.e c₂ =
      ambientComplexFieldHom ambient.e (-c₂)
    rw [map_neg, neg_one_mul]
  rw [h1]
  change ambientComplexFieldHom ambient.e (-c₂⁻¹) * ambientComplexFieldHom ambient.e (-c₂) = 1
  rw [← map_mul, neg_mul_neg, inv_mul_cancel₀ hc₂, map_one]

/-- If `v(u) = 0` and `rv(u^d) = rv(−c₂⁻¹)` with `d > 0` and `c₂ ≠ 0`, then `rv(u) = rv(c)` for
some complex root `c` of `c₂ Y^d = −1`. -/
private theorem exists_negOneRootScaled_of_rvU_pow {d : ℕ} (hd : 0 < d) {c₂ : ℂ} (hc₂ : c₂ ≠ 0)
    {u : VFU} (hvu : Values.vfValueHom u = 1) (hpow : rvU (u ^ d) = rvU (cVF (-c₂⁻¹))) :
    ∃ c ∈ negOneRootsScaled d c₂, rvU u = rvU (cVF c) := by
  let valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
    Values.presentationValuation (M := 𝕌)
  let cVFHom : ℂ →+* VFU := ambientComplexFieldHom ambient.e
  let Q : Polynomial ℂ := Polynomial.X ^ d + Polynomial.C c₂⁻¹
  have hQ : Q ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [Q, zero_pow hd.ne', inv_ne_zero hc₂] at he
  have hvalU_le (x y : VFU) : valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
    (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)
  have hvy : valU u = 1 := by
    apply le_antisymm
    · have h := (hvalU_le u 1).mpr (by rw [map_one, hvu])
      simpa only [map_one] using h
    · have h := (hvalU_le 1 u).mpr (by rw [map_one, hvu])
      simpa only [map_one] using h
  have hval_eval_ne : valU (Polynomial.eval₂ cVFHom u Q) ≠ 1 := by
    have heval : Polynomial.eval₂ cVFHom u Q = u ^ d - cVF (-c₂⁻¹) := by
      simp [Q, cVF, cVFHom, map_neg, sub_neg_eq_add]
    rw [heval]
    have hneg_inv : (-c₂⁻¹ : ℂ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc₂)
    have hcVF_ne : cVF (-c₂⁻¹) ≠ 0 := fun h =>
      hneg_inv (cVFHom.injective (h.trans (map_zero cVFHom).symm))
    have hclose : Values.vfValueHom (cVF (-c₂⁻¹)) < Values.vfValueHom (u ^ d - cVF (-c₂⁻¹)) :=
      (DiamondIntegral.Section6.rv_eq_iff_value_close hcVF_ne).mp hpow
    have hval_c : Values.vfValueHom (cVF (-c₂⁻¹)) = 1 :=
      DiamondIntegral.Section8.Milnor.complex_value ambient (-c₂⁻¹) hneg_inv
    rw [hval_c] at hclose
    have hlt : valU (u ^ d - cVF (-c₂⁻¹)) < 1 := by
      rw [← not_le]
      intro hle
      have hle' := (hvalU_le 1 (u ^ d - cVF (-c₂⁻¹))).mp (by simpa only [map_one] using hle)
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
  have hc_mem : c ∈ negOneRootsScaled d c₂ := by
    rw [mem_negOneRootsScaled hd hc₂]
    have hcr := (Polynomial.mem_roots hQ).mp hc_root
    rw [Polynomial.IsRoot.def] at hcr
    simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hcr
    have hcd : c ^ d = -c₂⁻¹ := eq_neg_of_add_eq_zero_left hcr
    rw [hcd, mul_neg, mul_inv_cancel₀ hc₂]
  have htoRV := congrArg SpecialTransformations.Section4.ResiduePurity.residueRV hcy
  rw [residueRV_cRes c] at htoRV
  have hy_rv : SpecialTransformations.Section4.ResiduePurity.residueRV
      (IsLocalRing.residue valU.valuationSubring yO) = rvU u := by
    change CanonicalResidue.toRV valU Values.presentation_compatible
      (IsLocalRing.residue valU.valuationSubring yO) = CanonicalRV.encodedRv u
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction]
    simp only [yO, hvy, ↓reduceIte]
  exact ⟨c, hc_mem, hy_rv.symm.trans htoRV.symm⟩

/-- The antidiagonal locus of `(g^N, c₂ f^M)` on the slice `N v(g) = M v(f) = 1`. -/
private theorem antidiagonalLocus_scaled_carrier (N M : ℕ+) (c₂ : ℂ) :
    (antidiagonalLocus (gPowSlice A g f N M) (fPowSliceScaled A g f N M c₂)).carrier =
      {x | ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
        Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem ∧
        Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) =
          rvNeg (Section2.rv 𝕌 (cVF c₂ * (f a).val 0 ^ (M : ℕ)))} := by
  ext x
  constructor
  · rintro ⟨b, rfl, hrv⟩
    obtain ⟨a, ha, hgv, hfv⟩ := b.property
    have hba : (⟨b.val, equalSlice_subset A g f N M b.property⟩ : A) = a := Subtype.ext ha.symm
    refine ⟨a, ha, hgv, hfv, ?_⟩
    change Section2.rv 𝕌 ((g ⟨b.val, equalSlice_subset A g f N M b.property⟩).val 0 ^ (N : ℕ)) =
      rvNeg (Section2.rv 𝕌 (polyEval (Polynomial.C c₂ * Polynomial.X ^ (M : ℕ))
        ((f ⟨b.val, equalSlice_subset A g f N M b.property⟩).val 0))) at hrv
    rw [hba] at hrv
    simpa only [polyEval, cVF, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow] using hrv
  · rintro ⟨a, rfl, hgv, hfv, hrv⟩
    refine ⟨⟨a.val, ⟨a, rfl, hgv, hfv⟩⟩, rfl, ?_⟩
    change Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) =
      rvNeg (Section2.rv 𝕌 (polyEval (Polynomial.C c₂ * Polynomial.X ^ (M : ℕ)) ((f a).val 0)))
    simpa only [polyEval, cVF, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow] using hrv

end PolyRadialHelpers

/-- **The analogue of Lemma 7.3 (b)** (proof of Proposition 9.1). For positive integers `N`, `M`,
with `q = N/M` and `d = gcd(N, M)`, and `c_2 ∈ ℂ^×`:
`Ψ̈(B^{c_2}_{N,M}) = ∑_{c_2 c^d = −1} D_q(c)`. -/
theorem psiDdot_angularInputBc (N M : ℕ+) (c₂ : ℂ) (hc₂ : c₂ ≠ 0) :
    psiDdot WeightSeq.oneOne le_rfl (angularInputBc A g f N M c₂ hc₂) =
      ∑ c ∈ negOneRootsScaled (Nat.gcd N M) c₂, dq A g f ((N : ℚ) / M) c := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have h1d : (0 : ℚ) < 1 / (d : ℚ) := div_pos one_pos (Nat.cast_pos.mpr hd)
  have hdp : d * q.num.natAbs = N := slope_num N M
  have hdr : d * q.den = M := slope_den N M
  rw [angularInputBc, lemma_4_7_b (gPowSlice A g f N M) (fPowSliceScaled A g f N M c₂)
    (gPowSlice_value A g f N M) (fPowSliceScaled_value A g f N M hc₂)]
  let U := vfSetObject (mixedToS (antidiagonalLocus (gPowSlice A g f N M)
    (fPowSliceScaled A g f N M c₂)))
  let e : Fin (negOneRootsScaled d c₂).card ≃ negOneRootsScaled d c₂ :=
    (negOneRootsScaled d c₂).equivFin.symm
  let pieces : Fin (negOneRootsScaled d c₂).card →
      GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
    fun i => mixedToS (ySet A g f q (e i).val (1 / (d : ℚ)))
  -- Pairwise disjointness of the `Y^{1/d}_q(c)` for distinct `c` with `c₂ c^d = −1`.
  have hdisj : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨a₁, rfl, _, _, _, _, h₁⟩ ⟨a₂, ha, _, _, _, _, h₂⟩
    have haeq : a₂ = a₁ := Subtype.ext ha
    subst haeq
    exact hij (e.injective (Subtype.ext (rvU_cVF_inj (h₁.symm.trans h₂))))
  -- Covering: the antidiagonal locus is the union of the `Y^{1/d}_q(c)`, `c₂ c^d = −1`.
  have hcover : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (antidiagonalLocus (gPowSlice A g f N M)
      (fPowSliceScaled A g f N M c₂)).carrier ↔ _
    rw [antidiagonalLocus_scaled_carrier A g f N M c₂]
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
    have hrv_inv : rvU (cVF (-c₂⁻¹)) * (rvU (-1 : VFU) * rvU (cVF c₂)) = 1 := by
      rw [← rvU_mul, ← rvU_mul, cVF_neg_inv_mul hc₂, rvU_one]
    have hrv_inv' : (rvU (-1 : VFU) * rvU (cVF c₂)) * rvU (cVF (-c₂⁻¹)) = 1 := by
      rw [← rvU_mul, ← rvU_mul, mul_comm ((-1 : VFU) * cVF c₂), cVF_neg_inv_mul hc₂, rvU_one]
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
      have hrv_pow : rvU (u ^ d) = rvU (cVF (-c₂⁻¹)) := by
        have hanti' : rvU ((g a).val 0 ^ (N : ℕ)) =
            rvU (-1 : VFU) * rvU (cVF c₂ * (f a).val 0 ^ (M : ℕ)) := hanti
        have hinvg : rvU ((g a).val 0 ^ (N : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹) = 1 := by
          rw [← rvU_mul, mul_inv_cancel₀ (pow_ne_zero _ hgx), rvU_one]
        calc rvU (u ^ d)
            = rvU ((f a).val 0 ^ (M : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹) := by
                rw [hud, rvU_mul]
          _ = 1 * (rvU ((f a).val 0 ^ (M : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) :=
                (one_mul _).symm
          _ = (rvU (cVF (-c₂⁻¹)) * (rvU (-1 : VFU) * rvU (cVF c₂))) *
                (rvU ((f a).val 0 ^ (M : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by
                rw [hrv_inv]
          _ = rvU (cVF (-c₂⁻¹)) *
                ((rvU (-1 : VFU) * (rvU (cVF c₂) * rvU ((f a).val 0 ^ (M : ℕ)))) *
                  rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by
                simp only [mul_assoc]
          _ = rvU (cVF (-c₂⁻¹)) *
                ((rvU (-1 : VFU) * rvU (cVF c₂ * (f a).val 0 ^ (M : ℕ))) *
                  rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by
                rw [← rvU_mul]
          _ = rvU (cVF (-c₂⁻¹)) *
                (rvU ((g a).val 0 ^ (N : ℕ)) * rvU (((g a).val 0 ^ (N : ℕ))⁻¹)) := by
                rw [← hanti']
          _ = rvU (cVF (-c₂⁻¹)) := by rw [hinvg, mul_one]
      obtain ⟨c, hc_mem, hrc⟩ := exists_negOneRootScaled_of_rvU_pow hd hc₂ hvu hrv_pow
      refine ⟨e.symm ⟨c, hc_mem⟩, ?_⟩
      change a.val ∈ (ySet A g f q (e (e.symm ⟨c, hc_mem⟩)).val (1 / (d : ℚ))).carrier
      rw [e.apply_symm_apply]
      exact ⟨a, rfl, hgx, hfx, hvg, hvf, hrc⟩
    · rintro ⟨i, a, rfl, hgx, hfx, hvg, hvf, hrc⟩
      have hcd : c₂ * (e i).val ^ d = -1 := (mem_negOneRootsScaled hd hc₂ _).mp (e i).property
      have hcd' : (e i).val ^ d = -c₂⁻¹ := by
        have h := congrArg (c₂⁻¹ * ·) hcd
        rw [← mul_assoc, inv_mul_cancel₀ hc₂, one_mul, mul_neg, mul_one] at h
        exact h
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
      have hrv_pow : rvU (((ratioMap A g f q a).val 0) ^ d) = rvU (cVF (-c₂⁻¹)) := by
        rw [rvU_pow, hrc, ← rvU_pow, ← cVF_pow, hcd']
      have hud : ((ratioMap A g f q a).val 0) ^ d =
          (f a).val 0 ^ (M : ℕ) * ((g a).val 0 ^ (N : ℕ))⁻¹ := by
        change ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) ^ d = _
        rw [mul_pow, inv_pow, hgp_pow, hfr_pow]
      have hanti : Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) =
          rvNeg (Section2.rv 𝕌 (cVF c₂ * (f a).val 0 ^ (M : ℕ))) := by
        change rvU ((g a).val 0 ^ (N : ℕ)) =
          rvU (-1 : VFU) * rvU (cVF c₂ * (f a).val 0 ^ (M : ℕ))
        have hinvg : rvU (((g a).val 0 ^ (N : ℕ))⁻¹) * rvU ((g a).val 0 ^ (N : ℕ)) = 1 := by
          rw [← rvU_mul, inv_mul_cancel₀ (pow_ne_zero _ hgx), rvU_one]
        calc rvU ((g a).val 0 ^ (N : ℕ))
            = 1 * rvU ((g a).val 0 ^ (N : ℕ)) := (one_mul _).symm
          _ = ((rvU (-1 : VFU) * rvU (cVF c₂)) * rvU (cVF (-c₂⁻¹))) *
                rvU ((g a).val 0 ^ (N : ℕ)) := by rw [hrv_inv']
          _ = (rvU (-1 : VFU) * rvU (cVF c₂)) *
                (rvU (cVF (-c₂⁻¹)) * rvU ((g a).val 0 ^ (N : ℕ))) := by rw [mul_assoc]
          _ = (rvU (-1 : VFU) * rvU (cVF c₂)) *
                (rvU (((ratioMap A g f q a).val 0) ^ d) * rvU ((g a).val 0 ^ (N : ℕ))) := by
                rw [hrv_pow]
          _ = (rvU (-1 : VFU) * rvU (cVF c₂)) *
                (rvU ((f a).val 0 ^ (M : ℕ)) *
                  (rvU (((g a).val 0 ^ (N : ℕ))⁻¹) * rvU ((g a).val 0 ^ (N : ℕ)))) := by
                rw [hud, rvU_mul, mul_assoc (rvU ((f a).val 0 ^ (M : ℕ)))]
          _ = (rvU (-1 : VFU) * rvU (cVF c₂)) * rvU ((f a).val 0 ^ (M : ℕ)) := by
                rw [hinvg, mul_one]
          _ = rvU (-1 : VFU) * (rvU (cVF c₂) * rvU ((f a).val 0 ^ (M : ℕ))) := by
                rw [mul_assoc]
          _ = rvU (-1 : VFU) * rvU (cVF c₂ * (f a).val 0 ^ (M : ℕ)) := by
                rw [← rvU_mul]
      exact ⟨a, rfl, hvgN, hvfM, hanti⟩
  -- Apply finite partition additivity of `Vol` and Lemma 7.3 (a) at `γ = 1/d`.
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hdisj hcover, map_sum]
  calc ∑ i : Fin (negOneRootsScaled d c₂).card, VolObj (vfSetObject (pieces i))
      = ∑ i : Fin (negOneRootsScaled d c₂).card, dq A g f q (e i).val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne0 : (e i).val ≠ 0 := by
            intro h0
            have hcd := (mem_negOneRootsScaled hd hc₂ _).mp (e i).property
            rw [h0, zero_pow hd.ne', mul_zero] at hcd
            exact one_ne_zero (neg_eq_zero.mp hcd.symm)
          exact lemma_7_3_a_gamma A g f q hq (e i).val hne0 (1 / (d : ℚ)) h1d
    _ = ∑ c : negOneRootsScaled d c₂, dq A g f q c.val :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ c ∈ negOneRootsScaled d c₂, dq A g f q c :=
          Finset.sum_coe_sort (negOneRootsScaled d c₂) _

end AllExponent.Section9
