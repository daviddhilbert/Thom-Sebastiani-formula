import AllExponentSection8.Basic

/-! # Section 8: the region `N v(g) = M v(f) < 1`

With `q = N/M = p/r`, `d = gcd(N, M)` and `U = f^r / g^p` (Section 7's `ratioMap`), the proof of
Theorem 8.1 computes the contribution of the region `N v(g) = M v(f) < 1` to `𝒮_{g^N + f^M}`.

On this region `g ≠ 0`, `f ≠ 0`, `v(U) = 0` and `g^N + f^M = g^N (1 + U^d)`. Since
`v(g^N) < 1 = v(g^N + f^M)` on the Milnor fiber, the leading terms cancel: `rv(U) = c` for some
`c ∈ ℂ` with `c^d = −1` (the residue roots of `1 + Y^d` are the residues of its complex roots). These
roots are simple, so on `v(U − c) > 0`

  `rv(1 + U^d) = d c^{d−1} rv(U − c)`, `rv(g^N + f^M) = d c^{d−1} rv(g^N (U − c))`.

Conversely, `g ≠ 0`, `v(U − c) > 0` and `v(g^N (U − c)) = 1` force `N v(g) = M v(f) < 1`. So the part
of the Milnor fiber in the region is the disjoint union, over `c^d = −1`, of the sets

  `{x ∈ A : g(x) ≠ 0, v(U(x) − c) > 0, rv(g(x)^N (U(x) − c)) = λ_c rv(t)}`, `λ_c = (d c^{d−1})^{−1}`

(`cancelPiece`; `cancelRegion_milnorSlice_carrier`, `cancelPiece_pairwiseDisjoint`). By Lemma 4.4
(`lemma_4_4`), applied to the function `g^N (U − c)`, which is defined over `ℂ`, each has volume
`C_q(c; N)` (`cancelPiece_volume`), and the region contributes `∑_{c^d = −1} C_q(c; N)`
(`cancelContribution_eq`). No hypothesis on `g`, `f` is needed. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- For `q = N/M`, `d = gcd(N, M)` and `c ∈ ℂ`, the set
`{x ∈ A : g(x) ≠ 0, v(U(x) − c) > 0, rv(g(x)^N (U(x) − c)) = λ_c rv(t)}`, with
`λ_c = (d c^{d−1})^{−1}`: the scalar Milnor slice (Section 4's `scalarSlice`) of `g^N (U − c)` on the
contact set `{g ≠ 0, v(U − c) > 0}` of Definition 7.4. -/
def cancelPiece (N M : ℕ+) (c : ℂ) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  scalarSlice (mixedToS (setCToS0 (contactSet A g f ((N : ℚ) / M) c)))
    (vfMapToS (mapCToS0 ((contactMap A g f ((N : ℚ) / M) c (N : ℕ)).restrict
      (contactSet_subset A g f ((N : ℚ) / M) c))))
    (cancelScalar (Nat.gcd N M) c)

private theorem mem_negOneRoots_iff {d : ℕ} (hd : 0 < d) (c : ℂ) :
    c ∈ negOneRoots d ↔ c ^ d = -1 := by
  simp only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd]

private theorem negOneRoot_ne_zero {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ^ d = -1) : c ≠ 0 := by
  intro h
  rw [h, zero_pow hd.ne'] at hc
  exact neg_ne_zero.mpr one_ne_zero hc.symm

private theorem cancelScalar_ne_zero {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ^ d = -1) :
    cancelScalar d c ≠ 0 :=
  inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ (negOneRoot_ne_zero hd hc)))

private theorem rvU_eq_cVF_iff {u : VFU} {c : ℂ} (hc : c ≠ 0) :
    rvU u = rvU (cVF c) ↔ 1 < Values.vfValueHom (u - cVF c) := by
  let C := ambientComplexFieldHom ambient.e
  have hcV : cVF c ≠ 0 := fun h => hc (C.injective (h.trans (map_zero C).symm))
  rw [DiamondIntegral.Section6.rv_eq_iff_value_close hcV]
  change Values.vfValueHom (cVF c) < Values.vfValueHom (u - cVF c) ↔ _
  rw [DiamondIntegral.Section8.Milnor.complex_value ambient c hc]

private theorem value_neg_one : Values.vfValueHom (-1 : VFU) = 1 := by
  let C := ambientComplexFieldHom ambient.e
  have h : (-1 : VFU) = C (-1 : ℂ) := by rw [map_neg, map_one]
  rw [h]
  exact DiamondIntegral.Section8.Milnor.complex_value ambient (-1) (neg_ne_zero.mpr one_ne_zero)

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
    rw [value_neg_one] at hclose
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

private theorem vfValueHom_ne_zero {x : VFU} (hx : x ≠ 0) : Values.vfValueHom x ≠ 0 := by
  intro h
  apply hx
  change Values.vrv (CanonicalRV.encodedRv x) = 0 at h
  rw [← Values.infinity_eq_zero, Values.vrv_eq_infinity_iff] at h
  exact (CanonicalRV.encodedRv_zero_iff x).mp h

private theorem value_lt_mul_iff {G z : VFU} (hG : G ≠ 0) :
    Values.vfValueHom G < Values.vfValueHom (G * z) ↔ 1 < Values.vfValueHom z := by
  rw [map_mul, mul_comm (Values.vfValueHom G)]
  have h : 1 * Values.vfValueHom G < Values.vfValueHom z * Values.vfValueHom G ↔
      1 < Values.vfValueHom z := by
    rw [lt_iff_not_ge, lt_iff_not_ge,
      DiamondIntegral.Section5.GammaQE.gammaTop_mul_le_mul_iff _ _ _ (vfValueHom_ne_zero hG)]
  simpa only [one_mul] using h

private theorem value_pow_eq_one {u : VFU} {d : ℕ} (hd : 0 < d)
    (h : Values.vfValueHom (u ^ d) = 1) : Values.vfValueHom u = 1 := by
  have hu : u ≠ 0 := by
    intro hu
    simp only [hu, zero_pow hd.ne', map_zero, zero_ne_one] at h
  let γ : GammaU := ⟨Values.vfValueHom u, by
    rw [Values.infinity_eq_zero]
    exact vfValueHom_ne_zero hu⟩
  have hγ : γ ^ d = (1 : GammaU) ^ d := by
    apply Subtype.ext
    change Values.gammaValHom (γ ^ d) = Values.gammaValHom ((1 : GammaU) ^ d)
    rw [one_pow, map_one, map_pow]
    change (Values.vfValueHom u) ^ d = 1
    rwa [← map_pow]
  exact (congrArg Subtype.val ((pow_left_strictMono (M := GammaU) hd.ne').injective hγ)).trans
    Values.gamma_val_one

private theorem value_cancel_pow {G u : VFU} {d : ℕ} (hG : G ≠ 0) (hd : 0 < d)
    (h : Values.vfValueHom G < Values.vfValueHom (G * (1 + u ^ d))) :
    Values.vfValueHom u = 1 ∧ rvU (u ^ d) = rvU (-1 : VFU) := by
  have hpos := (value_lt_mul_iff hG).mp h
  have hrv : rvU (u ^ d) = rvU (-1 : VFU) := by
    apply (DiamondIntegral.Section6.rv_eq_iff_value_close (neg_ne_zero.mpr one_ne_zero)).mpr
    change Values.vfValueHom (-1 : VFU) < Values.vfValueHom (u ^ d - (-1 : VFU))
    simpa only [value_neg_one, sub_neg_eq_add, add_comm (u ^ d)] using hpos
  have hvd : Values.vfValueHom (u ^ d) = 1 := (congrArg Values.vrv hrv).trans value_neg_one
  exact ⟨value_pow_eq_one hd hvd, hrv⟩

private theorem cancelRegion_scalar_iff {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ^ d = -1)
    (G u : VFU) (hclose : 1 < Values.vfValueHom (u - cVF c)) :
    rvU (G * (1 + u ^ d)) = rvU tElem ↔
      rvU (G * (u - cVF c)) = rvScalarT (cancelScalar d c) := by
  let C := ambientComplexFieldHom ambient.e
  have hc0 := negOneRoot_ne_zero hd hc
  have hcV : cVF c ≠ 0 := by
    simpa only [map_zero] using C.injective.ne hc0
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc0
  have hrv : rvU u = rvU (cVF c) := (rvU_eq_cVF_iff hc0).mpr hclose
  let b : ℂ := (d : ℂ) * c ^ (d - 1)
  have hb0 : b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hc0)
  have hbV : cVF b ≠ 0 := by
    simpa only [map_zero] using C.injective.ne hb0
  let Q (x : VFU) : VFU := ∑ i ∈ Finset.range d, x ^ i * (cVF c) ^ (d - 1 - i)
  have hQeval : Q (cVF c) = cVF b := by
    unfold Q
    calc
      (∑ i ∈ Finset.range d, (cVF c) ^ i * (cVF c) ^ (d - 1 - i)) =
          ∑ _i ∈ Finset.range d, (cVF c) ^ (d - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← pow_add]
        congr 1
        have hi' := Finset.mem_range.mp hi
        omega
      _ = cVF b := by
        change (∑ _i ∈ Finset.range d, (C c) ^ (d - 1)) = C b
        simp [b, Finset.sum_const, nsmul_eq_mul]
  have hterm (i : ℕ) : 1 < Values.vfValueHom
      (u ^ i * (cVF c) ^ (d - 1 - i) - (cVF c) ^ i * (cVF c) ^ (d - 1 - i)) := by
    have htermV : (cVF c) ^ i * (cVF c) ^ (d - 1 - i) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hcV) (pow_ne_zero _ hcV)
    have htermval : Values.vfValueHom ((cVF c) ^ i * (cVF c) ^ (d - 1 - i)) = 1 := by
      rw [map_mul, map_pow, map_pow, hcval, one_pow, one_pow, mul_one]
    rw [← htermval]
    apply (DiamondIntegral.Section6.rv_eq_iff_value_close htermV).mp
    change RVOperations.rvHom _ = RVOperations.rvHom _
    have hrv' : RVOperations.rvHom u = RVOperations.rvHom (cVF c) := hrv
    simp only [map_mul, map_pow, hrv']
  have hsum (k : ℕ) : 1 < Values.vfValueHom
      (∑ i ∈ Finset.range k,
        (u ^ i * (cVF c) ^ (d - 1 - i) - (cVF c) ^ i * (cVF c) ^ (d - 1 - i))) := by
    induction k with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      simpa only [Values.gamma_val_one] using
        SpecialTransformations.Section9.gamma_lt_value_zero (1 : GammaU)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact DiamondIntegral.Section8.Milnor.value_add_gt ambient ih (hterm k)
  have hQrv : rvU (Q u) = rvU (cVF b) := by
    apply (DiamondIntegral.Section6.rv_eq_iff_value_close hbV).mpr
    change Values.vfValueHom (cVF b) < Values.vfValueHom (Q u - cVF b)
    rw [DiamondIntegral.Section8.Milnor.complex_value ambient b hb0, ← hQeval]
    unfold Q
    rw [← Finset.sum_sub_distrib]
    exact hsum d
  have hcpow : (cVF c) ^ d = -1 := by
    change (C c) ^ d = -1
    rw [← map_pow, hc, map_neg, map_one]
  have hpoly : Q u * (u - cVF c) = 1 + u ^ d := by
    unfold Q
    rw [geom_sum₂_mul, hcpow, sub_neg_eq_add, add_comm]
  have hlin : rvU (G * (1 + u ^ d)) = rvU ((G * (u - cVF c)) * cVF b) := by
    rw [← hpoly, mul_comm (Q u), ← mul_assoc]
    exact DiamondIntegral.Section6.rv_multiply_same_leading_term _ _ _ hQrv
  have hscale : (cVF (cancelScalar d c) * tElem) * cVF b = tElem := by
    change (C b⁻¹ * tElem) * C b = tElem
    rw [map_inv₀, mul_comm _ tElem, mul_assoc, inv_mul_cancel₀ hbV, mul_one]
  rw [hlin]
  constructor
  · intro h
    have h' := DiamondIntegral.Section6.rv_multiply_same_leading_term (cVF b)⁻¹ _ _ h
    have hcancel : (cVF b)⁻¹ * ((G * (u - cVF c)) * cVF b) = G * (u - cVF c) := by
      rw [mul_comm (G * (u - cVF c)) (cVF b), ← mul_assoc, inv_mul_cancel₀ hbV, one_mul]
    rw [hcancel] at h'
    simpa only [rvScalarT, cancelScalar, map_inv₀] using h'
  · intro h
    change rvU (G * (u - cVF c)) = rvU (cVF (cancelScalar d c) * tElem) at h
    simpa only [mul_comm (cVF b), hscale] using
      DiamondIntegral.Section6.rv_multiply_same_leading_term (cVF b) _ _ h

private theorem ratio_pow_mul (N M : ℕ+) (a : A) (hg : (g a).val 0 ≠ 0) :
    (ratioMap A g f ((N : ℚ) / M) a).val 0 ^ Nat.gcd N M * (g a).val 0 ^ (N : ℕ) =
      (f a).val 0 ^ (M : ℕ) := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  have hgp : ((g a).val 0 ^ q.num.natAbs) ^ d = (g a).val 0 ^ (N : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.num.natAbs d, show d * q.num.natAbs = N from slope_num N M]
  have hfp : ((f a).val 0 ^ q.den) ^ d = (f a).val 0 ^ (M : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.den d, show d * q.den = M from slope_den N M]
  change ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) ^ d * (g a).val 0 ^ (N : ℕ) = _
  rw [mul_pow, inv_pow, hfp, hgp, inv_mul_cancel_right₀ (pow_ne_zero _ hg)]

private theorem mem_cancelPiece (N M : ℕ+) (c : ℂ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (cancelPiece A g f N M c).carrier ↔
      ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧
        1 < Values.vfValueHom ((ratioMap A g f ((N : ℚ) / M) a).val 0 - cVF c) ∧
        rvU ((contactMap A g f ((N : ℚ) / M) c N a).val 0) =
          rvScalarT (cancelScalar (Nat.gcd N M) c) := by
  constructor
  · rintro ⟨⟨_, a, rfl, hnz, hclose⟩, rfl, hrv⟩
    exact ⟨a, rfl, hnz, hclose, hrv⟩
  · rintro ⟨a, rfl, hnz, hclose, hrv⟩
    exact ⟨⟨a.val, a, rfl, hnz, hclose⟩, rfl, hrv⟩

private theorem mem_cancelRegion_milnorSlice (N M : ℕ+)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (milnorSlice (mixedToS (cancelRegion A g f N M))
      ((vfMapToS (sumPowMap g f N M)).restrict (cancelRegion_subset A g f N M))).carrier ↔
      ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) < Values.vfValueHom tElem ∧
        rvU ((g a).val 0 ^ (N : ℕ) + (f a).val 0 ^ (M : ℕ)) = rvU tElem := by
  constructor
  · rintro ⟨⟨_, a, rfl, heq, hlt⟩, rfl, hrv⟩
    exact ⟨a, rfl, heq, hlt, hrv⟩
  · rintro ⟨a, rfl, heq, hlt, hrv⟩
    exact ⟨⟨a.val, a, rfl, heq, hlt⟩, rfl, hrv⟩

/-- The part of the Milnor fiber of `g^N + f^M` in the region `N v(g) = M v(f) < 1` is the union,
over `c^d = −1`, of the sets `{g ≠ 0, v(U − c) > 0, rv(g^N (U − c)) = λ_c rv(t)}`. -/
theorem cancelRegion_milnorSlice_carrier (N M : ℕ+) :
    (milnorSlice (mixedToS (cancelRegion A g f N M))
        ((vfMapToS (sumPowMap g f N M)).restrict (cancelRegion_subset A g f N M))).carrier =
      ⋃ c ∈ negOneRoots (Nat.gcd N M), (cancelPiece A g f N M c).carrier := by
  let d : ℕ := Nat.gcd N M
  let q : ℚ := (N : ℚ) / M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hsum (a : A) (hg : (g a).val 0 ≠ 0) :
      (g a).val 0 ^ (N : ℕ) + (f a).val 0 ^ (M : ℕ) =
        (g a).val 0 ^ (N : ℕ) * (1 + (ratioMap A g f q a).val 0 ^ d) := by
    rw [mul_add, mul_one, mul_comm ((g a).val 0 ^ (N : ℕ)) ((ratioMap A g f q a).val 0 ^ d)]
    exact congrArg (((g a).val 0 ^ (N : ℕ)) + ·) (ratio_pow_mul A g f N M a hg).symm
  ext x
  simp only [mem_cancelRegion_milnorSlice, Set.mem_iUnion, mem_cancelPiece]
  constructor
  · rintro ⟨a, rfl, _, hlt, hrv⟩
    let G := (g a).val 0 ^ (N : ℕ)
    let u := (ratioMap A g f q a).val 0
    have hG : G ≠ 0 := by
      intro h
      change Values.vfValueHom G < Values.vfValueHom tElem at hlt
      rw [h, map_zero, ← Values.infinity_eq_zero] at hlt
      exact (not_le_of_gt hlt) (Values.le_infinity _)
    have hg : (g a).val 0 ≠ 0 := fun h => hG (by simp only [G, h, zero_pow N.ne_zero])
    rw [hsum a hg] at hrv
    have hval : Values.vfValueHom (G * (1 + u ^ d)) = Values.vfValueHom tElem :=
      congrArg Values.vrv hrv
    obtain ⟨hu, hpow⟩ := value_cancel_pow hG hd (hval.symm ▸ hlt)
    obtain ⟨c, hc, hrc⟩ := exists_negOneRoot_of_rvU_pow_eq_neg_one hd hu hpow
    have hcd := (mem_negOneRoots_iff hd c).mp hc
    have hclose := (rvU_eq_cVF_iff (negOneRoot_ne_zero hd hcd)).mp hrc
    exact ⟨c, hc, a, rfl, hg, hclose, (cancelRegion_scalar_iff hd hcd G u hclose).mp hrv⟩
  · rintro ⟨c, hc, a, rfl, hg, hclose, hrv⟩
    let G := (g a).val 0 ^ (N : ℕ)
    let u := (ratioMap A g f q a).val 0
    have hcd := (mem_negOneRoots_iff hd c).mp hc
    have hc0 := negOneRoot_ne_zero hd hcd
    have hu : Values.vfValueHom u = 1 :=
      (congrArg Values.vrv ((rvU_eq_cVF_iff hc0).mpr hclose)).trans
        (DiamondIntegral.Section8.Milnor.complex_value ambient c hc0)
    change rvU (G * (u - cVF c)) = rvScalarT (cancelScalar d c) at hrv
    have hval : Values.vfValueHom (G * (u - cVF c)) = Values.vfValueHom (cVF (cancelScalar d c) * tElem) :=
      congrArg Values.vrv hrv
    conv_rhs at hval =>
      rw [map_mul, DiamondIntegral.Section8.Milnor.complex_value ambient _ (cancelScalar_ne_zero hd hcd), one_mul]
    refine ⟨a, rfl, ?_, ?_, ?_⟩
    · rw [← ratio_pow_mul A g f N M a hg, map_mul]
      change Values.vfValueHom G = Values.vfValueHom (u ^ d) * Values.vfValueHom G
      rw [map_pow Values.vfValueHom u d, hu, one_pow, one_mul]
    · rw [← hval]
      exact (value_lt_mul_iff (pow_ne_zero _ hg)).mpr hclose
    · rw [hsum a hg]
      exact (cancelRegion_scalar_iff hd hcd G u hclose).mpr hrv

/-- The sets `{g ≠ 0, v(U − c) > 0, rv(g^N (U − c)) = λ_c rv(t)}`, `c^d = −1`, are pairwise
disjoint. -/
theorem cancelPiece_pairwiseDisjoint (N M : ℕ+) :
    (↑(negOneRoots (Nat.gcd N M)) : Set ℂ).PairwiseDisjoint
      (fun c => (cancelPiece A g f N M c).carrier) := by
  intro c hc e he hne
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a, rfl, _, ha, _⟩ := (mem_cancelPiece A g f N M c x).mp hx
  obtain ⟨b, hb, _, hbClose, _⟩ := (mem_cancelPiece A g f N M e a.val).mp hy
  have hab : b = a := Subtype.ext hb
  subst b
  have hd : 0 < Nat.gcd N M := Nat.gcd_pos_of_pos_left _ N.pos
  have hc₀ := negOneRoot_ne_zero hd ((mem_negOneRoots_iff hd c).mp hc)
  have he₀ := negOneRoot_ne_zero hd ((mem_negOneRoots_iff hd e).mp he)
  have hrv := ((rvU_eq_cVF_iff hc₀).mpr ha).symm.trans ((rvU_eq_cVF_iff he₀).mpr hbClose)
  have hclose := (rvU_eq_cVF_iff he₀).mp hrv
  change 1 < Values.vfValueHom
    (ambientComplexFieldHom ambient.e c - ambientComplexFieldHom ambient.e e) at hclose
  rw [← map_sub, DiamondIntegral.Section8.Milnor.complex_value ambient _ (sub_ne_zero.mpr hne)] at hclose
  exact (lt_irrefl 1) hclose

/-- By Lemma 4.4, for `c^d = −1`:
`Vol({g ≠ 0, v(U − c) > 0, rv(g^N (U − c)) = λ_c rv(t)}) = C_q(c; N)`. -/
theorem cancelPiece_volume (N M : ℕ+) {c : ℂ} (hc : c ∈ negOneRoots (Nat.gcd N M)) :
    VolObj (vfSetObject (cancelPiece A g f N M c)) = contactClass A g f ((N : ℚ) / M) c N := by
  have hd : 0 < Nat.gcd N M := Nat.gcd_pos_of_pos_left _ N.pos
  have hlam := cancelScalar_ne_zero hd ((mem_negOneRoots_iff hd c).mp hc)
  unfold cancelPiece contactClass milnorOpC
  exact lemma_4_4 _ _ _ hlam

/-- **The region `N v(g) = M v(f) < 1`** (proof of Theorem 8.1). Its contribution to
`𝒮_{g^N + f^M}` is `∑_{c^d = −1} C_q(c; N)`, with `q = N/M` and `d = gcd(N, M)`. -/
theorem cancelContribution_eq (N M : ℕ+) :
    cancelContribution A g f N M =
      ∑ c ∈ negOneRoots (Nat.gcd N M), contactClass A g f ((N : ℚ) / M) c N := by
  let d : ℕ := Nat.gcd N M
  let U := vfSetObject (milnorSlice (mixedToS (cancelRegion A g f N M))
    ((vfMapToS (sumPowMap g f N M)).restrict (cancelRegion_subset A g f N M)))
  let pieces (c : negOneRoots d) := cancelPiece A g f N M c.val
  have hdisj : ∀ i j : negOneRoots d, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    exact cancelPiece_pairwiseDisjoint A g f N M i.property j.property (fun h => hij (Subtype.ext h))
  have hcover : ∀ x, x ∈ U.domain.carrier ↔ ∃ i : negOneRoots d, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (milnorSlice (mixedToS (cancelRegion A g f N M))
      ((vfMapToS (sumPowMap g f N M)).restrict (cancelRegion_subset A g f N M))).carrier ↔ _
    rw [cancelRegion_milnorSlice_carrier A g f N M]
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨⟨c, hc⟩, hx⟩, fun ⟨c, hx⟩ => ⟨c.val, c.property, hx⟩⟩
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hdisj hcover, map_sum]
  calc ∑ i : negOneRoots d, VolObj (vfSetObject (pieces i))
      = ∑ i : negOneRoots d, contactClass A g f ((N : ℚ) / M) i.val N :=
        Finset.sum_congr rfl (fun i _ => cancelPiece_volume A g f N M i.property)
    _ = _ := Finset.sum_coe_sort (negOneRoots d) (fun c => contactClass A g f ((N : ℚ) / M) c N)

end AllExponent.Section8
