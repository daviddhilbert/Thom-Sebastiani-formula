import AllExponentSection9.Basic

/-! # Section 9: the region `N v(g) = M v(f) < 1` for `g^N + P(f)`

With `q = N/M = p/r`, `d = gcd(N, M)`, `U = f^r / g^p` and `c_2` the trailing coefficient of `P`:
on the region `N v(g) = M v(f) < 1` the leading terms of `g^N` and `P(f)` cancel exactly where
`rv(U) = c` with `c_2 c^d = −1`, and there `g^N + P(f) = g^N B^*` (proof of Proposition 9.1). When
`v(f) > 0` on `A`, `v(B^*) > 0` on the contact set `{g ≠ 0, v(U − c) > 0}`, so its Milnor fiber for
`g^N B^*` lies in the region; the part of `𝒮_{g^N + P(f)}` on the region is therefore
`∑_{c_2 c^d = −1} C_{q,P}(c; N)` (`polyPart_cancelRegion`). -/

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

private theorem cVF_ne_zero {c : ℂ} (hc : c ≠ 0) : cVF c ≠ 0 := by
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  exact fun h => hc (C.injective (h.trans (map_zero C).symm))

private theorem rvU_eq_cVF_iff {u : VFU} {c : ℂ} (hc : c ≠ 0) :
    rvU u = rvU (cVF c) ↔ 1 < Values.vfValueHom (u - cVF c) := by
  rw [DiamondIntegral.Section6.rv_eq_iff_value_close (cVF_ne_zero hc)]
  change Values.vfValueHom (cVF c) < Values.vfValueHom (u - cVF c) ↔ _
  rw [DiamondIntegral.Section8.Milnor.complex_value ambient c hc]

private theorem scaledRoot_ne_zero {d : ℕ} (hd : 0 < d) {k c : ℂ}
    (hc : k * c ^ d = -1) : c ≠ 0 := by
  intro h
  rw [h, zero_pow hd.ne', mul_zero] at hc
  exact neg_ne_zero.mpr one_ne_zero hc.symm

private theorem exists_scaledRoot_of_value_pos {d : ℕ} (hd : 0 < d) {k : ℂ}
    (hk : k ≠ 0) {u : VFU} (h : 1 < Values.vfValueHom (1 + cVF k * u ^ d)) :
    ∃ c ∈ negOneRootsScaled d k, 1 < Values.vfValueHom (u - cVF c) := by
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  let b : ℂ := -k⁻¹
  let R : Polynomial ℂ := Polynomial.X ^ d - Polynomial.C b
  have hunit : C k * (u ^ d - C b) = 1 + cVF k * u ^ d := by
    change C k * (u ^ d - C b) = 1 + C k * u ^ d
    have hb : C b = -(C k)⁻¹ := by simp only [b, map_neg, map_inv₀]
    rw [hb, sub_neg_eq_add, mul_add, mul_inv_cancel₀ (cVF_ne_zero hk), add_comm]
  rw [← hunit, map_mul, show Values.vfValueHom (C k) = 1 from
    DiamondIntegral.Section8.Milnor.complex_value ambient k hk, one_mul] at h
  have hfactor : u ^ d - C b = (R.roots.map (fun c => u - C c)).prod := by
    calc
      u ^ d - C b = Polynomial.eval₂ C u R := by
        simp only [R, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      _ = (R.roots.map (fun c => u - C c)).prod := by
        conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots_of_monic
          (Polynomial.monic_X_pow_sub_C b hd.ne')]
        simp only [Polynomial.eval₂_multiset_prod, Multiset.map_map, Function.comp_apply,
          Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [hfactor, map_multiset_prod, Multiset.map_map, Function.comp_def] at h
  by_contra! hnone
  have hle : ∀ v ∈ R.roots.map (fun c => Values.vfValueHom (u - C c)), v ≤ 1 := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hv
    exact hnone c (show c ∈ R.roots.toFinset from Multiset.mem_toFinset.mpr hc)
  exact (not_le_of_gt h) (by
    simpa only [one_pow] using Multiset.prod_le_pow_card _ 1 hle)

private theorem value_lt_mul_iff {G z : VFU} (hG : G ≠ 0) :
    Values.vfValueHom G < Values.vfValueHom (G * z) ↔ 1 < Values.vfValueHom z := by
  have hv : Values.vfValueHom G ≠ 0 := by
    intro h
    change Values.vrv (CanonicalRV.encodedRv G) = 0 at h
    rw [← Values.infinity_eq_zero, Values.vrv_eq_infinity_iff] at h
    exact hG ((CanonicalRV.encodedRv_zero_iff G).mp h)
  rw [map_mul, mul_comm (Values.vfValueHom G)]
  have h : 1 * Values.vfValueHom G < Values.vfValueHom z * Values.vfValueHom G ↔
      1 < Values.vfValueHom z := by
    rw [lt_iff_not_ge, lt_iff_not_ge,
      DiamondIntegral.Section5.GammaQE.gammaTop_mul_le_mul_iff _ _ _ hv]
  simpa only [one_mul] using h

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

private theorem cancelRegion_milnor_iff (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) (a : A) :
    (Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) ∧
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) < Values.vfValueHom tElem ∧
      rvU ((sumPolyMap g f N P a).val 0) = rvU tElem) ↔
    ∃ c ∈ negOneRootsScaled (Nat.gcd N M) P.trailingCoeff, (g a).val 0 ≠ 0 ∧
      1 < Values.vfValueHom ((ratioMap A g f ((N : ℚ) / M) a).val 0 - cVF c) ∧
      rvU ((contactMapP A g f N M P a).val 0) = rvU tElem := by
  let d : ℕ := Nat.gcd N M
  let G : VFU := (g a).val 0 ^ (N : ℕ)
  let x : VFU := (f a).val 0
  let u : VFU := (ratioMap A g f ((N : ℚ) / M) a).val 0
  let k : ℂ := P.trailingCoeff
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hk : k ≠ 0 := trailingCoeff_ne_zero hM
  constructor
  · rintro ⟨heq, hlt, hrv⟩
    change Values.vfValueHom G = Values.vfValueHom (x ^ (M : ℕ)) at heq
    change Values.vfValueHom G < Values.vfValueHom tElem at hlt
    have hG : G ≠ 0 := by
      intro h
      rw [h, map_zero, ← Values.infinity_eq_zero] at hlt
      exact (not_le_of_gt hlt) (Values.le_infinity _)
    have hg : (g a).val 0 ≠ 0 := fun h => hG (by simp only [G, h, zero_pow N.ne_zero])
    have hx : x ≠ 0 := by
      intro h
      rw [heq, h, zero_pow M.ne_zero, map_zero, ← Values.infinity_eq_zero] at hlt
      exact (not_le_of_gt hlt) (Values.le_infinity _)
    have hv : Values.vfValueHom (G + polyEval P x) = Values.vfValueHom tElem :=
      congrArg Values.vrv hrv
    have hrem : Values.vfValueHom G < Values.vfValueHom (-(polyEval P x - cVF k * x ^ (M : ℕ))) := by
      rw [SpecialTransformations.Section9.vfValue_neg, heq]
      exact polyEval_sub_lead_value hM (hf a) hx
    have hlead : Values.vfValueHom G < Values.vfValueHom (G + cVF k * x ^ (M : ℕ)) := by
      have hsum := DiamondIntegral.Section8.Milnor.value_add_gt ambient (hlt.trans_eq hv.symm) hrem
      have hs : G + polyEval P x + -(polyEval P x - cVF k * x ^ (M : ℕ)) =
          G + cVF k * x ^ (M : ℕ) := by ring
      rwa [hs] at hsum
    have hratio : u ^ d * G = x ^ (M : ℕ) := ratio_pow_mul A g f N M a hg
    have hfactor : G + cVF k * x ^ (M : ℕ) = G * (1 + cVF k * u ^ d) := by
      rw [← hratio]
      ring
    rw [hfactor, value_lt_mul_iff hG] at hlead
    obtain ⟨c, hc, hclose⟩ := exists_scaledRoot_of_value_pos hd hk hlead
    exact ⟨c, hc, hg, hclose, (congrArg rvU (contactMapP_apply_of_ne_zero A g f N M hM a hg)).trans hrv⟩
  · rintro ⟨c, hc, hg, hclose, hrv⟩
    let Qx := polyEval (polyQ P M) x
    have hcd := (mem_negOneRootsScaled hd hk c).mp hc
    have hc₀ := scaledRoot_ne_zero hd hcd
    have hu : rvU u = rvU (cVF c) := (rvU_eq_cVF_iff hc₀).mpr hclose
    have hvu : Values.vfValueHom u = 1 := (congrArg Values.vrv hu).trans
      (DiamondIntegral.Section8.Milnor.complex_value ambient c hc₀)
    have hQ : rvU Qx = rvU (1 : VFU) := by
      apply (DiamondIntegral.Section6.rv_eq_iff_value_close one_ne_zero).mpr
      change Values.vfValueHom (1 : VFU) < Values.vfValueHom (Qx - 1)
      rw [map_one]
      exact polyQ_eval_sub_one_value hM (hf a)
    have hcVF : cVF k * (cVF c) ^ d = (-1 : VFU) := by
      let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
      change C k * (C c) ^ d = -1
      rw [← map_pow, ← map_mul, hcd, map_neg, map_one]
    have hB : rvU (cVF k * u ^ d * Qx) = rvU (-1 : VFU) := by
      change RVOperations.rvHom _ = RVOperations.rvHom _
      have hu' : RVOperations.rvHom u = RVOperations.rvHom (cVF c) := hu
      have hQ' : RVOperations.rvHom Qx = RVOperations.rvHom (1 : VFU) := hQ
      simpa only [map_mul, map_pow, hu', hQ', map_one, mul_one] using
        congrArg (fun y : VFU => RVOperations.rvHom y) hcVF
    have hpos := (DiamondIntegral.Section6.rv_eq_iff_value_close (neg_ne_zero.mpr one_ne_zero)).mp hB
    change Values.vfValueHom (-1 : VFU) < Values.vfValueHom (cVF k * u ^ d * Qx - (-1)) at hpos
    rw [SpecialTransformations.Section9.vfValue_neg, map_one, sub_neg_eq_add, add_comm] at hpos
    have hv : Values.vfValueHom (G * (1 + cVF k * u ^ d * Qx)) = Values.vfValueHom tElem :=
      congrArg Values.vrv hrv
    refine ⟨?_, hv ▸ (value_lt_mul_iff (pow_ne_zero _ hg)).mpr hpos, ?_⟩
    · rw [← ratio_pow_mul A g f N M a hg, map_mul]
      change Values.vfValueHom G = Values.vfValueHom (u ^ d) * Values.vfValueHom G
      rw [map_pow Values.vfValueHom u d, hvu, one_pow, one_mul]
    · rwa [contactMapP_apply_of_ne_zero A g f N M hM a hg] at hrv

private def polyCancelPiece (N M : ℕ+) (P : Polynomial ℂ) (c : ℂ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 (contactSet A g f ((N : ℚ) / M) c)))
    (vfMapToS (mapCToS0 ((contactMapP A g f N M P).restrict
      (contactSet_subset A g f ((N : ℚ) / M) c))))

private theorem mem_polyCancelPiece (N M : ℕ+) (P : Polynomial ℂ) (c : ℂ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (polyCancelPiece A g f N M P c).carrier ↔
      ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧
        1 < Values.vfValueHom ((ratioMap A g f ((N : ℚ) / M) a).val 0 - cVF c) ∧
        rvU ((contactMapP A g f N M P a).val 0) = rvU tElem := by
  constructor
  · rintro ⟨⟨_, a, rfl, hg, hclose⟩, rfl, hrv⟩
    exact ⟨a, rfl, hg, hclose, hrv⟩
  · rintro ⟨a, rfl, hg, hclose, hrv⟩
    exact ⟨⟨a.val, a, rfl, hg, hclose⟩, rfl, hrv⟩

private theorem mem_polyCancelSlice (N M : ℕ+) (P : Polynomial ℂ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (milnorSlice (mixedToS (cancelRegion A g f N M))
      ((vfMapToS (mapCToS0 (sumPolyMap g f N P))).restrict (cancelRegion_subset A g f N M))).carrier ↔
      ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) < Values.vfValueHom tElem ∧
        rvU ((sumPolyMap g f N P a).val 0) = rvU tElem := by
  constructor
  · rintro ⟨⟨_, a, rfl, heq, hlt⟩, rfl, hrv⟩
    exact ⟨a, rfl, heq, hlt, hrv⟩
  · rintro ⟨a, rfl, heq, hlt, hrv⟩
    exact ⟨⟨a.val, a, rfl, heq, hlt⟩, rfl, hrv⟩

/-- **The region `N v(g) = M v(f) < 1`** (proof of Proposition 9.1). If `v(f) > 0` on `A`, the part of
`𝒮_{g^N + P(f)}` on this region is `∑_{c_2 c^d = −1} C_{q,P}(c; N)`, with `q = N/M`,
`d = gcd(N, M)` and `c_2` the trailing coefficient of `P`. -/
theorem polyPart_cancelRegion (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) :
    polyPart A g f N P (cancelRegion A g f N M) (cancelRegion_subset A g f N M) =
      ∑ c ∈ negOneRootsScaled (Nat.gcd N M) P.trailingCoeff, contactClassP A g f N M P c := by
  let roots := negOneRootsScaled (Nat.gcd N M) P.trailingCoeff
  let D := vfSetObject (milnorSlice (mixedToS (cancelRegion A g f N M))
    ((vfMapToS (mapCToS0 (sumPolyMap g f N P))).restrict (cancelRegion_subset A g f N M)))
  let pieces (c : roots) := polyCancelPiece A g f N M P c.val
  have hd : 0 < Nat.gcd N M := Nat.gcd_pos_of_pos_left _ N.pos
  have hk := trailingCoeff_ne_zero hM
  have hdisj : ∀ c e : roots, c ≠ e → Disjoint (pieces c).carrier (pieces e).carrier := by
    intro c e hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a, rfl, _, ha, _⟩ := (mem_polyCancelPiece A g f N M P c.val x).mp hx
    obtain ⟨b, hb, _, hbClose, _⟩ := (mem_polyCancelPiece A g f N M P e.val a.val).mp hy
    have hab : b = a := Subtype.ext hb
    subst b
    have hc₀ := scaledRoot_ne_zero hd ((mem_negOneRootsScaled hd hk c.val).mp c.property)
    have he₀ := scaledRoot_ne_zero hd ((mem_negOneRootsScaled hd hk e.val).mp e.property)
    have hrv := ((rvU_eq_cVF_iff hc₀).mpr ha).symm.trans ((rvU_eq_cVF_iff he₀).mpr hbClose)
    have hclose := (rvU_eq_cVF_iff he₀).mp hrv
    let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
    change 1 < Values.vfValueHom (C c.val - C e.val) at hclose
    have hne' : c.val ≠ e.val := fun h => hne (Subtype.ext h)
    rw [← map_sub, DiamondIntegral.Section8.Milnor.complex_value ambient _ (sub_ne_zero.mpr hne')] at hclose
    exact (lt_irrefl 1) hclose
  have hcover : ∀ x, x ∈ D.domain.carrier ↔ ∃ c : roots, x ∈ (pieces c).carrier := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, rfl, heq, hlt, hrv⟩ := (mem_polyCancelSlice A g f N M P x).mp hx
      obtain ⟨c, hc, hg, hclose, hrv'⟩ := (cancelRegion_milnor_iff A g f hf N M hM a).mp ⟨heq, hlt, hrv⟩
      exact ⟨⟨c, hc⟩, (mem_polyCancelPiece A g f N M P c a.val).mpr ⟨a, rfl, hg, hclose, hrv'⟩⟩
    · rintro ⟨c, hx⟩
      obtain ⟨a, rfl, hg, hclose, hrv⟩ := (mem_polyCancelPiece A g f N M P c.val x).mp hx
      obtain ⟨heq, hlt, hrv'⟩ := (cancelRegion_milnor_iff A g f hf N M hM a).mpr
        ⟨c.val, c.property, hg, hclose, hrv⟩
      exact (mem_polyCancelSlice A g f N M P a.val).mpr ⟨a, rfl, heq, hlt, hrv'⟩
  change Vol (DiamondIntegral.Section5.nativeVFClass D) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition D pieces hdisj hcover, map_sum]
  change (∑ c : roots, contactClassP A g f N M P c.val) = _
  exact Finset.sum_coe_sort roots (fun c => contactClassP A g f N M P c)

end AllExponent.Section9
