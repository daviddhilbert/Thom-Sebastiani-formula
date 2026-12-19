import AllExponentSection6.Rescaling
import AllExponentSection6.StepIntegrals

/-! # Section 6: the two tails (Proposition 6.2)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` (in the paper the tube `𝒳` and the
functions `g`, `f`), positive integers `N`, `M` and `q = N/M`, the tails are the contributions to
`𝒮_{g^N + f^M}` of the regions `N v(g) < M v(f)` and `M v(f) < N v(g)` (`tailG`, `tailF`). The slice
functions `A_g`, `A_f`, `Ã_f`, the jumps `J_g`, `J_f` and the sets of walls `W_sl` are Section 5's,
for `A`, `g`, `f` regarded over `𝕊₀`.

* `tailG_eq_milnor`: on the first region the leading term of `g^N + f^M` is that of `g^N`, so
  `T_g = 𝒮_{g^N}([v(f) > 1/M]) = 𝒮_{g^N}([Z_f]) + 𝒮_{g^N}([v(f) ∈ (1/M, ∞)])`.
* `tailF_eq_milnor`: likewise `T_f = 𝒮_{f^M}([Z_g]) + 𝒮_{f^M}([v(g) ∈ (1/N, ∞)])`, and
  `tailF_eq_sub`: if `v(g) > 0` on `A`, `T_f = 𝒮_{f^M} − 𝒮_{f^M}([v(g) ∈ (0, 1/N]])`.
* `tailG_eq_stepIntegral`, `tailF_eq_stepIntegral`: with Lemma 6.1 and Proposition 5.1 (b),
  `T_g = 𝒮_{g^N}([Z_f]) + R_N ∫_{(q, ∞)} A_g dχ_b` and
  `T_f = 𝒮_{f^M} − R_M ∫_{(0, 1/q]} Ã_f dχ_b`.
* **Proposition 6.2**: (a) `T_g = 𝒮_{g^N}([Z_f]) + ∑_{w > q} R_N J_g(w)` (`proposition_6_2_a_g`) and
  `T_f = 𝒮_{f^M} − ∑_{w ≥ q} R_M J_f(w)` (`proposition_6_2_a_f`); (b) the attaching identities
  `𝒮_g = 𝒮_g([Z_f]) + ∑_w J_g(w)` (`proposition_6_2_b_g`) and `𝒮_f = 𝒮_f([Z_g]) + ∑_w J_f(w)`
  (`proposition_6_2_b_f`); `proposition_6_2_a`, `proposition_6_2_b`, `proposition_6_2` combine them.

The sums run over any set of walls `W` of Proposition 5.1 (`IsSliceWallSet`); the jumps vanish off
`W`, so they are the paper's sums over all `w`. On the paper's tube `𝒳` the functions `g` and `f`
vanish at `o`, so `v(g) > 0` and `v(f) > 0` on `𝒳` (with `v(0) = ∞`); these are the hypotheses
`hg`, `hf`, used where the paper uses them: for `T_f` (the region `v(g) ≤ 1/N` is `0 < v(g) ≤ 1/N`)
and for the attaching identities (the slices `f ≠ 0`, `g ≠ 0` are `v(f), v(g) ∈ (0, ∞)`). -/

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

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

private theorem milnorOp_eq_add_of_slice_union
    {D₀ D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    {h₀ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₁ : GammaGroundMap D₁ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₂ : GammaGroundMap D₂ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    (hcov : (milnorSlice D₀ h₀).carrier = (milnorSlice D₁ h₁).carrier ∪ (milnorSlice D₂ h₂).carrier)
    (hdis : Disjoint (milnorSlice D₁ h₁).carrier (milnorSlice D₂ h₂).carrier) :
    milnorOp D₀ h₀ = milnorOp D₁ h₁ + milnorOp D₂ h₂ := by
  let U := vfSetObject (milnorSlice D₀ h₀)
  let pieces : Fin 2 → _ := ![milnorSlice D₁ h₁, milnorSlice D₂ h₂]
  have hd : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have hc : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (milnorSlice D₀ h₀).carrier ↔ _
    rw [hcov, Fin.exists_fin_two]
    rfl
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hd hc, map_sum,
    Fin.sum_univ_two]
  rfl

private theorem mem_milnorSlice_restrict
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) (a : B) :
    a.val ∈ (milnorSlice D (h.restrict hDB)).carrier ↔
      a.val ∈ D.carrier ∧ Section2.rv 𝕌 ((h a).val 0) = Section2.rv 𝕌 tElem := by
  constructor
  · rintro ⟨d, hda, hrv⟩
    have he : (⟨d.val, hDB d.property⟩ : B) = a := Subtype.ext hda
    change Section2.rv 𝕌 ((h ⟨d.val, hDB d.property⟩).val 0) = Section2.rv 𝕌 tElem at hrv
    exact ⟨hda ▸ d.property, he ▸ hrv⟩
  · rintro ⟨ha, hrv⟩
    exact ⟨⟨a.val, ha⟩, rfl, hrv⟩

private theorem milnorSlice_restrict_carrier
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) :
    (milnorSlice D (h.restrict hDB)).carrier = (milnorSlice B h).carrier ∩ D.carrier := by
  ext x
  constructor
  · rintro ⟨d, rfl, hrv⟩
    exact ⟨⟨⟨d.val, hDB d.property⟩, rfl, hrv⟩, d.property⟩
  · rintro ⟨⟨a, rfl, hrv⟩, ha⟩
    exact (mem_milnorSlice_restrict h hDB a).mpr ⟨ha, hrv⟩

private theorem mem_zeroLocusC
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    {a : A} : a.val ∈ (zeroLocusC A φ).carrier ↔ (φ a).val 0 = 0 := by
  constructor
  · rintro ⟨b, hba, hb⟩
    have he : b = a := Subtype.ext hba
    exact he ▸ hb
  · intro ha
    exact ⟨a, rfl, ha⟩

private theorem mem_valueRestrictC
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (a : A) :
    a.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 φ) I hI).carrier ↔
      ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0) := by
  constructor
  · rintro ⟨b, hba, s, hs, he⟩
    have hb : (⟨b.val, b.property⟩ : A) = a := Subtype.ext hba
    exact ⟨s, hs, hb ▸ he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨⟨a.val, a.property⟩, rfl, s, hs, he⟩

private theorem zeroLocusC_disjoint_valueRestrict
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    Disjoint (zeroLocusC A φ).carrier (valueRestrict (setCToS0 A) (mapCToS0 φ) I hI).carrier := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl, ha⟩ hI_mem
  obtain ⟨s, _, he⟩ := (mem_valueRestrictC A φ I hI a).mp hI_mem
  exact (s 0).property (by rw [he, ha, map_zero, Values.infinity_eq_zero])

private theorem tailRatCast_pos (m : ℕ+) : 0 < (m : ℚ) :=
  Nat.cast_pos.mpr m.pos

private theorem tailRatVal_zero : ratVal 0 = 1 :=
  DiamondIntegral.Section8.Hm.qpow_zero' ambient

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private theorem milnorOpC_eq_zero_add_pos
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (hpos : ∀ a : A, 1 < Values.vfValueHom ((φ a).val 0)) :
    milnorOpC A h = milnorOpZero A h φ +
      milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoi 0)
        (isRationalPolyhedralSet_ratIoi _) := by
  let V := valueRestrict (setCToS0 A) (mapCToS0 φ) (ratIoi 0) (isRationalPolyhedralSet_ratIoi _)
  have hcov : A.carrier = (zeroLocusC A φ).carrier ∪ V.carrier := by
    ext x
    constructor
    · intro hx
      let a : A := ⟨x, hx⟩
      change a.val ∈ (zeroLocusC A φ).carrier ∨ a.val ∈ V.carrier
      rw [mem_zeroLocusC A φ, mem_valueRestrictC A φ (ratIoi 0) _ a]
      by_cases ha : (φ a).val 0 = 0
      · exact Or.inl ha
      · right
        let γ : GammaU := ⟨Values.vfValueHom ((φ a).val 0), vfValueHom_ne_infinity ha⟩
        refine ⟨fun _ => γ, ?_, rfl⟩
        change ratVal 0 < γ
        rw [tailRatVal_zero]
        exact hpos a
    · rintro (hz | hv)
      · exact zeroLocusC_subset A φ hz
      · exact valueRestrict_subset (setCToS0 A) (mapCToS0 φ) (ratIoi 0) _ hv
  unfold milnorOpC milnorOpZero milnorOnValues
  refine milnorOp_eq_add_of_slice_union ?_ ?_
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier, ← Set.inter_union_distrib_left]
    change _ = (milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h))).carrier ∩
      ((zeroLocusC A φ).carrier ∪ V.carrier)
    rw [← hcov]
    exact (Set.inter_eq_left.mpr (by rintro _ ⟨a, rfl, _⟩; exact a.property)).symm
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact (zeroLocusC_disjoint_valueRestrict A φ (ratIoi 0) (isRationalPolyhedralSet_ratIoi _)).mono
      Set.inter_subset_right Set.inter_subset_right

private theorem milnorOnValues_split_pos
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (q : ℚ) (hq : 0 ≤ q) :
    milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoi 0)
        (isRationalPolyhedralSet_ratIoi _) =
      milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoc 0 q)
        (isRationalPolyhedralSet_ratIoc _ _) +
      milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoi q)
        (isRationalPolyhedralSet_ratIoi _) := by
  let V := valueRestrict (setCToS0 A) (mapCToS0 φ)
  have hq' : ratVal 0 ≤ ratVal q := (DiamondIntegral.Section8.Hm.qpow_le_iff ambient).2 hq
  have hcov : (V (ratIoi 0) (isRationalPolyhedralSet_ratIoi _)).carrier =
      (V (ratIoc 0 q) (isRationalPolyhedralSet_ratIoc _ _)).carrier ∪
        (V (ratIoi q) (isRationalPolyhedralSet_ratIoi _)).carrier := by
    ext x
    constructor
    · rintro ⟨a, rfl, s, hs, he⟩
      rcases le_or_gt (s 0) (ratVal q) with hle | hlt
      · exact Or.inl ⟨a, rfl, s, ⟨hs, hle⟩, he⟩
      · exact Or.inr ⟨a, rfl, s, hlt, he⟩
    · rintro (⟨a, rfl, s, hs, he⟩ | ⟨a, rfl, s, hs, he⟩)
      · exact ⟨a, rfl, s, hs.1, he⟩
      · exact ⟨a, rfl, s, hq'.trans_lt hs, he⟩
  have hdis : Disjoint (V (ratIoc 0 q) (isRationalPolyhedralSet_ratIoc _ _)).carrier
      (V (ratIoi q) (isRationalPolyhedralSet_ratIoi _)).carrier := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, s, hs, he⟩ ht
    obtain ⟨t, ht, ht'⟩ := (mem_valueRestrictC A φ (ratIoi q) _ ⟨a.val, a.property⟩).mp ht
    have hst : s 0 = t 0 := Subtype.ext (he.trans ht'.symm)
    exact (not_lt_of_ge hs.2) (hst.symm ▸ ht)
  unfold milnorOnValues
  refine milnorOp_eq_add_of_slice_union ?_ ?_
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier, milnorSlice_restrict_carrier,
      ← Set.inter_union_distrib_left]
    apply congrArg ((milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h))).carrier ∩ ·)
    exact hcov
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact hdis.mono Set.inter_subset_right Set.inter_subset_right

/-! ## The tails as Milnor fibers of `g^N` and `f^M` -/

private theorem rv_add_eq_left_of_value_lt {x y : VFU}
    (hxy : Values.vfValueHom x < Values.vfValueHom y) :
    Section2.rv 𝕌 (x + y) = Section2.rv 𝕌 x := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, map_zero, ← Values.infinity_eq_zero] at hxy
    exact (not_le_of_gt hxy) (Values.le_infinity _)
  apply Subtype.ext
  apply (CanonicalRV.encoded_eq_iff_close (x + y).property x.property
    (fun h => hx (Subtype.ext h))).mpr
  change ¬ VFValued.predV x (x + y - x)
  rw [add_sub_cancel_left, Values.vf_pred_iff_gamma_le]
  exact not_le_of_gt hxy

open DiamondIntegral.Section8.GammaCells in
private theorem ratVal_pow (q : ℚ) (b : ℕ) :
    ratVal q ^ b = ratVal ((b : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem pow_value_gt_t_iff (b : ℕ+) (y : VFU) :
    Values.vfValueHom tElem < Values.vfValueHom (y ^ (b : ℕ)) ↔
      y = 0 ∨ ∃ s ∈ ratIoi (b : ℚ)⁻¹, (s 0).val = Values.vfValueHom y := by
  by_cases hy : y = 0
  · subst y
    rw [zero_pow b.ne_zero, map_zero, ← Values.infinity_eq_zero]
    exact iff_of_true (lt_of_le_of_ne (Values.le_infinity _) tVal.property) (Or.inl rfl)
  · let γ : GammaU := ⟨Values.vfValueHom y, vfValueHom_ne_infinity hy⟩
    have hb : (b : ℚ) ≠ 0 := (tailRatCast_pos b).ne'
    have hrpow : ratVal (b : ℚ)⁻¹ ^ (b : ℕ) = tVal := by
      rw [ratVal_pow, mul_inv_cancel₀ hb, ratVal_one]
    have hpow : (γ ^ (b : ℕ)).val = Values.vfValueHom (y ^ (b : ℕ)) :=
      (map_pow Values.gammaValHom γ (b : ℕ)).trans (map_pow Values.vfValueHom y (b : ℕ)).symm
    change tVal.val < Values.vfValueHom (y ^ (b : ℕ)) ↔ _
    rw [← hpow, ← hrpow]
    change ratVal (b : ℚ)⁻¹ ^ (b : ℕ) < γ ^ (b : ℕ) ↔ _
    rw [(pow_left_strictMono (M := GammaU) b.ne_zero).lt_iff_lt, or_iff_right hy]
    constructor
    · intro h
      exact ⟨fun _ => γ, h, rfl⟩
    · rintro ⟨s, hs, hval⟩
      exact (show s 0 = γ from Subtype.ext hval) ▸ hs

private theorem tail_point_iff (x y : VFU) (b : ℕ+) :
    (Values.vfValueHom x < Values.vfValueHom (y ^ (b : ℕ)) ∧
      Section2.rv 𝕌 (x + y ^ (b : ℕ)) = Section2.rv 𝕌 tElem) ↔
      (y = 0 ∨ ∃ s ∈ ratIoi (b : ℚ)⁻¹, (s 0).val = Values.vfValueHom y) ∧
        Section2.rv 𝕌 x = Section2.rv 𝕌 tElem := by
  rw [← pow_value_gt_t_iff]
  constructor
  · rintro ⟨hlt, hs⟩
    have hr := (rv_add_eq_left_of_value_lt hlt).symm.trans hs
    have hv : Values.vfValueHom x = Values.vfValueHom tElem := congrArg Values.vrv hr
    exact ⟨hv ▸ hlt, hr⟩
  · rintro ⟨hlt, hr⟩
    have hv : Values.vfValueHom x = Values.vfValueHom tElem := congrArg Values.vrv hr
    have hlt' : Values.vfValueHom x < Values.vfValueHom (y ^ (b : ℕ)) := hv.symm ▸ hlt
    exact ⟨hlt', (rv_add_eq_left_of_value_lt hlt').trans hr⟩

private theorem milnorOp_regionLt_eq_add (a b : ℕ+)
    (k : GammaGroundMap (setCToS0 A)
      (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hk : ∀ p : A, (k ⟨p.val, p.property⟩).val 0 = (g p).val 0 ^ (a : ℕ) + (f p).val 0 ^ (b : ℕ)) :
    milnorOp (mixedToS (setCToS0 (regionLt A g f a b)))
        ((vfMapToS k).restrict (regionLt_subset A g f a b)) =
      milnorOpZero A (powMap g a) f +
        milnorOnValues (setCToS0 A) (mapCToS0 (powMap g a)) (mapCToS0 f) (ratIoi (b : ℚ)⁻¹)
          (isRationalPolyhedralSet_ratIoi _) := by
  unfold milnorOpZero milnorOnValues
  apply milnorOp_eq_add_of_slice_union
  · ext x
    by_cases hx : x ∈ A.carrier
    · let p : A := ⟨x, hx⟩
      let pS : mixedToS (setCToS0 A) := ⟨x, hx⟩
      have hreg : p.val ∈ (regionLt A g f a b).carrier ↔
          Values.vfValueHom ((g p).val 0 ^ (a : ℕ)) < Values.vfValueHom ((f p).val 0 ^ (b : ℕ)) := by
        constructor
        · rintro ⟨p', hp, h⟩
          have he : p' = p := Subtype.ext hp
          simpa only [he] using h
        · intro h
          exact ⟨p, rfl, h⟩
      change pS.val ∈ _ ↔ pS.val ∈ _
      simp only [Set.mem_union, mem_milnorSlice_restrict _ _ pS]
      change (p.val ∈ (regionLt A g f a b).carrier ∧
          Section2.rv 𝕌 ((k ⟨p.val, p.property⟩).val 0) = Section2.rv 𝕌 tElem) ↔
        (p.val ∈ (zeroLocusC A f).carrier ∧
          Section2.rv 𝕌 ((g p).val 0 ^ (a : ℕ)) = Section2.rv 𝕌 tElem) ∨
        (p.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 f) (ratIoi (b : ℚ)⁻¹)
          (isRationalPolyhedralSet_ratIoi _)).carrier ∧
          Section2.rv 𝕌 ((g p).val 0 ^ (a : ℕ)) = Section2.rv 𝕌 tElem)
      rw [hreg, hk p, mem_zeroLocusC A f, mem_valueRestrictC A f _ _ p, tail_point_iff, or_and_right]
    · rw [Set.mem_union]
      refine iff_of_false ?_ ?_
      · rintro ⟨z, hz, _⟩
        exact hx (hz ▸ regionLt_subset A g f a b z.property)
      · rintro (⟨z, hz, _⟩ | ⟨z, hz, _⟩)
        · exact hx (hz ▸ zeroLocusC_subset A f z.property)
        · exact hx (hz ▸ valueRestrict_subset _ _ _ (isRationalPolyhedralSet_ratIoi _) z.property)
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact (zeroLocusC_disjoint_valueRestrict A f _ (isRationalPolyhedralSet_ratIoi (b : ℚ)⁻¹)).mono
      Set.inter_subset_right Set.inter_subset_right

/-- On the region `N v(g) < M v(f)` the leading term of `g^N + f^M` is that of `g^N`, so
`T_g = 𝒮_{g^N}([v(f) > 1/M])`, where `v(f) = ∞` is allowed; separating the exact zero set,
`T_g = 𝒮_{g^N}([Z_f]) + 𝒮_{g^N}([v(f) ∈ (1/M, ∞)])`. -/
theorem tailG_eq_milnor (N M : ℕ+) :
    tailG A g f N M = milnorOpZero A (powMap g N) f +
      milnorOnValues (setCToS0 A) (mapCToS0 (powMap g N)) (mapCToS0 f) (ratIoi (M : ℚ)⁻¹)
        (isRationalPolyhedralSet_ratIoi _) := by
  exact milnorOp_regionLt_eq_add A g f N M (sumPowMap g f N M) (fun _ => rfl)

/-- On the region `M v(f) < N v(g)` the leading term of `g^N + f^M` is that of `f^M`, so
`T_f = 𝒮_{f^M}([v(g) > 1/N]) = 𝒮_{f^M}([Z_g]) + 𝒮_{f^M}([v(g) ∈ (1/N, ∞)])`. -/
theorem tailF_eq_milnor (N M : ℕ+) :
    tailF A g f N M = milnorOpZero A (powMap f M) g +
      milnorOnValues (setCToS0 A) (mapCToS0 (powMap f M)) (mapCToS0 g) (ratIoi (N : ℚ)⁻¹)
        (isRationalPolyhedralSet_ratIoi _) := by
  refine milnorOp_regionLt_eq_add A f g M N (sumPowMap g f N M) ?_
  intro p
  change (g p).val 0 ^ (N : ℕ) + (f p).val 0 ^ (M : ℕ) = _
  exact add_comm _ _

/-- If `v(g) > 0` on `A` (with `v(0) = ∞`), then `T_f` is `𝒮_{f^M}` minus the contribution of
`0 < v(g) ≤ 1/N`. -/
theorem tailF_eq_sub (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (N M : ℕ+) :
    tailF A g f N M = milnorOpC A (powMap f M) -
      milnorOnValues (setCToS0 A) (mapCToS0 (powMap f M)) (mapCToS0 g) (ratIoc 0 (N : ℚ)⁻¹)
        (isRationalPolyhedralSet_ratIoc _ _) := by
  rw [tailF_eq_milnor, milnorOpC_eq_zero_add_pos A (powMap f M) g hg,
    milnorOnValues_split_pos A (powMap f M) g _ (inv_nonneg.mpr (tailRatCast_pos N).le)]
  abel

/-! ## The tails as integrals of the slice functions -/

private theorem milnorOnValues_congr
    {D : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {h φ : GammaGroundMap D
      (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))}
    {I J : Set (Fin 1 → GammaU)} {hI : IsRationalPolyhedralSet I}
    (hJ : IsRationalPolyhedralSet J) (hIJ : I = J) :
    milnorOnValues D h φ I hI = milnorOnValues D h φ J hJ := by
  subst J
  rfl

private theorem ratIoi_pos {q : ℚ} (hq : 0 ≤ q) : ∀ s ∈ ratIoi q, 1 < s 0 := by
  intro s hs
  have h : ratVal 0 ≤ ratVal q := (DiamondIntegral.Section8.Hm.qpow_le_iff ambient).2 hq
  rw [tailRatVal_zero] at h
  exact h.trans_lt hs

/-- `T_g = 𝒮_{g^N}([Z_f]) + R_N ∫_{(q, ∞)} A_g(s) dχ_b(s)`, by Lemma 6.1 with `m = N` and
Proposition 5.1 (b), for every finite `W ⊆ ℚ⁺` off which `A_g` is constant. -/
theorem tailG_eq_stepIntegral (N M : ℕ+) {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (sliceG (setCToS0 A) (mapCToS0 g) (mapCToS0 f))) :
    tailG A g f N M = milnorOpZero A (powMap g N) f +
      Rm N (stepIntegral W (sliceG (setCToS0 A) (mapCToS0 g) (mapCToS0 f))
        (ratIoi ((N : ℚ) / M))) := by
  have hscale : scaleSet N (ratIoi (M : ℚ)⁻¹) = ratIoi ((N : ℚ) / M) := by
    rw [scaleSet_ratIoi, div_eq_mul_inv]
  have hpos := ratIoi_pos (div_nonneg (tailRatCast_pos N).le (tailRatCast_pos M).le)
  have hint := (proposition_5_1_b (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W hW).1 hconst
    (ratIoi ((N : ℚ) / M)) (isRationalPolyhedralSet_ratIoi _) hpos
  rw [tailG_eq_milnor, lemma_6_1_one,
    milnorOnValues_congr (isRationalPolyhedralSet_ratIoi _) hscale, hint]

/-- If `v(g) > 0` on `A`, then `T_f = 𝒮_{f^M} − R_M ∫_{(0, 1/q]} Ã_f(t') dχ_b(t')`, by Lemma 6.1
with `m = M` and Proposition 5.1 (b), for every finite `W ⊆ ℚ⁺` off which `A_f` is constant (so
that `Ã_f` is constant off `W⁻¹ = {1/w : w ∈ W}`). -/
theorem tailF_eq_stepIntegral (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (N M : ℕ+)
    {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (sliceF (setCToS0 A) (mapCToS0 g) (mapCToS0 f))) :
    tailF A g f N M = milnorOpC A (powMap f M) -
      Rm M (stepIntegral (W.image (·⁻¹)) (sliceFTilde (setCToS0 A) (mapCToS0 g) (mapCToS0 f))
        (ratIoc 0 ((M : ℚ) / N))) := by
  have hscale : scaleSet M (ratIoc 0 (N : ℚ)⁻¹) = ratIoc 0 ((M : ℚ) / N) := by
    rw [scaleSet_ratIoc, mul_zero, div_eq_mul_inv]
  have hpos : ∀ s ∈ ratIoc 0 ((M : ℚ) / N), 1 < s 0 := by
    intro s hs
    change ratVal 0 < s 0 ∧ s 0 ≤ ratVal ((M : ℚ) / N) at hs
    simpa only [tailRatVal_zero] using hs.1
  have hint := (proposition_5_1_b (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W hW).2 hconst
    (ratIoc 0 ((M : ℚ) / N)) (isRationalPolyhedralSet_ratIoc _ _) hpos
  rw [tailF_eq_sub A g f hg, lemma_6_1_one,
    milnorOnValues_congr (isRationalPolyhedralSet_ratIoc _ _) hscale, hint]

/-! ## Proposition 6.2 -/

private theorem inverseWalls_pos {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) :
    ∀ t ∈ W.image (·⁻¹), 0 < t := by
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
  exact inv_pos.mpr (hW w hw)

private theorem constantOffInverseWalls {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) :
    ConstantOffWalls (W.image (·⁻¹)) (fun t => F t⁻¹) := by
  intro t t' ht ht' htW ht'W hside
  have ht_inv : t⁻¹ ∉ W := fun h => htW (by simpa using Finset.mem_image_of_mem (·⁻¹) h)
  have ht'_inv : t'⁻¹ ∉ W := fun h => ht'W (by simpa using Finset.mem_image_of_mem (·⁻¹) h)
  refine hF t⁻¹ t'⁻¹ (inv_pos.mpr ht) (inv_pos.mpr ht') ht_inv ht'_inv fun w hw => ?_
  have hwinv : w⁻¹ ∈ W.image (·⁻¹) := Finset.mem_image_of_mem (·⁻¹) hw
  have hne : t ≠ w⁻¹ := fun h => htW (h ▸ hwinv)
  have hne' : t' ≠ w⁻¹ := fun h => ht'W (h ▸ hwinv)
  have hlt : t < w⁻¹ ↔ t' < w⁻¹ := hside w⁻¹ hwinv
  rw [inv_lt_comm₀ ht (hW w hw), inv_lt_comm₀ ht' (hW w hw)]
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mpr (not_lt.mpr h.le))) hne'.symm
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mp (not_lt.mpr h.le))) hne.symm

private theorem sum_inverseWallJumps {W S : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) (hS : S ⊆ W)
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) :
    ∑ t ∈ S.image (·⁻¹), (F t⁻¹ - leftLimit (fun t => F t⁻¹) t) =
      ∑ w ∈ S, (F w - rightLimit F w) := by
  rw [Finset.sum_image inv_injective.injOn]
  exact Finset.sum_congr rfl fun w hw => by
    rw [inv_inv, leftLimit_comp_inv hW hF (hW w (hS hw))]

/-- **Proposition 6.2 (a), first tail.** For positive integers `N`, `M`, `q = N/M`, and every set of
walls `W = W_sl` of Proposition 5.1,

  `T_g = 𝒮_{g^N}([Z_f]) + ∑_{w > q} R_N J_g(w)`. -/
theorem proposition_6_2_a_g (N M : ℕ+) {W : Finset ℚ}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    tailG A g f N M = milnorOpZero A (powMap g N) f +
      ∑ w ∈ W.filter (fun w => (N : ℚ) / M < w),
        Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) := by
  rw [tailG_eq_stepIntegral A g f N M hW.1 hW.2.1,
    stepIntegral_ratIoi hW.1 hW.2.1 (div_nonneg (tailRatCast_pos N).le (tailRatCast_pos M).le),
    map_sum]
  rfl

/-- **Proposition 6.2 (a), second tail.** For positive integers `N`, `M`, `q = N/M`, `v(g) > 0` on
`A`, and every set of walls `W = W_sl` of Proposition 5.1,

  `T_f = 𝒮_{f^M} − ∑_{w ≥ q} R_M J_f(w)`. -/
theorem proposition_6_2_a_f (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (N M : ℕ+)
    {W : Finset ℚ} (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    tailF A g f N M = milnorOpC A (powMap f M) -
      ∑ w ∈ W.filter (fun w => (N : ℚ) / M ≤ w),
        Rm M (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) := by
  have hfun := funext (sliceFTilde_eq_sliceF_inv (setCToS0 A) (mapCToS0 g) (mapCToS0 f))
  have hq := div_pos (tailRatCast_pos M) (tailRatCast_pos N)
  have hfilter : W.filter (fun w => w⁻¹ ≤ (M : ℚ) / N) =
      W.filter (fun w => (N : ℚ) / M ≤ w) := by
    ext w
    simp only [Finset.mem_filter]
    exact and_congr_right fun hw => by
      rw [inv_le_comm₀ (hW.1 w hw) hq]
      simp [div_eq_mul_inv, mul_comm]
  rw [tailF_eq_stepIntegral A g f hg N M hW.1 hW.2.2, hfun,
    stepIntegral_ratIoc (inverseWalls_pos hW.1) (constantOffInverseWalls hW.1 hW.2.2) hq,
    Finset.filter_image, hfilter,
    sum_inverseWallJumps hW.1 (Finset.filter_subset _ _) hW.2.2, map_sum]
  rfl

/-- **Proposition 6.2 (a) (the two tails).** Suppose that

* (i) `N`, `M` are positive integers and `q = N/M`,
* (ii) `T_g` and `T_f` are the contributions to `𝒮_{g^N + f^M}` of the regions `N v(g) < M v(f)`
  and `M v(f) < N v(g)` (`tailG`, `tailF`),
* (iii) `v(g) > 0` on `A` (as on the tube `𝒳`), and `W = W_sl` is a set of walls of
  Proposition 5.1.

Then

* `T_g = 𝒮_{g^N}([Z_f]) + ∑_{w > q} R_N J_g(w)`,
* `T_f = 𝒮_{f^M} − ∑_{w ≥ q} R_M J_f(w)`. -/
theorem proposition_6_2_a (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (N M : ℕ+)
    {W : Finset ℚ} (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    tailG A g f N M = milnorOpZero A (powMap g N) f +
        ∑ w ∈ W.filter (fun w => (N : ℚ) / M < w),
          Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) ∧
      tailF A g f N M = milnorOpC A (powMap f M) -
        ∑ w ∈ W.filter (fun w => (N : ℚ) / M ≤ w),
          Rm M (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) := by
  exact ⟨proposition_6_2_a_g A g f N M hW, proposition_6_2_a_f A g f hg N M hW⟩

/-- **Proposition 6.2 (b), first attaching identity.** If `v(f) > 0` on `A`, then for every set of
walls `W = W_sl` of Proposition 5.1,

  `𝒮_g = 𝒮_g([Z_f]) + ∑_w J_g(w)`. -/
theorem proposition_6_2_b_g (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0)) {W : Finset ℚ}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    milnorOpC A g = milnorOpZero A g f + ∑ w ∈ W, jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w := by
  rw [milnorOpC_eq_zero_add_pos A g f hf,
    (proposition_5_1_b (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W hW.1).1 hW.2.1
      (ratIoi 0) (isRationalPolyhedralSet_ratIoi _) (ratIoi_pos (le_refl 0)),
    stepIntegral_ratIoi hW.1 hW.2.1 (le_refl 0), Finset.filter_true_of_mem hW.1]
  rfl

/-- **Proposition 6.2 (b), second attaching identity.** If `v(g) > 0` on `A`, then for every set of
walls `W = W_sl` of Proposition 5.1,

  `𝒮_f = 𝒮_f([Z_g]) + ∑_w J_f(w)`. -/
theorem proposition_6_2_b_f (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) {W : Finset ℚ}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    milnorOpC A f = milnorOpZero A f g + ∑ w ∈ W, jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w := by
  have hfun := funext (sliceFTilde_eq_sliceF_inv (setCToS0 A) (mapCToS0 g) (mapCToS0 f))
  rw [milnorOpC_eq_zero_add_pos A f g hg,
    (proposition_5_1_b (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W hW.1).2 hW.2.2
      (ratIoi 0) (isRationalPolyhedralSet_ratIoi _) (ratIoi_pos (le_refl 0)), hfun,
    stepIntegral_ratIoi (inverseWalls_pos hW.1) (constantOffInverseWalls hW.1 hW.2.2) (le_refl 0),
    Finset.filter_true_of_mem (inverseWalls_pos hW.1), sum_inverseWallJumps hW.1 subset_rfl hW.2.2]
  rfl

/-- **Proposition 6.2 (b) (the attaching identities).** If `v(g) > 0` and `v(f) > 0` on `A` (as on
the tube `𝒳`), then for every set of walls `W = W_sl` of Proposition 5.1,

* `𝒮_g = 𝒮_g([Z_f]) + ∑_w J_g(w)`,
* `𝒮_f = 𝒮_f([Z_g]) + ∑_w J_f(w)`. -/
theorem proposition_6_2_b (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0)) {W : Finset ℚ}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    milnorOpC A g = milnorOpZero A g f + ∑ w ∈ W, jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w ∧
      milnorOpC A f = milnorOpZero A f g +
        ∑ w ∈ W, jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w := by
  exact ⟨proposition_6_2_b_g A g f hf hW, proposition_6_2_b_f A g f hg hW⟩

/-- **Proposition 6.2 (the two tails).** Suppose that

* (i) `N`, `M` are positive integers and `q = N/M`,
* (ii) `T_g` and `T_f` are the contributions to `𝒮_{g^N + f^M}` of the regions `N v(g) < M v(f)`
  and `M v(f) < N v(g)` (`tailG`, `tailF`),
* (iii) `v(g) > 0` and `v(f) > 0` on `A` (as on the tube `𝒳`), and `W = W_sl` is a set of walls of
  Proposition 5.1.

Then

* (a) the two tails are `T_g = 𝒮_{g^N}([Z_f]) + ∑_{w > q} R_N J_g(w)` and
  `T_f = 𝒮_{f^M} − ∑_{w ≥ q} R_M J_f(w)`;
* (b) the attaching identities hold: `𝒮_g = 𝒮_g([Z_f]) + ∑_w J_g(w)` and
  `𝒮_f = 𝒮_f([Z_g]) + ∑_w J_f(w)`. -/
theorem proposition_6_2 (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (hf : ∀ x : A, 1 < Values.vfValueHom ((f x).val 0)) (N M : ℕ+) {W : Finset ℚ}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    (tailG A g f N M = milnorOpZero A (powMap g N) f +
        ∑ w ∈ W.filter (fun w => (N : ℚ) / M < w),
          Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) ∧
      tailF A g f N M = milnorOpC A (powMap f M) -
        ∑ w ∈ W.filter (fun w => (N : ℚ) / M ≤ w),
          Rm M (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w)) ∧
    (milnorOpC A g = milnorOpZero A g f + ∑ w ∈ W, jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w ∧
      milnorOpC A f = milnorOpZero A f g +
        ∑ w ∈ W, jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) := by
  exact ⟨proposition_6_2_a A g f hg N M hW, proposition_6_2_b A g f hg hf hW⟩

end AllExponent.Section6
