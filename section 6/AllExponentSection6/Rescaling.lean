import AllExponentSection6.Basic

/-! # Section 6: rescaling (Lemma 6.1)

**Lemma 6.1.** Let `h : D₀ → VF` be definable over `ℂ`, where `D₀ ⊆ VF^n` is definable over `ℂ` (in
the paper `D₀ ⊆ 𝒳` and `h` is defined on the tube `𝒳`), let `φ = (φ_1, …, φ_s) : D₀ → VF^s` be
definable over `ℂ`, let `I ⊆ Γ^s` be a rational polyhedral set and `m ∈ ℤ⁺`. Then

  `𝒮_{h^m}([D₀ ∩ {v(φ) ∈ I}]) = R_m 𝒮_h([D₀ ∩ {v(φ) ∈ mI}])`.

The paper asks the `φ_i` to have no zeros on `D₀`. The condition `v(φ) ∈ I ⊆ Γ^s` excludes the
points where some `φ_i` vanishes on both sides, so the hypothesis is not needed.

* `lemma_6_1`: the lemma.
* `lemma_6_1_one`: the case `s = 1`, written with Section 5's `milnorOnValues` (the form used in
  the proof of Proposition 6.2).

The proof is the paper's: Lemma 3.2 over `ℂ` (`lemma_3_2_C`) applied to `D₀ ∩ {h ≠ 0}` with the
leading-term map `(rv ∘ h, rv ∘ φ)`, Lemma 3.3 over `ℂ` on the resulting `RV`-data (the value sets
are cones, since no rational values occur), Corollary 4.3 on each piece for `h` and for `h^m`, the
scaling `E ↦ m⁻¹ E` of value sets (which preserves `χ_b`), and the equivariant isomorphism
`R_m(X_{h,e}) ≅ X_{h^m, me}`, `[η, (z, c)] ↦ (z, η c)`; `R_m` is additive (`Rm`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section6

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ## Elementary helpers -/

private theorem monomial_zero {G : Type*} [CommGroup G] {k : ℕ} (s : Fin k → G) :
    monomial s 0 = 1 := by
  simp [monomial]

private theorem monomial_smul {G : Type*} [CommGroup G] {k : ℕ} (u : Fin k → G)
    (c : ℤ) (a : Fin k → ℤ) :
    monomial u (c • a) = monomial u a ^ c := by
  rw [monomial, monomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem monomial_map {G H : Type*} [CommGroup G] [CommGroup H] {k : ℕ}
    (f : G →* H) (x : Fin k → G) (a : Fin k → ℤ) :
    f (monomial x a) = monomial (fun i => f (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem monomial_value {k : ℕ} (x : Fin k → RVU) (a : Fin k → ℤ) :
    vrv (monomial x a) = monomial (fun i => vrv (x i)) a :=
  monomial_map vrv x a

private theorem rv_pow (x : VFU) (k : ℕ) :
    Section2.rv 𝕌 (x ^ k) = (Section2.rv 𝕌 x) ^ k :=
  map_pow RVOperations.rvHom x k

private theorem rvScalarT_one : rvScalarT 1 = Section2.rv 𝕌 tElem := by
  simp only [rvScalarT, cVF, map_one, one_mul]

private theorem rv_tElem_ne_zero : Section2.rv 𝕌 tElem ≠ 0 := by
  intro hz
  have hval : (Section2.rv 𝕌 tElem).val = iRVZero :=
    (congrArg Subtype.val hz).trans RVOperations.zero_val
  have hv : Values.vrv (Section2.rv 𝕌 tElem) = (ratVal 1).val := by
    change Values.vfValueHom tElem = (ratVal 1).val
    rw [Milnor.value_tN ambient, ratVal_one]
  exact (ratVal 1).property (hv.symm.trans ((Values.vrv_eq_infinity_iff _).mpr hval))

private theorem ratVal_one_ne_one : ratVal 1 ≠ 1 := by
  rw [ratVal_one]
  exact ne_of_gt (PuiseuxValues.one_lt_uniformizerValue ambient)

private theorem gamma_zpow_injective {c : ℤ} (hc : c ≠ 0) {a b : GammaU}
    (h : a ^ c = b ^ c) : a = b := by
  apply GammaCells.ι_injective
  have hι := congrArg GammaCells.ι h
  rw [GammaCells.ι_zpow, GammaCells.ι_zpow] at hι
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hι
  exact smul_right_injective _ hcQ hι

private theorem gamma_pow_injective {m : ℕ+} {a b : GammaU}
    (h : a ^ (m : ℕ) = b ^ (m : ℕ)) : a = b :=
  gamma_zpow_injective (c := (m : ℤ)) (by exact_mod_cast m.ne_zero)
    (by simpa only [zpow_natCast] using h)

private theorem gamma_pow_eq_one_iff {m : ℕ+} {a : GammaU} :
    a ^ (m : ℕ) = 1 ↔ a = 1 :=
  ⟨fun h => gamma_pow_injective (by simpa only [one_pow] using h),
    fun h => by rw [h, one_pow]⟩

private theorem one_lt_gamma_pow_of_one_lt {k : ℕ} (hk : 0 < k) {a : GammaU} (ha : 1 < a) :
    1 < a ^ k := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => simpa using ha
    | succ k' =>
      rw [pow_succ]
      have h1 : 1 < a ^ (k' + 1) := ih (Nat.succ_pos k')
      have hle : a ^ (k' + 1) ≤ a ^ (k' + 1) * a := by
        simpa only [mul_one] using mul_le_mul_right ha.le (a ^ (k' + 1))
      exact lt_of_lt_of_le h1 hle

private theorem gamma_pow_lt_one_of_lt_one {k : ℕ} (hk : 0 < k) {a : GammaU} (ha : a < 1) :
    a ^ k < 1 := by
  have ha' : 1 < a⁻¹ := one_lt_inv'.mpr ha
  have hpow : 1 < (a⁻¹) ^ k := one_lt_gamma_pow_of_one_lt hk ha'
  rw [inv_pow] at hpow
  simpa using hpow

private theorem one_lt_gamma_pow_iff {m : ℕ+} {a : GammaU} :
    1 < a ^ (m : ℕ) ↔ 1 < a := by
  constructor
  · intro h
    rcases lt_trichotomy a 1 with hlt | rfl | hgt
    · exact absurd (lt_trans h (gamma_pow_lt_one_of_lt_one m.pos hlt)) (lt_irrefl _)
    · simp at h
    · exact hgt
  · exact one_lt_gamma_pow_of_one_lt m.pos

private def scaleVec {k : ℕ} (m : ℕ+) (s : Fin k → GammaU) : Fin k → GammaU :=
  fun i => s i ^ (m : ℕ)

private theorem scaleVec_injective {k : ℕ} (m : ℕ+) :
    Function.Injective (scaleVec (k := k) m) := by
  intro s₁ s₂ h
  funext i
  exact gamma_pow_injective (congrFun h i)

private theorem scaleVec_surjective {k : ℕ} (m : ℕ+) :
    Function.Surjective (scaleVec (k := k) m) := by
  intro s
  choose s' hs' using fun i => Values.gamma_pow_surjective (M := 𝕌) (m : ℕ) m.ne_zero (s i)
  exact ⟨s', funext hs'⟩

private theorem monomial_scaleVec {k : ℕ} (m : ℕ+) (s : Fin k → GammaU) (a : Fin k → ℤ) :
    monomial (scaleVec m s) a = monomial s ((m : ℤ) • a) := by
  rw [monomial_smul, zpow_natCast]
  simp only [monomial, scaleVec, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

private theorem exists_primitive_factor {k : ℕ} (a : Fin k → ℤ) (ha : a ≠ 0) :
    ∃ (e : ℕ+) (a₀ : Fin k → ℤ), a = (e : ℤ) • a₀ ∧ IsPrimitiveVector a₀ := by
  let d : ℕ := Finset.univ.gcd (fun i : Fin k => (a i).natAbs)
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply ha
    funext i
    have hdiv : (a i).natAbs = 0 := by
      have h : d ∣ (a i).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs)
      rw [hd0] at h
      exact zero_dvd_iff.mp h
    exact Int.natAbs_eq_zero.mp hdiv
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  let e : ℕ+ := ⟨d, hd_pos⟩
  let a₀ : Fin k → ℤ := fun i => a i / (d : ℤ)
  refine ⟨e, a₀, ?_, ?_⟩
  · funext i
    change a i = (d : ℤ) * (a i / (d : ℤ))
    have hdvd : (d : ℤ) ∣ a i :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs))
    exact (Int.mul_ediv_cancel' hdvd).symm
  · intro N b hb
    have hdvd : d * N.natAbs ∣ d := by
      apply Finset.dvd_gcd
      intro i _
      have hai : a i = (d : ℤ) * (N * b i) := by
        have h1 : (d : ℤ) ∣ a i :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs))
        have h2 : a₀ i = N * b i := congrFun hb i
        calc a i = (d : ℤ) * a₀ i := (Int.mul_ediv_cancel' h1).symm
          _ = (d : ℤ) * (N * b i) := by rw [h2]
      have hmul : (a i).natAbs = (d * N.natAbs) * (b i).natAbs := by
        rw [hai, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
      exact ⟨(b i).natAbs, hmul⟩
    have hN1 : N.natAbs ∣ 1 := by
      have hdvd' : d * N.natAbs ∣ d * 1 := by simpa only [mul_one] using hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd'
    have hNeq : N.natAbs = 1 := Nat.dvd_one.mp hN1
    exact Int.natAbs_eq_iff.mp hNeq

private theorem Rm_mul_torusVar (m : ℕ+) (x : KMuHatVar) :
    Rm m (x * torusVar) = Rm m x * torusVar := by
  have hA : modifiedAffineLineClass =
      dcClass (DiagonalConstructible.affineSpace (fun _ : Fin 1 => (0 : ℚ))) := by
    rw [dcClass_affineSpace, pow_one]
  have htorus : torusVar =
      dcClass (DiagonalConstructible.affineSpace (fun _ : Fin 1 => (0 : ℚ))) - 1 := by
    rw [← hA]
    rfl
  rw [htorus, mul_sub, mul_one, map_sub, lemma_2_1_a m x _ (fun _ => rfl), mul_sub, mul_one]

private theorem Rm_mul_torusVar_pow (m : ℕ+) (x : KMuHatVar) (k : ℕ) :
    Rm m (x * torusVar ^ k) = Rm m x * torusVar ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Rm_mul_torusVar, ih, mul_assoc]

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

/-! ## Part (C): `R_m` isomorphism of Kummer objects -/

section KummerRm

open DiamondIntegral.Section5.PuiseuxOriginal

local instance rescalingCarrierStructure : LRV.Structure Carrier := canonicalInterpret
local instance rescalingCarrierModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private theorem elementaryRVMap_mul (r s : CanonicalRV.RVSort Carrier) :
    elementaryRVMap ambient.e (r * s) =
      elementaryRVMap ambient.e r * elementaryRVMap ambient.e s := by
  apply Subtype.ext
  change ambient.e (r * s).val = (elementaryRVMap ambient.e r * elementaryRVMap ambient.e s).val
  rw [RVOperations.mul_val, RVOperations.mul_val]
  have h := ambient.e.map_fun Fn.rvMul ![r.val, s.val]
  have ht : (ambient.e ∘ (![r.val, s.val] : Fin 2 → Carrier)) =
      ![ambient.e r.val, ambient.e s.val] := by
    funext i; fin_cases i <;> rfl
  rw [ht] at h
  exact h

private theorem elementaryRVMap_zero :
    elementaryRVMap ambient.e (0 : CanonicalRV.RVSort Carrier) = 0 := by
  apply Subtype.ext
  change ambient.e (0 : CanonicalRV.RVSort Carrier).val = (0 : CanonicalRV.RVSort 𝕌).val
  rw [RVOperations.zero_val, RVOperations.zero_val]
  have h := ambient.e.map_fun Fn.rvZero Fin.elim0
  have ht : (ambient.e ∘ (Fin.elim0 : Fin 0 → Carrier)) = Fin.elim0 := by
    funext i; exact i.elim0
  rw [ht] at h
  exact h

private theorem linePoint_rvMul (q₁ q₂ : ℚ) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    rvMul (linePoint q₁ c₁) (linePoint q₂ c₂) = linePoint (q₁ + q₂) (c₁ * c₂) := by
  simp only [linePoint, hc₁, hc₂, mul_ne_zero hc₁ hc₂, ↓reduceDIte, rvMul]
  congr 1
  apply Prod.ext
  · exact (ofAdd_add q₁ q₂).symm
  · exact Units.ext rfl

private def linePointRVU (q : ℚ) {c : ℂ} (hc : c ≠ 0) : RVU :=
  Units.mk0 (elementaryRVMap ambient.e (rvTag (linePoint q c))) (by
    intro h0
    rw [← elementaryRVMap_zero, ← rvTag_zero] at h0
    have h1 := taggedRVEquiv.symm.injective (elementaryRVMap_injective ambient.e h0)
    simp [linePoint, hc] at h1)

private theorem linePointRVU_val (q : ℚ) {c : ℂ} (hc : c ≠ 0) :
    (linePointRVU q hc).val.val = ambient.e (Sum.inr (linePoint q c)) := rfl

private theorem linePointRVU_mul (q₁ q₂ : ℚ) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    linePointRVU q₁ hc₁ * linePointRVU q₂ hc₂ = linePointRVU (q₁ + q₂) (mul_ne_zero hc₁ hc₂) := by
  apply Units.ext
  change elementaryRVMap ambient.e (rvTag (linePoint q₁ c₁)) *
      elementaryRVMap ambient.e (rvTag (linePoint q₂ c₂)) =
    elementaryRVMap ambient.e (rvTag (linePoint (q₁ + q₂) (c₁ * c₂)))
  rw [← elementaryRVMap_mul, ← rvTag_mul, linePoint_rvMul q₁ q₂ hc₁ hc₂]

private theorem linePointRVU_one : linePointRVU 0 one_ne_zero = 1 := by
  have h := linePointRVU_mul 0 0 one_ne_zero one_ne_zero
  have h1 : linePointRVU (0 + 0) (mul_ne_zero one_ne_zero one_ne_zero) =
      linePointRVU 0 one_ne_zero := by
    congr 1 <;> simp
  rw [h1] at h
  exact mul_left_cancel (a := linePointRVU 0 one_ne_zero) (by rw [mul_one]; exact h)

private def linePointRVUHom : ℂˣ →* RVU where
  toFun c := linePointRVU 0 c.ne_zero
  map_one' := linePointRVU_one
  map_mul' c₁ c₂ := by
    change linePointRVU 0 (mul_ne_zero c₁.ne_zero c₂.ne_zero) =
      linePointRVU 0 c₁.ne_zero * linePointRVU 0 c₂.ne_zero
    rw [linePointRVU_mul]
    congr 1
    simp

private theorem linePointRVUHom_val (c : ℂˣ) :
    (linePointRVUHom c).val.val = ambient.e (Sum.inr (linePoint 0 (c : ℂ))) := rfl

private theorem linePointRVUHom_injective : Function.Injective linePointRVUHom := by
  intro c₁ c₂ h
  have hval : ambient.e (Sum.inr (linePoint 0 (c₁ : ℂ))) =
      ambient.e (Sum.inr (linePoint 0 (c₂ : ℂ))) :=
    congrArg (fun u : RVU => u.val.val) h
  have hlp : linePoint 0 (c₁ : ℂ) = linePoint 0 (c₂ : ℂ) :=
    Sum.inr.inj (ambient.e.injective hval)
  simp only [linePoint, c₁.ne_zero, c₂.ne_zero, ↓reduceDIte, Option.some.injEq,
    Prod.mk.injEq] at hlp
  exact Units.ext (by simpa only [Units.val_mk0] using congrArg Units.val hlp.2)

private theorem mem_kummerSingleDomain_monomial_iff
    (P : PreparedPiece) (j : Fin P.J) (α : Fin P.m → ℤ)
    (hh : ∀ z : P.Z, (P.h j z).val 0 = monomial z.val α)
    (e : ℕ+) {N : ℕ} (hN : N = P.m + 1) (c : Fin N → ℂ) :
    c ∈ kummerSingleDomain P j e hN ↔
      ∃ hc : ∀ i, c i ≠ 0,
        (fun l : Fin P.m => linePointRVUHom (Units.mk0 (c ((Fin.castAdd 1 l).cast hN.symm)) (hc _))) ∈
          P.Z.carrier ∧
        (∏ l : Fin P.m, c ((Fin.castAdd 1 l).cast hN.symm) ^ α l) *
          c ((Fin.last P.m).cast hN.symm) ^ (e : ℕ) = 1 := by
  constructor
  · rintro ⟨hc, z, hz_eq, y, hy_eq, hyeq⟩
    have hz_is : z.val = fun l : Fin P.m =>
        linePointRVUHom (Units.mk0 (c ((Fin.castAdd 1 l).cast hN.symm)) (hc _)) := by
      funext l
      apply Units.ext; apply Subtype.ext
      rw [hz_eq l, linePointRVUHom_val]
      simp [finiteFrame]
    have hy_is : y = linePointRVUHom (Units.mk0 (c ((Fin.last P.m).cast hN.symm)) (hc _)) := by
      apply Units.ext; apply Subtype.ext
      rw [hy_eq, linePointRVUHom_val]
      simp [finiteFrame]
    refine ⟨hc, hz_is ▸ z.property, ?_⟩
    rw [hh z, hz_is, hy_is] at hyeq
    let uZ : Fin P.m → ℂˣ := fun l => Units.mk0 (c ((Fin.castAdd 1 l).cast hN.symm)) (hc _)
    let uY : ℂˣ := Units.mk0 (c ((Fin.last P.m).cast hN.symm)) (hc _)
    have hhom : linePointRVUHom (monomial uZ α * uY ^ (e : ℕ)) = linePointRVUHom 1 := by
      rw [map_mul, map_pow, monomial_map linePointRVUHom, map_one]
      exact hyeq
    have hu1 : monomial uZ α * uY ^ (e : ℕ) = 1 := linePointRVUHom_injective hhom
    have hval1 := congrArg (Units.coeHom ℂ) hu1
    simpa only [map_mul, map_pow, map_one, monomial, map_prod, map_zpow,
      Units.coeHom_apply, uZ, uY, Units.val_mk0] using hval1
  · rintro ⟨hc, hzmem, heq⟩
    let uZ : Fin P.m → ℂˣ := fun l => Units.mk0 (c ((Fin.castAdd 1 l).cast hN.symm)) (hc _)
    let uY : ℂˣ := Units.mk0 (c ((Fin.last P.m).cast hN.symm)) (hc _)
    let z : P.Z := ⟨fun l => linePointRVUHom (uZ l), hzmem⟩
    let y : RVU := linePointRVUHom uY
    refine ⟨hc, z, fun l => ?_, y, ?_, ?_⟩
    · simp [z, uZ, linePointRVUHom_val, finiteFrame]
    · simp [y, uY, linePointRVUHom_val, finiteFrame]
    · rw [hh z]
      have hu1 : monomial uZ α * uY ^ (e : ℕ) = 1 := by
        apply Units.ext
        change Units.coeHom ℂ (monomial uZ α * uY ^ (e : ℕ)) = Units.coeHom ℂ 1
        simpa only [map_mul, map_pow, map_one, monomial, map_prod, map_zpow,
          Units.coeHom_apply, uZ, uY, Units.val_mk0] using heq
      have hhom := congrArg linePointRVUHom hu1
      rw [map_mul, map_pow, monomial_map linePointRVUHom, map_one] at hhom
      exact hhom

/-- An isomorphism `X ≅ Y` induced by a bijection `e : X.domain ≃ Y.domain` whose forward map is
coordinate selection `x ↦ (x (p j))_j` respecting weights. -/
private def coordProjIso (X Y : DiagonalConstructible.Object)
    (p : Fin Y.arity → Fin X.arity)
    (e : X.domain ≃ Y.domain)
    (he : ∀ (x : X.domain) (j : Fin Y.arity), (e x).val j = x.val (p j))
    (hw : ∀ j : Fin Y.arity, Y.weights j = X.weights (p j)) :
    DiagonalConstructible.Iso X Y := by
  have hgraph : framedEquivGraph X.domain Y.domain e =
      {z : Fin (X.arity + Y.arity) → ℂ |
        (fun i => z (Fin.castAdd Y.arity i)) ∈ X.domain ∧
        ∀ j : Fin Y.arity, z (Fin.natAdd X.arity j) = z (Fin.castAdd Y.arity (p j))} := by
    ext z
    simp only [framedEquivGraph, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨hx ▸ x.property, fun j => ?_⟩
      have h1 := congrFun hy j
      have h2 := congrFun hx (p j)
      change z (Fin.natAdd X.arity j) = (e x).val j at h1
      change z (Fin.castAdd Y.arity (p j)) = x.val (p j) at h2
      rw [h1, he x j, h2]
    · rintro ⟨hx, hy⟩
      refine ⟨⟨fun i => z (Fin.castAdd Y.arity i), hx⟩, rfl, ?_⟩
      funext j
      rw [he ⟨fun i => z (Fin.castAdd Y.arity i), hx⟩ j]
      exact hy j
  refine ⟨e, ?_, ?_⟩
  · rw [hgraph]
    have h := (X.definable.preimage_comp (Fin.castAdd Y.arity)).inter
      (RingDefinable.rdef_iInter fun j : Fin Y.arity =>
        rdef_coord_eq (Fin.natAdd X.arity j) (Fin.castAdd Y.arity (p j)))
    convert h using 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  · rw [hgraph]
    intro η z
    have hcast : (fun i => rationalAction (Fin.append X.weights Y.weights) η z (Fin.castAdd Y.arity i)) =
        rationalAction X.weights η (fun i => z (Fin.castAdd Y.arity i)) := by
      funext i
      simp [rationalAction, Fin.append_left]
    simp only [Set.mem_ofPred_eq]
    rw [hcast, X.invariant η]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    simp only [rationalAction, Fin.append_left, Fin.append_right, hw j]
    constructor
    · intro h
      exact mul_left_cancel₀ (Units.ne_zero _) h
    · intro h
      rw [h]

private theorem rmKummer_dcClass_eq (m_exp e : ℕ+)
    (P₁ P₂ : PreparedPiece)
    (hm : P₂.m = P₁.m)
    (hZ : ∀ z : Fin P₁.m → RVU, z ∈ P₁.Z.carrier ↔ (fun l => z (l.cast hm)) ∈ P₂.Z.carrier)
    (j₁ : Fin P₁.J) (j₂ : Fin P₂.J)
    (α : Fin P₁.m → ℤ)
    (hh₁ : ∀ z : P₁.Z, (P₁.h j₁ z).val 0 = monomial z.val α)
    (hh₂ : ∀ z : P₂.Z, (P₂.h j₂ z).val 0 = monomial z.val (fun l => (m_exp : ℤ) * α (l.cast hm)))
    (X₁ X₂ : DiagonalConstructible.Object)
    (hr₁ : X₁.arity = P₁.m + 1) (hr₂ : X₂.arity = P₂.m + 1)
    (hw₁ : ∀ j, X₁.weights (j.cast hr₁.symm) =
      Fin.append (fun _ : Fin P₁.m => (0 : ℚ)) (fun _ : Fin 1 => 1 / ((e : ℕ) : ℚ)) j)
    (hw₂ : ∀ j, X₂.weights (j.cast hr₂.symm) =
      Fin.append (fun _ : Fin P₂.m => (0 : ℚ)) (fun _ : Fin 1 => 1 / (((m_exp * e : ℕ+) : ℕ) : ℚ)) j)
    (hdom₁ : X₁.domain = kummerSingleDomain P₁ j₁ e hr₁)
    (hdom₂ : X₂.domain = kummerSingleDomain P₂ j₂ (m_exp * e) hr₂) :
    Rm m_exp (dcClass X₁) = dcClass X₂ := by
  rw [Rm_dcClass]
  -- Reindex `X₁.arity` to `X₂.arity` through `P₁.m + 1 = P₂.m + 1`.
  have hr12 : X₁.arity = X₂.arity := by omega
  let idx12 : Fin X₂.arity → Fin X₁.arity := fun j => j.cast hr12.symm
  let idx21 : Fin X₁.arity → Fin X₂.arity := fun i => i.cast hr12
  let p : Fin X₂.arity → Fin (X₁.arity + 1) := fun j => (idx12 j).succ
  -- Integer weights of `X₁` at level `e`.
  let aInt : Fin X₁.arity → ℤ := fun i =>
    Fin.append (fun _ : Fin P₁.m => (0 : ℤ)) (fun _ : Fin 1 => 1) (i.cast hr₁)
  have haInt : ∀ i : Fin X₁.arity, X₁.weights i = (aInt i : ℚ) / (e : ℕ) := by
    intro i
    have hi := hw₁ (i.cast hr₁)
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hi
    rw [hi]
    dsimp only [aInt]
    generalize i.cast hr₁ = j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;> simp
  have hrmDom : (rmObject m_exp X₁).domain =
      {x : Fin (X₁.arity + 1) → ℂ | x 0 ^ (m_exp : ℕ) = 1 ∧
        ∃ η : ℂ, η ^ ((m_exp : ℕ) * (e : ℕ)) = 1 ∧ η ^ (e : ℕ) = x 0 ∧
          (fun i => η ^ (-(aInt i)) * x i.succ) ∈ X₁.domain} :=
    rmDomain_eq_of_level m_exp X₁ e aInt haInt
  have hlast1 : ((Fin.last P₁.m).cast hr₁.symm).cast hr₁ = Fin.natAdd P₁.m (0 : Fin 1) := by
    ext; simp [Fin.last]
  have hcast1 (l : Fin P₁.m) : ((Fin.castAdd 1 l).cast hr₁.symm).cast hr₁ = Fin.castAdd 1 l := by
    ext; simp
  have haInt_left (l : Fin P₁.m) : aInt ((Fin.castAdd 1 l).cast hr₁.symm) = 0 := by
    simp [aInt, hcast1 l]
  have haInt_last : aInt ((Fin.last P₁.m).cast hr₁.symm) = 1 := by
    simp [aInt, hlast1]
  have hmem_iff (x : Fin (X₁.arity + 1) → ℂ) :
      x ∈ (rmObject m_exp X₁).domain ↔
        (fun j : Fin X₂.arity => x (p j)) ∈ X₂.domain ∧
        x 0 = (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) *
          x ((Fin.last P₁.m).cast hr₁.symm).succ ^ (e : ℕ) := by
    rw [hrmDom, hdom₂, mem_kummerSingleDomain_monomial_iff P₂ j₂ _ hh₂ (m_exp * e) hr₂]
    constructor
    · rintro ⟨hx0, η, hηme, hηe, hx1⟩
      rw [hdom₁, mem_kummerSingleDomain_monomial_iff P₁ j₁ α hh₁ e hr₁] at hx1
      obtain ⟨hcη, hzη, heqη⟩ := hx1
      have hη0 : η ≠ 0 := by
        intro h0
        rw [h0, zero_pow (mul_ne_zero m_exp.ne_zero e.ne_zero)] at hηme
        exact zero_ne_one hηme
      have hc2 : ∀ j : Fin X₂.arity, x (p j) ≠ 0 := by
        intro j h0
        have := hcη (idx12 j)
        simp only [p] at h0
        rw [h0, mul_zero] at this
        exact this rfl
      have hprod_eq : ∀ l : Fin P₁.m,
          η ^ (-(aInt ((Fin.castAdd 1 l).cast hr₁.symm))) * x ((Fin.castAdd 1 l).cast hr₁.symm).succ =
            x ((Fin.castAdd 1 l).cast hr₁.symm).succ := by
        intro l
        rw [haInt_left l, neg_zero, zpow_zero, one_mul]
      have hlast_eq :
          η ^ (-(aInt ((Fin.last P₁.m).cast hr₁.symm))) * x ((Fin.last P₁.m).cast hr₁.symm).succ =
            η⁻¹ * x ((Fin.last P₁.m).cast hr₁.symm).succ := by
        rw [haInt_last, zpow_neg_one]
      simp only [hprod_eq, hlast_eq] at heqη
      have hx0_eq : x 0 = (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) *
          x ((Fin.last P₁.m).cast hr₁.symm).succ ^ (e : ℕ) := by
        rw [mul_pow, inv_pow, ← mul_assoc] at heqη
        have hηe_ne : η ^ (e : ℕ) ≠ 0 := pow_ne_zero (e : ℕ) hη0
        have hmul := congrArg (· * η ^ (e : ℕ)) heqη
        simp only [one_mul] at hmul
        calc x 0 = η ^ (e : ℕ) := hηe.symm
          _ = (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) *
                (η ^ (e : ℕ))⁻¹ * x ((Fin.last P₁.m).cast hr₁.symm).succ ^ (e : ℕ) *
                η ^ (e : ℕ) := hmul.symm
          _ = (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) *
                x ((Fin.last P₁.m).cast hr₁.symm).succ ^ (e : ℕ) *
                ((η ^ (e : ℕ))⁻¹ * η ^ (e : ℕ)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hηe_ne, mul_one]
      refine ⟨⟨hc2, ?_, ?_⟩, hx0_eq⟩
      · have hz1 : (fun l : Fin P₁.m => linePointRVUHom
            (Units.mk0 (x ((Fin.castAdd 1 l).cast hr₁.symm).succ)
              (by simpa [p, idx12, idx21] using hc2 (idx21 ((Fin.castAdd 1 l).cast hr₁.symm))))) ∈ P₁.Z.carrier := by
          convert hzη using 1
          funext l
          congr 1
          apply Units.ext
          simp only [Units.val_mk0, hprod_eq l]
        rw [hZ] at hz1
        convert hz1 using 1
        funext l
        congr 1
      · have hcast_left (l : Fin P₂.m) :
            p ((Fin.castAdd 1 l).cast hr₂.symm) = ((Fin.castAdd 1 (l.cast hm)).cast hr₁.symm).succ := by
          simp only [p, idx12]
          congr 1
        have hcast_last : p ((Fin.last P₂.m).cast hr₂.symm) = ((Fin.last P₁.m).cast hr₁.symm).succ := by
          simp only [p, idx12]
          congr 1; ext; simp [Fin.last, hm]
        simp only [hcast_left, hcast_last]
        have hprod2 : (∏ l : Fin P₂.m, x ((Fin.castAdd 1 (l.cast hm)).cast hr₁.symm).succ ^
              ((m_exp : ℤ) * α (l.cast hm))) =
            (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) ^ (m_exp : ℕ) := by
          let eFin : Fin P₂.m ≃ Fin P₁.m := finCongr hm
          rw [← eFin.prod_comp (fun l : Fin P₁.m => x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l)]
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
          rfl
        rw [hprod2, PNat.mul_coe, mul_comm (m_exp : ℕ) (e : ℕ), pow_mul, ← mul_pow, ← hx0_eq]
        exact hx0
    · rintro ⟨⟨hc2, hz2, heq2⟩, hx0_eq⟩
      have hcast_left (l : Fin P₂.m) :
          p ((Fin.castAdd 1 l).cast hr₂.symm) = ((Fin.castAdd 1 (l.cast hm)).cast hr₁.symm).succ := by
        simp only [p, idx12]
        congr 1
      have hcast_last : p ((Fin.last P₂.m).cast hr₂.symm) = ((Fin.last P₁.m).cast hr₁.symm).succ := by
        simp only [p, idx12]
        congr 1; ext; simp [Fin.last, hm]
      simp only [hcast_left, hcast_last] at heq2
      have hprod2 : (∏ l : Fin P₂.m, x ((Fin.castAdd 1 (l.cast hm)).cast hr₁.symm).succ ^
            ((m_exp : ℤ) * α (l.cast hm))) =
          (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) ^ (m_exp : ℕ) := by
        let eFin : Fin P₂.m ≃ Fin P₁.m := finCongr hm
        rw [← eFin.prod_comp (fun l : Fin P₁.m => x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l)]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
        rfl
      have hx0_pow : x 0 ^ (m_exp : ℕ) = 1 := by
        rw [hx0_eq, mul_pow, ← pow_mul, mul_comm (e : ℕ) (m_exp : ℕ), ← PNat.mul_coe, ← hprod2]
        exact heq2
      obtain ⟨η, hηe⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) e.pos
      have hηme : η ^ ((m_exp : ℕ) * (e : ℕ)) = 1 := by
        rw [mul_comm, pow_mul, hηe, hx0_pow]
      have hη0 : η ≠ 0 := by
        intro h0
        rw [h0, zero_pow (mul_ne_zero m_exp.ne_zero e.ne_zero)] at hηme
        exact zero_ne_one hηme
      refine ⟨hx0_pow, η, hηme, hηe, ?_⟩
      rw [hdom₁, mem_kummerSingleDomain_monomial_iff P₁ j₁ α hh₁ e hr₁]
      have hc1 : ∀ i : Fin X₁.arity, η ^ (-(aInt i)) * x i.succ ≠ 0 := fun i =>
        mul_ne_zero (zpow_ne_zero _ hη0) (by simpa [p, idx12, idx21] using hc2 (idx21 i))
      have hprod_eq (l : Fin P₁.m) :
          η ^ (-(aInt ((Fin.castAdd 1 l).cast hr₁.symm))) * x ((Fin.castAdd 1 l).cast hr₁.symm).succ =
            x ((Fin.castAdd 1 l).cast hr₁.symm).succ := by
        rw [haInt_left l, neg_zero, zpow_zero, one_mul]
      have hlast_eq :
          η ^ (-(aInt ((Fin.last P₁.m).cast hr₁.symm))) * x ((Fin.last P₁.m).cast hr₁.symm).succ =
            η⁻¹ * x ((Fin.last P₁.m).cast hr₁.symm).succ := by
        rw [haInt_last, zpow_neg_one]
      refine ⟨hc1, ?_, ?_⟩
      · rw [hZ]
        convert hz2 using 1
        funext l
        congr 1
        apply Units.ext
        simp only [Units.val_mk0, hprod_eq, p, idx12]
        congr 2
      · simp only [hprod_eq, hlast_eq, mul_pow, inv_pow]
        have hηe_ne : η ^ (e : ℕ) ≠ 0 := pow_ne_zero (e : ℕ) hη0
        calc (∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) *
              ((η ^ (e : ℕ))⁻¹ * x ((Fin.last P₁.m).cast hr₁.symm).succ ^ (e : ℕ))
            = ((∏ l : Fin P₁.m, x ((Fin.castAdd 1 l).cast hr₁.symm).succ ^ α l) *
                x ((Fin.last P₁.m).cast hr₁.symm).succ ^ (e : ℕ)) * (η ^ (e : ℕ))⁻¹ := by ring
          _ = x 0 * (x 0)⁻¹ := by rw [← hx0_eq, hηe]
          _ = 1 := mul_inv_cancel₀ (hηe ▸ hηe_ne)
  -- Build the equivalence `(rmObject m_exp X₁).domain ≃ X₂.domain`
  let eEquiv : (rmObject m_exp X₁).domain ≃ X₂.domain :=
    { toFun := fun x => ⟨fun j => x.val (p j), ((hmem_iff x.val).mp x.property).1⟩
      invFun := fun y =>
        let ε : ℂ :=
          (∏ l : Fin P₁.m, y.val (idx21 ((Fin.castAdd 1 l).cast hr₁.symm)) ^ α l) *
            y.val (idx21 ((Fin.last P₁.m).cast hr₁.symm)) ^ (e : ℕ)
        ⟨Fin.cons (α := fun _ => ℂ) ε (fun i => y.val (idx21 i)), (hmem_iff _).mpr ⟨by
          have hy : (fun j : Fin X₂.arity =>
              Fin.cons (α := fun _ => ℂ) ε (fun i => y.val (idx21 i)) (p j)) = y.val := by
            funext j
            simp [p, idx12, idx21]
          rw [hy]
          exact y.property, by
          simp [ε]⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp only [Fin.cons_zero]
          have h := ((hmem_iff x.val).mp x.property).2
          simpa [p, idx12, idx21] using h.symm
        · simp [p, idx12, idx21]
      right_inv := fun y => by
        apply Subtype.ext
        funext j
        simp [p, idx12, idx21] }
  -- Check weights match under `p`
  have hw_match : ∀ j : Fin X₂.arity, X₂.weights j = (rmObject m_exp X₁).weights (p j) := by
    intro j
    have h2 := hw₂ (j.cast hr₂)
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at h2
    have h1 := hw₁ ((idx12 j).cast hr₁)
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at h1
    change X₂.weights j = X₁.weights (idx12 j) / (m_exp : ℕ)
    rw [h2, h1]
    have hcast_eq : (idx12 j).cast hr₁ = (j.cast hr₂).cast (by omega : P₂.m + 1 = P₁.m + 1) := by
      ext; simp [idx12]
    rw [hcast_eq]
    generalize j.cast hr₂ = k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · have hl : (Fin.castAdd 1 l).cast (by omega : P₂.m + 1 = P₁.m + 1) =
          Fin.castAdd 1 (l.cast hm) := by ext; simp
      rw [hl]
      simp
    · have hl : (Fin.natAdd P₂.m l).cast (by omega : P₂.m + 1 = P₁.m + 1) =
          Fin.natAdd P₁.m l := by ext; simp
      rw [hl]
      simp only [Fin.append_right, PNat.mul_coe, Nat.cast_mul]
      ring
  exact dcClass_iso (coordProjIso (rmObject m_exp X₁) X₂ p eEquiv (fun _ _ => rfl) hw_match)

end KummerRm

/-! ## Part (B): cone charts, scaling of value sets, and single-chart rescaling -/

private structure ConeChart (e : ℕ) where
  m : ℕ
  k : ℕ
  Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m)
  Z_subset : Z.carrier ⊆ residueTorus m
  D : Set (Fin k → GammaU)
  D_cone : IsRelOpenRatCone D
  α : Fin e → Fin m → ℤ
  a : Fin e → Fin k → ℤ

private def ConeChart.zPart {e : ℕ} (P : ConeChart e) (x : Fin (P.m + P.k) → RVU) :
    Fin P.m → RVU := x ∘ Fin.castAdd P.k

private def ConeChart.uPart {e : ℕ} (P : ConeChart e) (x : Fin (P.m + P.k) → RVU) :
    Fin P.k → RVU := x ∘ Fin.natAdd P.m

private def ConeChart.coord {e : ℕ} (P : ConeChart e) (j : Fin e)
    (x : Fin (P.m + P.k) → RVU) : RVU :=
  monomial (P.zPart x) (P.α j) * monomial (P.uPart x) (P.a j)

private theorem ConeChart.coord_value {e : ℕ} (P : ConeChart e) (j : Fin e)
    (x : Fin (P.m + P.k) → RVU) (hz : P.zPart x ∈ P.Z.carrier) :
    vrv (P.coord j x) = monomial (fun i => vrv (P.uPart x i)) (P.a j) := by
  rw [ConeChart.coord, map_mul, monomial_value, monomial_value]
  have hz' : ∀ l, vrv (P.zPart x l) = 1 := P.Z_subset hz
  simp [monomial, hz']

private theorem gammaProd_map_definable (B : Base (M := 𝕌)) {k : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin k → GammaU) → GammaU)
    (hf : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (f a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := k) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem monomial_map_definable (B : Base (M := 𝕌)) {k : ℕ} (a : Fin k → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin k → GammaU => monomial s a) :=
  gammaProd_map_definable B Finset.univ (fun i s => s i ^ a i) fun i _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B i) (a i)

private theorem ratHalfspace_definable_of (B : Base (M := 𝕌))
    (hrat : ∀ q : ℚ, GammaDefinableClosureAtBase B (ratVal q))
    {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    GammaOrderLogic.GammaDefinable B (ratHalfspace a q) := by
  have hset : ratHalfspace a q = ({s : Fin k → GammaU | ratVal q < monomial s a})ᶜ := by
    ext s
    simp [ratHalfspace]
  rw [hset]
  exact GammaRelationLogic.complement_definable_base B _
    (GammaMapOrder.lt_maps_definable B _ _
      (GammaDefinableMaps.constant_definable B (ratVal q) (hrat q))
      (monomial_map_definable B a))

private theorem rationalPolyhedral_definable (B : Base (M := 𝕌))
    (hrat : ∀ q : ℚ, GammaDefinableClosureAtBase B (ratVal q))
    {k : ℕ} {D : Set (Fin k → GammaU)} (hD : IsRationalPolyhedralSet D) :
    GammaOrderLogic.GammaDefinable B D := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  have hset :
      {s : Fin k → GammaU | β (fun i => decide (s ∈ ratHalfspace (a i) (q i))) = true} =
        ⋃ σ : {σ : Fin N → Bool // β σ = true},
          ⋂ i : Fin N, if σ.val i = true then ratHalfspace (a i) (q i) else (ratHalfspace (a i) (q i))ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · intro hs
      refine ⟨fun i => decide (s ∈ ratHalfspace (a i) (q i)), hs, fun i => ?_⟩
      by_cases hi : s ∈ ratHalfspace (a i) (q i) <;> simp [hi]
    · rintro ⟨σ, hσ, hs⟩
      suffices h : (fun i => decide (s ∈ ratHalfspace (a i) (q i))) = σ by rwa [h]
      funext i
      have hi := hs i
      cases hσi : σ i
      · simp only [hσi, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hi
        simp [hi]
      · simp only [hσi, ↓reduceIte] at hi
        simp [hi]
  rw [hset]
  refine GammaQuantifierLogic.finite_iUnion_definable_base B _ fun σ =>
    GammaQuantifierLogic.finite_iInter_definable_base B _ fun i => ?_
  by_cases hσi : σ.val i = true
  · rw [ite_eq_left hσi]
    exact ratHalfspace_definable_of B hrat (a i) (q i)
  · rw [ite_eq_right hσi]
    exact GammaRelationLogic.complement_definable_base B _
      (ratHalfspace_definable_of B hrat (a i) (q i))

private theorem rationalPolyhedral_definable_S {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRationalPolyhedralSet D) : GammaOrderLogic.GammaDefinable S_base D :=
  rationalPolyhedral_definable S_base
    (fun q => (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)) hD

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

open DiamondIntegral.Section2.GammaStable in
private theorem halfspaceBoolean_of_definable_S {k : ℕ} {X : Set (Fin k → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    HalfspaceBoolean (substructureValues (Substructure.closure LRV (ambient.G.real : Set 𝕌))) X := by
  have hX' : GammaOrderLogic.GammaDefinable (DiamondIntegral.Section8.PuiseuxValues.base ambient) X :=
    hX.eliminate_definable_params (fun a ha => (subset_closureBase _).1 ha) ambient.hγ
  exact gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous (ambient.G.real : Set 𝕌) ambient.G.small_real X
    (DiamondIntegral.Section8.GammaCells.codeSet_definable ambient.hc _ hX')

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

private theorem graphOn_monomialTuple_definable (B : Base (M := 𝕌)) {m n : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable B I)
    (v : Fin n → Fin m → ℤ) :
    GammaOrderLogic.GammaDefinable B
      (GammaBijectiveRelations.graphOn I (fun s j => monomial s (v j))) := by
  have hG : GammaBijectiveRelations.graphOn I (fun s j => monomial s (v j)) =
      {z : Fin (n + m) → GammaU | z ∘ FiniteTupleBlocks.headIndex n m ∈ I} ∩
      ⋂ j : Fin n, {z : Fin (n + m) → GammaU |
        monomial (z ∘ FiniteTupleBlocks.headIndex n m) (v j) =
          z (FiniteTupleBlocks.tailIndex n m j)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hG]
  refine GammaRelationLogic.inter_definable_base B _ _
    (GammaRelationLogic.preimage_definable_base B I hI (FiniteTupleBlocks.headIndex n m)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base B _ fun j => ?_
  exact GammaDefinableMaps.equal_maps_definable B _ _
    (GammaDefinableMaps.reindex_definable B _ (monomial_map_definable B (v j))
      (FiniteTupleBlocks.headIndex n m))
    (GammaDefinableMaps.projection_definable B (FiniteTupleBlocks.tailIndex n m j))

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

private def chartValueSet {s : ℕ} (P : ConeChart (1 + s)) (k_exp : ℕ+)
    (J : Set (Fin s → GammaU)) : Set (Fin P.k → GammaU) :=
  {s' | s' ∈ P.D ∧
    monomial s' ((k_exp : ℤ) • P.a (Fin.castAdd s 0)) = ratVal 1 ∧
    (fun j : Fin s => monomial s' (P.a (Fin.natAdd 1 j))) ∈ J}

private theorem chartValueSet_definable_S {s : ℕ} (P : ConeChart (1 + s)) (k_exp : ℕ+)
    {J : Set (Fin s → GammaU)} (hJ : IsRationalPolyhedralSet J) :
    GammaOrderLogic.GammaDefinable S_base (chartValueSet P k_exp J) := by
  refine GammaRelationLogic.inter_definable_base S_base _ _ (relOpenRatCone_definable_S P.D_cone) ?_
  refine GammaRelationLogic.inter_definable_base S_base _ _
    (GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base ((k_exp : ℤ) • P.a (Fin.castAdd s 0)))
      (GammaDefinableMaps.constant_definable S_base (ratVal 1)
        ((ratVal_definable_S 1).mono subset_rfl (Set.empty_subset _))))
    (preimage_monomialTuple_definable S_base (rationalPolyhedral_definable_S hJ)
      (fun j => P.a (Fin.natAdd 1 j)))

private theorem mem_relOpenRatCone_scaleVec_iff {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (m : ℕ+) (s' : Fin k → GammaU) :
    scaleVec m s' ∈ D ↔ s' ∈ D := by
  obtain ⟨-, EqSet, IneqSet, rfl⟩ := hD
  simp only [Set.mem_ofPred_eq, monomial_scaleVec, monomial_smul, zpow_natCast,
    gamma_pow_eq_one_iff, one_lt_gamma_pow_iff]

private theorem mem_chartValueSet_iff_scaleVec {s : ℕ} (P : ConeChart (1 + s))
    (I : Set (Fin s → GammaU)) (m : ℕ+) (s' : Fin P.k → GammaU) :
    s' ∈ chartValueSet P m I ↔ scaleVec m s' ∈ chartValueSet P 1 (scaleSet m I) := by
  simp only [chartValueSet, Set.mem_ofPred_eq, mem_relOpenRatCone_scaleVec_iff P.D_cone m s',
    PNat.val_ofNat, Nat.cast_one, one_smul, monomial_scaleVec]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have heq : (fun j : Fin s => monomial s' ((m : ℤ) • P.a (Fin.natAdd 1 j))) =
      scaleVec m (fun j : Fin s => monomial s' (P.a (Fin.natAdd 1 j))) := by
    funext j
    rw [monomial_smul, zpow_natCast]
    rfl
  rw [heq]
  exact ((scaleVec_injective m).mem_set_image).symm

private theorem chiOf_chartValueSet_scale {s : ℕ} (P : ConeChart (1 + s))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) (m : ℕ+) :
    chiOf S_base (chartValueSet P m I) = chiOf S_base (chartValueSet P 1 (scaleSet m I)) := by
  have hE' := chartValueSet_definable_S P m hI
  have hE := chartValueSet_definable_S P 1 (isRationalPolyhedralSet_scaleSet m I hI)
  rw [chiOf_S _ hE', chiOf_S _ hE]
  have hgraph : GammaOrderLogic.GammaDefinable S_base
      (GammaBijectiveRelations.graphOn (chartValueSet P m I) (scaleVec m)) := by
    have hfun : (scaleVec (k := P.k) m) =
        fun s' j => monomial s' (Pi.single j (m : ℤ)) := by
      funext s' j
      simp [scaleVec, monomial, Pi.single_apply]
    rw [hfun]
    exact graphOn_monomialTuple_definable S_base (chartValueSet P m I) hE'
      (fun j => Pi.single j (m : ℤ))
  have hbij : Set.BijOn (scaleVec m) (chartValueSet P m I) (chartValueSet P 1 (scaleSet m I)) := by
    refine ⟨fun s' hs' => (mem_chartValueSet_iff_scaleVec P I m s').mp hs',
      (scaleVec_injective m).injOn, fun s hs => ?_⟩
    obtain ⟨s', rfl⟩ := scaleVec_surjective m s
    exact ⟨s', (mem_chartValueSet_iff_scaleVec P I m s').mpr hs, rfl⟩
  exact chi_b_definable_bijection S_context (chartValueSet P m I) hE'
    (chartValueSet P 1 (scaleSet m I)) hE (scaleVec m) hgraph hbij

private def rvValueTarget (B : Base (M := 𝕌)) {k : ℕ} (I : Set (Fin k → GammaU))
    (hI : GammaOrderLogic.GammaDefinable B I) :
    GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) k) :=
  let U := gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc I hI)
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc B (rawRVSpace k))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace k) B.real)) (fun _ => Set.mem_univ _)).image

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
      exact Subtype.ext (he i).symm
    refine ⟨⟨u, ?_⟩, rfl⟩
    change rvUnitTupleValues u ∈ I
    rwa [hu]

private theorem rvMonomial_eq_t_definable {k : ℕ} (a : Fin k → ℤ) :
    GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) k)
      {x | (monomial x a).val = Section2.rv 𝕌 tElem} := by
  have hT : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => Section2.rv 𝕌 tElem} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  let f := (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 1) S_base.real)).comp
    (rvUnitRectangularMonomialMap S_base.real (fun _ : Fin 1 => a))
  refine (hT.preimage f).congr fun x => ?_
  change (fun _ : Fin 1 => (monomial x a).val) ∈
    ({fun _ : Fin 1 => Section2.rv 𝕌 tElem} : Set (Fin 1 → RV0U)) ↔ _
  rw [Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  rfl

private def rescalingTarget (s : ℕ) (k_exp : ℕ+) (J : Set (Fin s → GammaU))
    (hJ : IsRationalPolyhedralSet J) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (1 + s)) := by
  let U : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 1) :=
    ⟨{u | (monomial u (fun _ => (k_exp : ℤ))).val = Section2.rv 𝕌 tElem},
      rvMonomial_eq_t_definable (fun _ => (k_exp : ℤ))⟩
  let PowT : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 1) :=
    (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 1))
      (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 1) S_base.real))
      (fun _ => Set.mem_univ _)).image
  let ValT := rvValueTarget S_base J (rationalPolyhedral_definable_S hJ)
  let R := DefSet.univ (rawRVSpace (M := 𝕌) (1 + s)) S_base.real
  exact ⟨_, (PowT.definable.preimage (rvSelectCoordinates (Fin.castAdd s) R)).inter
    (ValT.definable.preimage (rvSelectCoordinates (Fin.natAdd 1) R))⟩

private theorem mem_rescalingTarget (s : ℕ) (k_exp : ℕ+) (J : Set (Fin s → GammaU))
    (hJ : IsRationalPolyhedralSet J) (y : Fin (1 + s) → RV0U) :
    y ∈ (rescalingTarget s k_exp J hJ).carrier ↔
      (y (Fin.castAdd s 0)) ^ (k_exp : ℕ) = Section2.rv 𝕌 tElem ∧
      ∃ t ∈ J, ∀ j : Fin s, (t j).val = Values.vrv (y (Fin.natAdd 1 j)) := by
  change (∃ u : {u : Fin 1 → RVU | (monomial u (fun _ => (k_exp : ℤ))).val = Section2.rv 𝕌 tElem},
      (fun i : Fin 1 => (u.val i : RV0U)) = (fun i : Fin 1 => y (Fin.castAdd s i))) ∧
    (fun j : Fin s => y (Fin.natAdd 1 j)) ∈
      (rvValueTarget S_base J (rationalPolyhedral_definable_S hJ)).carrier ↔ _
  rw [mem_rvValueTarget]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨⟨u, hu⟩, hEq⟩
    have h0 : (u 0 : RV0U) = y (Fin.castAdd s 0) := congrFun hEq 0
    rw [← h0, ← Units.val_pow_eq_pow_val]
    simpa [monomial] using hu
  · intro hpow
    have hne : y (Fin.castAdd s 0) ≠ 0 := by
      intro h0
      rw [h0, zero_pow k_exp.ne_zero] at hpow
      exact rv_tElem_ne_zero hpow.symm
    let u : Fin 1 → RVU := fun _ => Units.mk0 (y (Fin.castAdd s 0)) hne
    refine ⟨⟨u, ?_⟩, ?_⟩
    · simp only [monomial, Fin.prod_univ_one, zpow_natCast, Units.val_pow_eq_pow_val, u]
      exact hpow
    · funext i
      fin_cases i
      rfl

private theorem coneChart_slice_carrier_eq {s : ℕ} (P : ConeChart (1 + s))
    (k_exp : ℕ+) (J : Set (Fin s → GammaU)) (hJ : IsRationalPolyhedralSet J) :
    {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧
        (fun i => vrv (P.uPart x i)) ∈ P.D ∧
        (fun j => (P.coord j x : RV0U)) ∈ (rescalingTarget s k_exp J hJ).carrier} =
      {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧
        P.uPart x ∈ sharp (chartValueSet P k_exp J) ∧
        (monomial (P.zPart x) ((k_exp : ℤ) • P.α (Fin.castAdd s 0)) *
          monomial (P.uPart x) ((k_exp : ℤ) • P.a (Fin.castAdd s 0))).val = rvScalarT 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_rescalingTarget, rvScalarT_one]
  have hpow_coord : ((P.coord (Fin.castAdd s 0) x : RV0U)) ^ (k_exp : ℕ) =
      (monomial (P.zPart x) ((k_exp : ℤ) • P.α (Fin.castAdd s 0)) *
        monomial (P.uPart x) ((k_exp : ℤ) • P.a (Fin.castAdd s 0))).val := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    rw [ConeChart.coord, mul_pow, monomial_smul, monomial_smul, zpow_natCast, zpow_natCast]
  rw [hpow_coord]
  constructor
  · rintro ⟨hz, hD, hpow, t, htJ, ht_eq⟩
    have hv1 : monomial (fun i => vrv (P.uPart x i)) ((k_exp : ℤ) • P.a (Fin.castAdd s 0)) =
        ratVal 1 := by
      have hz' : ∀ l, vrv (P.zPart x l) = 1 := P.Z_subset hz
      have hval : vrv (monomial (P.zPart x) ((k_exp : ℤ) • P.α (Fin.castAdd s 0)) *
          monomial (P.uPart x) ((k_exp : ℤ) • P.a (Fin.castAdd s 0))) =
          monomial (fun i => vrv (P.uPart x i)) ((k_exp : ℤ) • P.a (Fin.castAdd s 0)) := by
        rw [map_mul, monomial_value, monomial_value]
        simp [monomial, hz']
      rw [← hval]
      apply Subtype.ext
      change Values.vrv _ = (ratVal 1).val
      rw [hpow, ratVal_one]
      rfl
    have hσ : (fun j : Fin s => monomial (fun i => vrv (P.uPart x i)) (P.a (Fin.natAdd 1 j))) = t := by
      funext j
      rw [← P.coord_value (Fin.natAdd 1 j) x hz]
      exact Subtype.ext (ht_eq j).symm
    exact ⟨hz, ⟨hD, hv1, hσ.symm ▸ htJ⟩, hpow⟩
  · rintro ⟨hz, ⟨hD, -, hJmem⟩, hpow⟩
    refine ⟨hz, hD, hpow, _, hJmem, fun j => ?_⟩
    exact congrArg Subtype.val (P.coord_value (Fin.natAdd 1 j) x hz).symm

private theorem coneChart_rescale {s : ℕ} (P : ConeChart (1 + s))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) (m : ℕ+)
    (V_L V_R : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k)))
    (hV_L : V_L.carrier = {x | P.zPart x ∈ P.Z.carrier ∧ (fun i => vrv (P.uPart x i)) ∈ P.D ∧
      (fun j => (P.coord j x : RV0U)) ∈ (rescalingTarget s m I hI).carrier})
    (hV_R : V_R.carrier = {x | P.zPart x ∈ P.Z.carrier ∧ (fun i => vrv (P.uPart x i)) ∈ P.D ∧
      (fun j => (P.coord j x : RV0U)) ∈
        (rescalingTarget s 1 (scaleSet m I) (isRationalPolyhedralSet_scaleSet m I hI)).carrier})
    {d_L d_R : ℕ} (X_L : RVObjectOver S_base d_L) (eX_L : GammaGroundBijection X_L.domain V_L)
    (X_R : RVObjectOver S_base d_R) (eX_R : GammaGroundBijection X_R.domain V_R) :
    ThetaEquiv (Eb S_context (rvModPClass X_L)) =
      Rm m (ThetaEquiv (Eb S_context (rvModPClass X_R))) := by
  have hV_L' := hV_L.trans (coneChart_slice_carrier_eq P m I hI)
  have hV_R' := hV_R.trans (coneChart_slice_carrier_eq P 1 (scaleSet m I)
    (isRationalPolyhedralSet_scaleSet m I hI))
  let E_L := chartValueSet P m I
  let E_R := chartValueSet P 1 (scaleSet m I)
  by_cases hne_R : E_R.Nonempty
  · have hne_L : E_L.Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hne_R
      obtain ⟨s', rfl⟩ := scaleVec_surjective m s₀
      exact ⟨s', (mem_chartValueSet_iff_scaleVec P I m s').mpr hs₀⟩
    have ha0_ne : P.a (Fin.castAdd s 0) ≠ 0 := by
      intro h0
      obtain ⟨s₀, -, hs₀, -⟩ := hne_R
      simp only [PNat.val_ofNat, Nat.cast_one, one_smul, h0, monomial_zero] at hs₀
      exact ratVal_one_ne_one hs₀.symm
    obtain ⟨e, a₀, ha_eq, ha₀⟩ := exists_primitive_factor (P.a (Fin.castAdd s 0)) ha0_ne
    let P_R : PreparedPiece :=
      { m := P.m
        k := P.k
        Z := P.Z
        Z_subset := P.Z_subset
        E := E_R
        E_nonempty := hne_R
        E_poly := rationalPolyhedral_of_definable_S
          (chartValueSet_definable_S P 1 (isRationalPolyhedralSet_scaleSet m I hI))
        J := 1
        h := fun _ => gammaGroundRVUnitRectangularMonomialMap P.Z (fun _ : Fin 1 => P.α (Fin.castAdd s 0))
        h_residue := fun _ z => by
          change vrv (monomial z.val (P.α (Fin.castAdd s 0))) = 1
          rw [monomial_value]
          have hz : ∀ l, vrv (z.val l) = 1 := P.Z_subset z.property
          simp [monomial, hz]
        a := fun _ => P.a (Fin.castAdd s 0)
        a_const := fun _ s₁ hs₁ s₂ hs₂ => by
          have h1 : monomial s₁ (P.a (Fin.castAdd s 0)) = ratVal 1 := by
            simpa only [PNat.val_ofNat, Nat.cast_one, one_smul] using hs₁.2.1
          have h2 : monomial s₂ (P.a (Fin.castAdd s 0)) = ratVal 1 := by
            simpa only [PNat.val_ofNat, Nat.cast_one, one_smul] using hs₂.2.1
          exact h1.trans h2.symm }
    let P_L : PreparedPiece :=
      { m := P.m
        k := P.k
        Z := P.Z
        Z_subset := P.Z_subset
        E := E_L
        E_nonempty := hne_L
        E_poly := rationalPolyhedral_of_definable_S (chartValueSet_definable_S P m hI)
        J := 1
        h := fun _ => gammaGroundRVUnitRectangularMonomialMap P.Z
          (fun _ : Fin 1 => (m : ℤ) • P.α (Fin.castAdd s 0))
        h_residue := fun _ z => by
          change vrv (monomial z.val ((m : ℤ) • P.α (Fin.castAdd s 0))) = 1
          rw [monomial_value]
          have hz : ∀ l, vrv (z.val l) = 1 := P.Z_subset z.property
          simp [monomial, hz]
        a := fun _ => (m : ℤ) • P.a (Fin.castAdd s 0)
        a_const := fun _ s₁ hs₁ s₂ hs₂ => hs₁.2.1.trans hs₂.2.1.symm }
    have hV_R_prep : V_R.carrier =
        {x | x ∈ P_R.carrier ∧ (P_R.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
      rw [hV_R']
      ext x
      simp only [Set.mem_ofPred_eq, PreparedPiece.carrier, PreparedPiece.H, P_R]
      change (P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E_R ∧
          (monomial (P.zPart x) (((1 : ℕ+) : ℤ) • P.α (Fin.castAdd s 0)) *
            monomial (P.uPart x) (((1 : ℕ+) : ℤ) • P.a (Fin.castAdd s 0))).val = rvScalarT 1) ↔
        ((P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E_R) ∧
          (if hz : P.zPart x ∈ P.Z.carrier then
            monomial (P.zPart x) (P.α (Fin.castAdd s 0)) *
              monomial (P.uPart x) (P.a (Fin.castAdd s 0))
            else 1).val = rvScalarT 1)
      simp only [PNat.val_ofNat, Nat.cast_one, one_smul]
      constructor
      · rintro ⟨hz, hu, hEq⟩
        exact ⟨⟨hz, hu⟩, by simp only [hz, ↓reduceDIte]; exact hEq⟩
      · rintro ⟨⟨hz, hu⟩, hEq⟩
        simp only [hz, ↓reduceDIte] at hEq
        exact ⟨hz, hu, hEq⟩
    have hV_L_prep : V_L.carrier =
        {x | x ∈ P_L.carrier ∧ (P_L.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
      rw [hV_L']
      ext x
      simp only [Set.mem_ofPred_eq, PreparedPiece.carrier, PreparedPiece.H, P_L]
      change (P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E_L ∧
          (monomial (P.zPart x) ((m : ℤ) • P.α (Fin.castAdd s 0)) *
            monomial (P.uPart x) ((m : ℤ) • P.a (Fin.castAdd s 0))).val = rvScalarT 1) ↔
        ((P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E_L) ∧
          (if hz : P.zPart x ∈ P.Z.carrier then
            monomial (P.zPart x) ((m : ℤ) • P.α (Fin.castAdd s 0)) *
              monomial (P.uPart x) ((m : ℤ) • P.a (Fin.castAdd s 0))
            else 1).val = rvScalarT 1)
      constructor
      · rintro ⟨hz, hu, hEq⟩
        exact ⟨⟨hz, hu⟩, by simp only [hz, ↓reduceDIte]; exact hEq⟩
      · rintro ⟨⟨hz, hu⟩, hEq⟩
        simp only [hz, ↓reduceDIte] at hEq
        exact ⟨hz, hu, hEq⟩
    obtain ⟨Xhe, hr1, hw1, hdom1⟩ := corollary_4_3_exists P_R rfl e
    obtain ⟨Xhme, hr2, hw2, hdom2⟩ := corollary_4_3_exists P_L rfl (m * e)
    have hEval_R : ThetaEquiv (Eb S_context (rvModPClass X_R)) =
        (chiOf S_base E_R : KMuHatVar) * dcClass Xhe * torusVar ^ (P.k - 1) :=
      corollary_4_3 P_R rfl
        (fun s₀ hs₀ => by simpa only [PNat.val_ofNat, Nat.cast_one, one_smul] using hs₀.2.1)
        e a₀ ha_eq ha₀ 1 one_ne_zero V_R hV_R_prep X_R eX_R Xhe hr1 hw1 hdom1
    have ha_L : P_L.a ⟨0, Nat.zero_lt_one⟩ = ((m * e : ℕ+) : ℤ) • a₀ := by
      change (m : ℤ) • P.a (Fin.castAdd s 0) = _
      rw [ha_eq, smul_smul, PNat.mul_coe, Nat.cast_mul]
    have hEval_L : ThetaEquiv (Eb S_context (rvModPClass X_L)) =
        (chiOf S_base E_L : KMuHatVar) * dcClass Xhme * torusVar ^ (P.k - 1) :=
      corollary_4_3 P_L rfl (fun s₀ hs₀ => hs₀.2.1) (m * e) a₀ ha_L ha₀
        1 one_ne_zero V_L hV_L_prep X_L eX_L Xhme hr2 hw2 hdom2
    have hRmK : Rm m (dcClass Xhe) = dcClass Xhme :=
      rmKummer_dcClass_eq m e P_R P_L rfl (fun _ => Iff.rfl)
        ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (P.α (Fin.castAdd s 0))
        (fun _ => rfl) (fun _ => rfl) Xhe Xhme hr1 hr2 hw1 hw2 hdom1 hdom2
    calc ThetaEquiv (Eb S_context (rvModPClass X_L))
        = (chiOf S_base E_L : KMuHatVar) * dcClass Xhme * torusVar ^ (P.k - 1) := hEval_L
      _ = (chiOf S_base E_R : KMuHatVar) * (Rm m (dcClass Xhe) * torusVar ^ (P.k - 1)) := by
          rw [chiOf_chartValueSet_scale P I hI m, hRmK, mul_assoc]
      _ = chiOf S_base E_R • Rm m (dcClass Xhe * torusVar ^ (P.k - 1)) := by
          rw [zsmul_eq_mul, Rm_mul_torusVar_pow]
      _ = Rm m (chiOf S_base E_R • (dcClass Xhe * torusVar ^ (P.k - 1))) := (map_zsmul (Rm m) _ _).symm
      _ = Rm m (ThetaEquiv (Eb S_context (rvModPClass X_R))) := by
          rw [hEval_R, zsmul_eq_mul, mul_assoc]
  · have hne_L : ¬ E_L.Nonempty := by
      rintro ⟨s', hs'⟩
      exact hne_R ⟨scaleVec m s', (mem_chartValueSet_iff_scaleVec P I m s').mp hs'⟩
    have hXL_empty : X_L.domain.carrier = ∅ := by
      ext x
      refine ⟨fun hx => ?_, False.elim⟩
      let v : V_L := eX_L.map ⟨x, hx⟩
      have hv := (Set.ext_iff.mp hV_L' v.val).mp v.property
      exact hne_L ⟨_, hv.2.1⟩
    have hXR_empty : X_R.domain.carrier = ∅ := by
      ext x
      refine ⟨fun hx => ?_, False.elim⟩
      let v : V_R := eX_R.map ⟨x, hx⟩
      have hv := (Set.ext_iff.mp hV_R' v.val).mp v.property
      exact hne_R ⟨_, hv.2.1⟩
    rw [rvModPClass, rvModPClass, AllExponent.Section2.rvClass, AllExponent.Section2.rvClass,
      gammaGroundRVSemiringClass_of_empty X_L hXL_empty,
      gammaGroundRVSemiringClass_of_empty X_R hXR_empty,
      map_zero, map_zero, map_zero, map_zero, map_zero]

/-! ## Part (A): chart decomposition over `ℂ` with cone value sets -/

private theorem definable_S_of_C {k : ℕ} (sn : Fin k → SortTag) (A : Set (Fin k → 𝕌))
    (hA : DefinableOverBase C_base sn A) :
    DefinableOverBase S_base sn A :=
  hA.eliminate_definable_params
    (fun _ ha => (subset_closureBase S_base).1 (Remark815.CC_sub_real ambient ha))
    (fun _ h => h.elim)

private def prependEmptyVFC (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q C_base.real)
      (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) C_base.real) :=
  ((universalEmptyVFMap Q C_base.real).pair (Map.id (DefSet.univ Q C_base.real))).toUniv

private theorem emptyVF_prod_eta {T : Type} (q : (Fin 0 → VFU) × T) :
    (Fin.elim0, q.2) = q :=
  Prod.ext (Subsingleton.elim _ _) rfl

private def emptyVFSliceC {Q : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc C_base ((rawVFSpace (M := 𝕌) 0).prod Q)) :
    GammaGroundDefSet ambient.hc C_base Q :=
  ⟨{q | (Fin.elim0, q) ∈ D.carrier}, D.definable.preimage (prependEmptyVFC Q)⟩

private def emptyVFSliceMapC {Q R : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc C_base ((rawVFSpace (M := 𝕌) 0).prod Q))
    (f : ((rawVFSpace (M := 𝕌) 0).prod Q).Carrier → R.Carrier)
    (hf : GammaGroundDefinable ambient.hc C_base (((rawVFSpace (M := 𝕌) 0).prod Q).prod R)
      {z | z.1 ∈ D.carrier ∧ f z.1 = z.2}) :
    GammaGroundMap (emptyVFSliceC D) (GammaGroundDefSet.univ ambient.hc C_base R) where
  toFun u := ⟨f (Fin.elim0, u.val), Set.mem_univ _⟩
  graph_definable := by
    apply (hf.preimage (Map.prodUnivMap (prependEmptyVFC Q) (Map.id (DefSet.univ R C_base.real)))).congr
    intro z
    change ((Fin.elim0, z.1) ∈ D.carrier ∧ f (Fin.elim0, z.1) = z.2) ↔ _
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨hu ▸ u.property, hu ▸ he⟩

private theorem transferredMixedBijectionC_val {a b c d : ℕ}
    {X : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) a b)}
    {Y : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) c d)}
    (f : GammaGroundBijection X Y) (x : sortedTransferMixedDomain definable_S_of_C X) :
    ((sortedTransferMixedBijection definable_S_of_C f).map x).val =
      (f.map ⟨x.val, x.property⟩).val := by
  change ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y)).symm
    (nativeMixedDomainEquiv Y (f.map ((nativeMixedDomainEquiv X).symm
      (nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C X) x))))).val = _
  rw [show nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C X) x =
    nativeMixedDomainEquiv X ⟨x.val, x.property⟩ from rfl, Equiv.symm_apply_apply]
  change ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y)).symm
    ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y))
      ⟨_, (f.map ⟨x.val, x.property⟩).property⟩)).val = _
  rw [Equiv.symm_apply_apply]

open Section3RVCodeBridge in
private def rvLabelCToS {k e : ℕ}
    {U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) k)}
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    GammaGroundMap (sortedTransferRVDomain definable_S_of_C U)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :=
  (mapOfRaw (rawDomain U) (definable_S_of_C _ _ (rawDomain_definable U)) (rawMap f)
    (definable_S_of_C _ _ (rawMap_definable f)) (by
      rintro _ ⟨u, hu, rfl⟩ i
      rw [rawMap_apply f ⟨u, hu⟩]
      exact ((f ⟨u, hu⟩).val i).property)).comp
    (sortedTransferRVRawBijection definable_S_of_C U).map

open Section3RVCodeBridge in
private theorem rvLabelCToS_val {k e : ℕ}
    {U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) k)}
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (u : sortedTransferRVDomain definable_S_of_C U) :
    (rvLabelCToS f u).val = (f ⟨u.val, u.property⟩).val := by
  apply rvValues_injective
  exact rawMap_apply f ⟨u.val, u.property⟩

private theorem valueLiftsC {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver C_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
      (part : Fin N → GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
      (hpart : ∀ i, (part i).carrier ⊆ A.carrier)
      (f : ∀ i, GammaGroundBijection (part i) (gammaGroundObjectLift (U i))),
      (∀ i j, i ≠ j → Disjoint (part i).carrier (part j).carrier) ∧
      (∀ x, x ∈ A.carrier ↔ ∃ i, x ∈ (part i).carrier) ∧
      ∀ i (a : part i), ∃ u : (U i).domain, u.val = ((f i).map a).val.2 ∧
        (label i u).val = (ρ ⟨a.val, hpart i a.property⟩).val := by
  let sourceProj := universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawMixedSpace m 0) C_base.real
  let paramA : GammaGroundDefSet ambient.hc C_base (AllExponent.Section3.paramMixedSpace 0 m 0) :=
    ⟨{x | x.2 ∈ A.carrier}, A.definable.preimage sourceProj⟩
  let forgetParam : GammaGroundMap paramA A :=
    GammaGroundMap.ofGlobal paramA A sourceProj (fun x => x.property)
  obtain ⟨N, pieces, hdisjoint, hcover⟩ := AllExponent.Section3.lemma_3_2_C paramA (ρ.comp forgetParam)
  let F (i : Fin N) := (pieces i).family
  let part (i : Fin N) := emptyVFSliceC (pieces i).piece
  have hpart (i : Fin N) : (part i).carrier ⊆ A.carrier :=
    fun _ hx => (pieces i).piece_subset hx
  let volume (i : Fin N) :=
    emptyVFSliceMapC (R := rawRVSpace (F i).k) (F i).domain (F i).volume (F i).volume_definable
  let U (i : Fin N) : RVObjectOver C_base (F i).k :=
    { arity := (F i).arity
      domain := emptyVFSliceC (F i).domain
      volume := volume i
      finite := fun y => by
        apply (((F i).volume_finite Fin.elim0 y.val).preimage Subtype.val_injective.injOn).subset
        intro u hu
        exact ⟨u.property, congrArg Subtype.val hu⟩
      nonzero := fun u j => (F i).volume_ne_zero _ u.property j }
  let label (i : Fin N) :=
    emptyVFSliceMapC (R := rawRVSpace e) (F i).domain (F i).label (F i).label_definable
  have hlift (i : Fin N) (q : (rawMixedSpace (M := 𝕌) (F i).k (F i).arity).Carrier) :
      q ∈ (gammaGroundObjectLift (U i)).carrier ↔ (Fin.elim0, q) ∈ (F i).liftCarrier := by
    constructor
    · rintro ⟨u, hu, he⟩
      change (Fin.elim0, q.2) ∈ (F i).domain.carrier ∧
        (F i).volume (Fin.elim0, q.2) = DiamondIntegral.Section2.tupleRV 𝕌 q.1
      rw [← hu]
      exact ⟨u.property, he⟩
    · rintro ⟨hu, he⟩
      exact ⟨⟨q.2, hu⟩, rfl, he⟩
  let liftMap (i : Fin N) : GammaGroundMap (part i) (gammaGroundObjectLift (U i)) := by
    let Q := rawMixedSpace (M := 𝕌) (F i).k (F i).arity
    let R := (rawVFSpace (M := 𝕌) 0).prod Q
    let f := emptyVFSliceMapC (R := R) (pieces i).piece (pieces i).map (pieces i).map_definable
    let proj := GammaGroundMap.ofGlobal (GammaGroundDefSet.univ ambient.hc C_base R)
      (GammaGroundDefSet.univ ambient.hc C_base Q)
      (universalProductSnd (rawVFSpace (M := 𝕌) 0) Q C_base.real) (fun _ => Set.mem_univ _)
    refine (proj.comp f).corestrict ?_
    intro x
    apply (hlift i _).mpr
    change (Fin.elim0, ((pieces i).map (Fin.elim0, x.val)).2) ∈ (F i).liftCarrier
    rw [emptyVF_prod_eta, ← (pieces i).map_image]
    exact ⟨(Fin.elim0, x.val), x.property, rfl⟩
  have liftMap_val (i : Fin N) (x : part i) :
      (liftMap i x).val = ((pieces i).map (Fin.elim0, x.val)).2 := rfl
  let bij (i : Fin N) : GammaGroundBijection (part i) (gammaGroundObjectLift (U i)) :=
    { map := liftMap i
      bijective := by
        constructor
        · intro x x' hx
          have hs := congrArg Subtype.val hx
          rw [liftMap_val, liftMap_val] at hs
          have hmap := Prod.ext (Subsingleton.elim _ _) hs
          exact Subtype.ext (congrArg Prod.snd ((pieces i).map_injOn x.property x'.property hmap))
        · intro q
          have hq := (hlift i q.val).mp q.property
          rw [← (pieces i).map_image] at hq
          obtain ⟨x, hx, hmap⟩ := hq
          have hx' : (Fin.elim0, x.2) ∈ (pieces i).piece.carrier := by
            rwa [emptyVF_prod_eta]
          refine ⟨⟨x.2, hx'⟩, Subtype.ext ?_⟩
          rw [liftMap_val]
          change ((pieces i).map (Fin.elim0, x.2)).2 = q.val
          rw [emptyVF_prod_eta, hmap] }
  refine ⟨N, fun i => (F i).k, U, label, part, hpart, bij, ?_, ?_, ?_⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdisjoint i j hne) hi hj
  · intro x
    change (Fin.elim0, x) ∈ paramA.carrier ↔ ∃ i, (Fin.elim0, x) ∈ (pieces i).piece.carrier
    rw [← hcover, Set.mem_iUnion]
  · intro i x
    have hq := (hlift i _).mp (liftMap i x).property
    refine ⟨⟨(liftMap i x).val.2, hq.1⟩, rfl, ?_⟩
    have he := ((pieces i).map_label (Fin.elim0, x.val) x.property).symm
    have hparam := emptyVF_prod_eta ((pieces i).map (Fin.elim0, x.val))
    change (F i).label (Fin.elim0, (liftMap i x).val.2) = _
    rw [liftMap_val]
    exact (congrArg (fun q => (F i).label (q.1, q.2.2)) hparam).trans he

private def valueLiftCutC {d e : ℕ} (U : RVObjectOver C_base d)
    (label : GammaGroundMap U.domain (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) : RVObjectOver S_base d :=
  (sortedTransferRVObject definable_S_of_C U).restrict
    ((rvLabelCToS label).preimage T) ((rvLabelCToS label).preimage_subset T)

private theorem valueLiftsC_volume {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver C_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))),
      (∀ i u j, (label i u).val j ≠ 0) ∧
      ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
        (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)),
        (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
        VolObj (vfSetObject D) =
          ∑ i, ThetaEquiv (Eb S_context (rvModPClass (valueLiftCutC (U i) (label i) T))) := by
  obtain ⟨N, d, U, label, part, hpart, bij, hdis, hcov, hlabel⟩ := valueLiftsC A ρ
  refine ⟨N, d, U, label, ?_, ?_⟩
  · intro i u j
    obtain ⟨y, hy⟩ := DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) ((U i).volume u).val
    let q : gammaGroundObjectLift (U i) := ⟨(y, u.val), u, rfl, hy.symm⟩
    obtain ⟨a, ha⟩ := (bij i).bijective.2 q
    obtain ⟨u', hu', hlabel'⟩ := hlabel i a
    rw [ha] at hu'
    have hu : u' = u := Subtype.ext hu'
    exact hu ▸ (congrFun hlabel' j ▸ hρ ⟨a.val, hpart i a.property⟩ j)
  intro T D hD
  let X (i : Fin N) := valueLiftCutC (U i) (label i) T
  let V (i : Fin N) := (X i).domain
  have hV (i : Fin N) : (V i).carrier ⊆ (U i).domain.carrier :=
    (rvLabelCToS (label i)).preimage_subset T
  have hV_mem (i : Fin N) (u : (U i).domain) :
      u.val ∈ (V i).carrier ↔ (label i u).val ∈ T.carrier := by
    constructor
    · rintro ⟨u', hu, hv⟩
      rwa [rvLabelCToS_val, show (⟨u'.val, u'.property⟩ : (U i).domain) = u from Subtype.ext hu] at hv
    · intro hu
      exact ⟨⟨u.val, u.property⟩, rfl, (rvLabelCToS_val (label i) ⟨u.val, u.property⟩).symm ▸ hu⟩
  have hvolume (i : Fin N) (u : V i) :
      ((X i).volume u).val = ((U i).volume ⟨u.val, hV i u.property⟩).val :=
    sortedTransferRVVolume_value definable_S_of_C (U i) ⟨u.val, hV i u.property⟩
  have hlift (i : Fin N) (q : (rawMixedSpace (M := 𝕌) (d i) (U i).arity).Carrier) :
      q ∈ (liftRV (X i)).domain.carrier ↔
        q ∈ (gammaGroundObjectLift (U i)).carrier ∧ q.2 ∈ (V i).carrier := by
    constructor
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨⟨u.val, hV i u.property⟩, hu, (hvolume i u).symm.trans hv⟩, hu ▸ u.property⟩
    · rintro ⟨⟨u, hu, hv⟩, hq⟩
      have huV : u.val ∈ (V i).carrier := hu.symm ▸ hq
      exact ⟨⟨u.val, huV⟩, hu, (hvolume i ⟨u.val, huV⟩).trans hv⟩
  have hmem (i : Fin N) (a : part i) :
      a.val ∈ D.carrier ↔ ((bij i).map a).val.2 ∈ (V i).carrier := by
    obtain ⟨u, hu, he⟩ := hlabel i a
    rw [← hu, hV_mem, he, hD]
    constructor
    · rintro ⟨a', ha', hT⟩
      have ha : a' = ⟨a.val, hpart i a.property⟩ := Subtype.ext ha'
      rwa [ha] at hT
    · exact fun hT => ⟨⟨a.val, hpart i a.property⟩, rfl, hT⟩
  let f (i : Fin N) := sortedTransferMixedBijection definable_S_of_C (bij i)
  let piece (i : Fin N) := (f i).inverseImage (liftRV (X i)).domain
  have hpiece (i : Fin N) (x : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
      x ∈ (piece i).carrier ↔ x ∈ (part i).carrier ∧ x ∈ D.carrier := by
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h := ((hlift i _).mp ha).2
      rw [transferredMixedBijectionC_val (bij i) a] at h
      exact ⟨a.property, (hmem i ⟨a.val, a.property⟩).mpr h⟩
    · rintro ⟨hp, hx⟩
      let a : sortedTransferMixedDomain definable_S_of_C (part i) := ⟨x, hp⟩
      refine ⟨a, rfl, (hlift i _).mpr ⟨((f i).map a).property, ?_⟩⟩
      rw [show ((f i).map a).val = _ from transferredMixedBijectionC_val (bij i) a]
      exact (hmem i ⟨x, hp⟩).mp hx
  have hdisjoint (i j : Fin N) (hne : i ≠ j) : Disjoint (piece i).carrier (piece j).carrier :=
    Set.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (hdis i j hne) ((hpiece i x).mp hi).1 ((hpiece j x).mp hj).1
  have hcover (x : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
      x ∈ D.carrier ↔ ∃ i, x ∈ (piece i).carrier := by
    constructor
    · intro hx
      obtain ⟨a, ha, _⟩ := (hD x).mp hx
      obtain ⟨i, hi⟩ := (hcov x).mp (ha ▸ a.property)
      exact ⟨i, (hpiece i x).mpr ⟨hi, hx⟩⟩
    · rintro ⟨i, hi⟩
      exact ((hpiece i x).mp hi).2
  have hint : hkIntegral S_context (vfClass (vfSetObject D)) = ∑ i, rvModPClass (X i) := by
    change hkIntegral S_context (nativeVFClass (vfSetObject D)) = _
    rw [nativeVFClass_finite_partition (vfSetObject D) piece hdisjoint hcover, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let fi := (f i).restrictTarget (liftRV (X i)).domain (fun q hq => ((hlift i q).mp hq).1)
    rw [nativeVFClass_bijection _ (liftRV (X i)) fi]
    exact hkIntegral_lift S_context (X i)
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, map_sum, map_sum]
  rfl

private def zeroExtendGlobalMap (S : Set 𝕌) {K M : ℕ} (e : Fin K ↪o Fin M) :
    Map (DefSet.univ (rawRVUnitSpace (M := 𝕌) K) S)
      (DefSet.univ (rawRVSpace (M := 𝕌) M) S) := by
  let F : (Fin K → 𝕌) → (Fin M → 𝕌) := fun z i =>
    if h : ∃ j : Fin K, e j = i then z (Classical.choose h) else iRVZero
  have hFdef : S.DefinableMap LRV F := by
    intro i
    by_cases h : ∃ j : Fin K, e j = i
    · have hEq : (fun z : Fin K → 𝕌 => F z i) = (fun z => z (Classical.choose h)) := by
        funext z
        simp only [F, h, ↓reduceDIte]
      rw [hEq]
      exact Set.DefinableFun.proj LRV (i := Classical.choose h)
    · have hEq : (fun z : Fin K → 𝕌 => F z i) = (fun _ => iRVZero) := by
        funext z
        simp only [F, h, ↓reduceDIte]
      rw [hEq]
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvZero)).comp
          (show S.DefinableMap LRV (fun _ : Fin K → 𝕌 => Fin.elim0) from fun k => k.elim0)
  have hCode (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
      F c.val = rvValues (zeroExtend e ((rawRVUnitSpace (M := 𝕌) K).decode c)) := by
    have hdec := rvUnitValues_decode c
    funext i
    by_cases h : ∃ j : Fin K, e j = i
    · simp only [F, h, ↓reduceDIte, rvValues]
      let j₀ := Classical.choose h
      have hj₀ : e j₀ = i := Classical.choose_spec h
      have hze : zeroExtend e ((rawRVUnitSpace (M := 𝕌) K).decode c) i =
          (((rawRVUnitSpace (M := 𝕌) K).decode c j₀ : RVU) : RV0U) := by
        rw [← hj₀, zeroExtend_apply_emb]
      rw [hze]
      exact (congrFun hdec j₀).symm
    · simp only [F, h, ↓reduceDIte, rvValues]
      rw [zeroExtend_apply_of_notMem e _ (fun hi => h hi)]
      exact RVOperations.zero_val.symm
  have hdom (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
      F c.val ∈ (rawRVSpace (M := 𝕌) M).domain := by
    change F c.val ∈ Set.range rvValues
    rw [hCode c]
    exact Set.mem_range_self _
  refine Map.ofCodes _ (zeroExtend e) F hFdef hdom ?_
  intro c
  apply rvValues_injective
  exact ((Space.ofEmbedding_decode rvValues rvValues_injective (rawRVSpace M).domain_definable _)).trans (hCode c)

private theorem eb_eq_native {d : ℕ} (U : RVObjectOver S_base d) :
    Eb S_context (rvModPClass U) =
      nativeGroundRVEvaluation S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
        S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
        S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
        (Section3RVClassCuts.ordinaryClass U) := rfl

private theorem cone_chart_partition {d e : ℕ} (U₀ : RVObjectOver C_base d)
    (ρ : GammaGroundMap U₀.domain
      (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ u i, (ρ u).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ConeChart e), ∀
      (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
      (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) U₀.arity))
      (hA : A.carrier ⊆ (sortedTransferRVObject definable_S_of_C U₀).domain.carrier)
      (_ : ∀ x, x ∈ A.carrier ↔ ∃ u : U₀.domain, u.val = x ∧ (ρ u).val ∈ T.carrier),
      ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
        (X : Fin N → RVObjectOver S_base d),
        (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
        (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
          (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
          (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
        ThetaEquiv (Eb S_context (rvModPClass
          ((sortedTransferRVObject definable_S_of_C U₀).restrict A hA))) =
          ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, K, f, Q, hD, hG, hd, hc⟩ := lemma_3_3_RV0 U₀.domain ρ
  have hw (i : Fin N) (j : Fin e) : ∃ l, f i l = Fin.natAdd U₀.arity j := by
    obtain ⟨y, hy⟩ := (Q i).nonempty
    have hyG : zeroExtend (f i) y ∈ graphSet0 U₀.domain ρ := by
      rw [← hc]
      exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
    obtain ⟨u, hu⟩ := hyG
    by_contra hn
    have he := congrFun hu (Fin.natAdd U₀.arity j)
    rw [zeroExtend_apply_of_notMem _ _ hn, Fin.append_right] at he
    exact hρ u j he.symm
  let w (i : Fin N) (j : Fin e) := Classical.choose (hw i j)
  have hw' (i : Fin N) (j : Fin e) : f i (w i j) = Fin.natAdd U₀.arity j :=
    Classical.choose_spec (hw i j)
  choose α a ha using fun (i : Fin N) (j : Fin e) => (Q i).coord (w i j)
  let P (i : Fin N) : ConeChart e :=
    ⟨(Q i).resArity, (Q i).valArity, (Q i).Z, (Q i).Z_subset, (Q i).D, hD i, α i, a i⟩
  refine ⟨N, P, ?_⟩
  intro T A hA hU
  let U := (sortedTransferRVObject definable_S_of_C U₀).restrict A hA
  have hgraph (i : Fin N) {y : Fin (K i) → RVU} (hy : y ∈ (Q i).carrier.carrier) :
      ∃ u : U₀.domain, zeroExtend (f i) y = Fin.append u.val (ρ u).val := by
    show zeroExtend (f i) y ∈ graphSet0 U₀.domain ρ
    rw [← hc]
    exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
  let G (i : Fin N) := sortedTransferRVDomain definable_S_of_C
    (⟨zeroExtend (f i) '' (Q i).carrier.carrier, hG i⟩ :
      GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) (U₀.arity + e)))
  let F (i : Fin N) := zeroExtendGlobalMap S_base.real (f i)
  let left := (rvSelectCoordinates (Fin.castAdd e)
    (DefSet.univ (rawRVSpace (M := 𝕌) (U₀.arity + e)) S_base.real))
  let right := (rvSelectCoordinates (Fin.natAdd U₀.arity)
    (DefSet.univ (rawRVSpace (M := 𝕌) (U₀.arity + e)) S_base.real))
  let Y (i : Fin N) : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (K i)) :=
    ⟨{y | y ∈ (Q i).carrier.carrier ∧ (zeroExtend (f i) y ∘ Fin.natAdd U₀.arity) ∈ T.carrier}, by
      apply (((G i).definable.preimage (F i)).inter (T.definable.preimage (right.comp (F i)))).congr
      intro y
      change ((zeroExtend (f i) y ∈ (G i).carrier) ∧ _) ↔ _
      suffices (zeroExtend (f i) y ∈ (G i).carrier) ↔ y ∈ (Q i).carrier.carrier by
        exact and_congr_left' this
      change (∃ z ∈ (Q i).carrier.carrier, zeroExtend (f i) z = zeroExtend (f i) y) ↔ _
      exact ⟨fun ⟨z, hz, hz'⟩ => (zeroExtend_injective (f i) hz') ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩⟩
  let g (i : Fin N) : GammaGroundMap (Y i)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) U₀.arity)) :=
    GammaGroundMap.ofGlobal _ _ (left.comp (F i)) (fun _ => Set.mem_univ _)
  have hg (i : Fin N) (y : Y i) :
      ∃ u : U₀.domain, (g i y).val = u.val ∧ (ρ u).val ∈ T.carrier ∧
        zeroExtend (f i) y.val = Fin.append u.val (ρ u).val := by
    obtain ⟨u, hu⟩ := hgraph i y.property.1
    have hleft : (g i y).val = u.val := by
      change zeroExtend (f i) y.val ∘ Fin.castAdd e = u.val
      funext j
      simp [Function.comp_apply, hu]
    have hright := y.property.2
    change zeroExtend (f i) y.val ∘ Fin.natAdd U₀.arity ∈ T.carrier at hright
    rw [hu, show Fin.append u.val (ρ u).val ∘ Fin.natAdd U₀.arity = (ρ u).val from
      funext (Fin.append_right u.val (ρ u).val)] at hright
    exact ⟨u, hleft, hright, hu⟩
  have hgi (i : Fin N) : Function.Injective (g i) := by
    intro y z hyz
    obtain ⟨u, hu, -, huy⟩ := hg i y
    obtain ⟨v, hv, -, hvz⟩ := hg i z
    have huv : u = v := Subtype.ext (hu.symm.trans ((congrArg Subtype.val hyz).trans hv))
    subst v
    exact Subtype.ext (zeroExtend_injective (f i) (huy.trans hvz.symm))
  have hcov (x : Fin U₀.arity → RV0U) :
      x ∈ U.domain.carrier ↔ ∃ i, x ∈ (g i).image.carrier := by
    constructor
    · intro hx
      obtain ⟨u, rfl, hu⟩ := (hU x).mp hx
      have hmem : Fin.append u.val (ρ u).val ∈ graphSet0 U₀.domain ρ := ⟨u, rfl⟩
      rw [← hc] at hmem
      obtain ⟨i, y, hy, he⟩ := Set.mem_iUnion.mp hmem
      have hyT : zeroExtend (f i) y ∘ Fin.natAdd U₀.arity ∈ T.carrier := by
        rw [he, show Fin.append u.val (ρ u).val ∘ Fin.natAdd U₀.arity = (ρ u).val from
          funext (Fin.append_right u.val (ρ u).val)]
        exact hu
      refine ⟨i, ⟨y, hy, hyT⟩, ?_⟩
      change zeroExtend (f i) y ∘ Fin.castAdd e = u.val
      rw [he]
      exact funext (Fin.append_left u.val (ρ u).val)
    · rintro ⟨i, y, rfl⟩
      obtain ⟨u, hu, huT, -⟩ := hg i y
      exact (hU _).mpr ⟨u, hu.symm, huT⟩
  have hdis (i j : Fin N) (hij : i ≠ j) :
      Disjoint (g i).image.carrier (g j).image.carrier := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy⟩ ⟨z, hz⟩
    obtain ⟨u, hu, -, huy⟩ := hg i y
    obtain ⟨v, hv, -, hvz⟩ := hg j z
    have huv : u = v := Subtype.ext (hu.symm.trans (hy.trans (hz.symm.trans hv)))
    subst v
    exact Set.disjoint_left.mp (hd i j hij) ⟨y.val, y.property.1, huy⟩ ⟨z.val, z.property.1, hvz⟩
  let X (i : Fin N) := U.restrict (g i).image (fun x hx => (hcov x).mpr ⟨i, hx⟩)
  let M (i : Fin N) : Matrix (Fin ((P i).m + (P i).k)) (Fin (K i)) ℤ :=
    fun j => Fin.addCases (fun l => (Q i).basis (.inl l)) (fun l => (Q i).basis (.inr l)) j
  let q (i : Fin N) := gammaGroundRVUnitRectangularMonomialMap (Y i) (M i)
  have hq (i : Fin N) (y : Y i) :
      (q i y).val = Fin.append (fun l => monomial y.val ((Q i).basis (.inl l)))
        (fun l => monomial y.val ((Q i).basis (.inr l))) := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left]
      change monomial y.val (M i (Fin.castAdd (P i).k l)) = _
      rw [show M i (Fin.castAdd (P i).k l) = (Q i).basis (.inl l) from Fin.addCases_left l]
    · rw [Fin.append_right]
      change monomial y.val (M i (Fin.natAdd (P i).m l)) = _
      rw [show M i (Fin.natAdd (P i).m l) = (Q i).basis (.inr l) from Fin.addCases_right l]
  have hqi (i : Fin N) : Function.Injective (q i) := by
    intro y z he
    have hv := congrArg Subtype.val he
    rw [hq, hq] at hv
    apply Subtype.ext
    funext j
    obtain ⟨b, c, hbc⟩ := (Q i).coord j
    rw [hbc y.val y.property.1, hbc z.val z.property.1]
    congr 1
    · congr 1
      funext l
      exact (Fin.append_left _ _ l).symm.trans
        ((congrFun hv (Fin.castAdd (P i).k l)).trans (Fin.append_left _ _ l))
    · congr 1
      funext l
      exact (Fin.append_right _ _ l).symm.trans
        ((congrFun hv (Fin.natAdd (P i).m l)).trans (Fin.append_right _ _ l))
  refine ⟨fun i => (q i).image, X, fun i => ?_, fun i => ?_, ?_⟩
  · exact ⟨(show GammaGroundBijection (Y i) (q i).image from
      ⟨(q i).toImage, (q i).toImage_bijective (hqi i)⟩).comp
      (show GammaGroundBijection (Y i) (g i).image from
        ⟨(g i).toImage, (g i).toImage_bijective (hgi i)⟩).symm⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy := y.property
      have hm : ((fun l => monomial y.val ((Q i).basis (.inl l))),
          (fun l => monomial y.val ((Q i).basis (.inr l)))) ∈ (Q i).Z.carrier ×ˢ sharp (Q i).D := by
        rw [← (Q i).image]
        exact ⟨y.val, hy.1, rfl⟩
      change (P i).zPart (q i y).val ∈ (P i).Z.carrier ∧
        (fun j => vrv ((P i).uPart (q i y).val j)) ∈ (P i).D ∧
        (fun j => ((P i).coord j (q i y).val : RV0U)) ∈ T.carrier
      rw [hq]
      refine ⟨?_, ?_, ?_⟩
      · simpa [ConeChart.zPart, P, Function.comp_def] using hm.1
      · simpa [ConeChart.uPart, P, sharp, Function.comp_def] using hm.2
      · convert hy.2 using 1
        funext j
        change ((P i).coord j _ : RV0U) = zeroExtend (f i) y.val (Fin.natAdd U₀.arity j)
        rw [← hw' i j, zeroExtend_apply_emb, ha i j y.val hy.1]
        simp [ConeChart.coord, ConeChart.zPart, ConeChart.uPart, P, Function.comp_def]
    · intro hx
      obtain ⟨hz, hu, ht⟩ := hx
      have hm : ((P i).zPart x, (P i).uPart x) ∈ (Q i).Z.carrier ×ˢ sharp (Q i).D :=
        ⟨hz, hu⟩
      rw [← (Q i).image] at hm
      obtain ⟨y, hy, he⟩ := hm
      have hx' : Fin.append (fun l => monomial y ((Q i).basis (.inl l)))
          (fun l => monomial y ((Q i).basis (.inr l))) = x := by
        have h₁ : (fun l => monomial y ((Q i).basis (.inl l))) = (P i).zPart x :=
          congrArg Prod.fst he
        have h₂ : (fun l => monomial y ((Q i).basis (.inr l))) = (P i).uPart x :=
          congrArg Prod.snd he
        exact (congrArg₂ Fin.append h₁ h₂).trans Fin.append_castAdd_natAdd
      have hyT : zeroExtend (f i) y ∘ Fin.natAdd U₀.arity ∈ T.carrier := by
        convert ht using 1
        funext j
        change zeroExtend (f i) y (Fin.natAdd U₀.arity j) = ((P i).coord j x : RV0U)
        rw [← hw' i j, zeroExtend_apply_emb, ha i j y hy]
        exact (congrArg (fun t => ((P i).coord j t : RV0U)) hx') ▸
          (by simp [ConeChart.coord, ConeChart.zPart, ConeChart.uPart, P, Function.comp_def])
      exact ⟨⟨y, hy, hyT⟩, (hq i ⟨y, hy, hyT⟩).trans hx'⟩
  · simp only [eb_eq_native]
    rw [← map_sum]
    exact congrArg ThetaEquiv (nativeGroundRVEvaluation_finite_partition S_context.model00
      Section5.GammaQE.gamma_piecewise_rational_affine S_context.uncountable.le S_context.saturated
      ambient.hc S_base S_context.small_real S_context.small_gamma S_context.nontrivial_definable_gamma
      EulerKind.bounded U (fun i => (g i).image) hdis hcov)

private theorem coneCharts_volume {m e : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    (hρ : ∀ a i, (ρ a).val i ≠ 0) :
    ∃ (N : ℕ) (P : Fin N → ConeChart e), ∀
      (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
      (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)),
      (∀ x, x ∈ D.carrier ↔ ∃ a : A, a.val = x ∧ (ρ a).val ∈ T.carrier) →
      ∃ (V : ∀ i, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)))
        (d : Fin N → ℕ) (X : ∀ i, RVObjectOver S_base (d i)),
        (∀ i, Nonempty (GammaGroundBijection (X i).domain (V i))) ∧
        (∀ i, (V i).carrier = {x | (P i).zPart x ∈ (P i).Z.carrier ∧
          (fun j => vrv ((P i).uPart x j)) ∈ (P i).D ∧
          (fun j => ((P i).coord j x : RV0U)) ∈ T.carrier}) ∧
        VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (X i))) := by
  obtain ⟨N, d, U, label, hlabel, hvol⟩ := valueLiftsC_volume A ρ hρ
  choose L P hP using fun i => cone_chart_partition (U i) (label i) (hlabel i)
  let J := Σ i : Fin N, Fin (L i)
  let b : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => P (b j).1 (b j).2, ?_⟩
  intro T D hD
  let cut (i : Fin N) := (rvLabelCToS (label i)).preimage T
  have hcut (i : Fin N) (x : Fin (U i).arity → RV0U) :
      x ∈ (cut i).carrier ↔ ∃ u : (U i).domain, u.val = x ∧ (label i u).val ∈ T.carrier := by
    constructor
    · rintro ⟨u, hu, ht⟩
      exact ⟨⟨u.val, u.property⟩, hu, (rvLabelCToS_val (label i) u) ▸ ht⟩
    · rintro ⟨u, hu, ht⟩
      exact ⟨⟨u.val, u.property⟩, hu, (rvLabelCToS_val (label i) ⟨u.val, u.property⟩).symm ▸ ht⟩
  choose V X hb hc hsum using fun i =>
    hP i T (cut i) ((rvLabelCToS (label i)).preimage_subset T) (hcut i)
  refine ⟨fun j => V (b j).1 (b j).2, fun j => d (b j).1, fun j => X (b j).1 (b j).2,
    fun j => hb (b j).1 (b j).2, fun j => hc (b j).1 (b j).2, ?_⟩
  calc
    VolObj (vfSetObject D) = ∑ i, ThetaEquiv (Eb S_context (rvModPClass (valueLiftCutC (U i) (label i) T))) :=
      hvol T D hD
    _ = ∑ i, ∑ j, ThetaEquiv (Eb S_context (rvModPClass (X i j))) :=
      Finset.sum_congr rfl (fun i _ => hsum i)
    _ = ∑ j : J, ThetaEquiv (Eb S_context (rvModPClass (X j.1 j.2))) := by
      rw [Fintype.sum_sigma]
    _ = _ := (b.sum_comp (fun j => ThetaEquiv (Eb S_context (rvModPClass (X j.1 j.2))))).symm

/-! ## Part (D): assembly (Lemma 6.1 and its `s = 1` specialization) -/

private def rvOfVFMap (B : Base (M := 𝕌)) (k : ℕ) :
    GammaGroundMap (GammaGroundDefSet.univ ambient.hc B (rawVFSpace (M := 𝕌) k))
      (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) k)) :=
  GammaGroundMap.ofGlobal _ _ (universalTupleRVMap B.real k) (fun _ => Set.mem_univ _)

private theorem mem_rvValueTarget_univ (B : Base (M := 𝕌)) {k : ℕ} (r : Fin k → RV0U) :
    r ∈ (rvValueTarget B Set.univ (GammaIntegerFamilies.univ_definable_base B k)).carrier ↔
      ∀ i, r i ≠ 0 := by
  rw [mem_rvValueTarget]
  constructor
  · rintro ⟨t, -, he⟩ i hi
    apply (t i).property
    rw [he i, hi, Values.infinity_eq_zero]
    exact RVOperations.vrv_zero
  · intro h
    exact ⟨fun i => vrv (Units.mk0 (r i) (h i)), Set.mem_univ _, fun _ => rfl⟩

private def rescalingLabels {m s : ℕ}
    (D₀ : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (h : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (φ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) s))) :
    GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) (1 + s))) :=
  gammaGroundRVAppendTargets.comp
    (((rvOfVFMap C_base 1).comp h).pair ((rvOfVFMap C_base s).comp φ))

private theorem rescalingLabels_val_zero {m s : ℕ}
    (D₀ : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (h : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (φ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) s)))
    (a : D₀) :
    (rescalingLabels D₀ h φ a).val (Fin.castAdd s 0) = Section2.rv 𝕌 ((h a).val 0) := by
  change Fin.append (Section2.tupleRV 𝕌 (h a).val) (Section2.tupleRV 𝕌 (φ a).val)
    (Fin.castAdd s (0 : Fin 1)) = _
  exact Fin.append_left _ _ _

private theorem rescalingLabels_val_succ {m s : ℕ}
    (D₀ : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (h : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (φ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) s)))
    (a : D₀) (j : Fin s) :
    (rescalingLabels D₀ h φ a).val (Fin.natAdd 1 j) = Section2.rv 𝕌 ((φ a).val j) := by
  change Fin.append (Section2.tupleRV 𝕌 (h a).val) (Section2.tupleRV 𝕌 (φ a).val)
    (Fin.natAdd 1 j) = _
  exact Fin.append_right _ _ _

variable {n : ℕ}

/-- **Lemma 6.1 (rescaling).** Suppose that

* (i) `h : D₀ → VF` is definable over `ℂ`,
* (ii) `D₀ ⊆ VF^n` is definable over `ℂ`, and `φ = (φ_1, …, φ_s) : D₀ → VF^s` is definable over
  `ℂ`,
* (iii) `I ⊆ Γ^s` is a rational polyhedral set,
* (iv) `m ∈ ℤ⁺`.

Then `𝒮_{h^m}([D₀ ∩ {v(φ) ∈ I}]) = R_m 𝒮_h([D₀ ∩ {v(φ) ∈ mI}])`. -/
theorem lemma_6_1 {s : ℕ}
    (D₀ : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (φ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) s)))
    (I : Set (Fin s → GammaU)) (hI : IsRationalPolyhedralSet I) (m : ℕ+) :
    milnorOnValuesTuple (setCToS0 D₀) (mapCToS0 (powMap h m)) (mapCToS0 φ) I hI =
      Rm m (milnorOnValuesTuple (setCToS0 D₀) (mapCToS0 h) (mapCToS0 φ) (scaleSet m I)
        (isRationalPolyhedralSet_scaleSet m I hI)) := by
  let L := rescalingLabels D₀ h φ
  let W := rvValueTarget C_base Set.univ (GammaIntegerFamilies.univ_definable_base C_base (1 + s))
  let D₀' := L.preimage W
  have hD₀' : D₀'.carrier ⊆ D₀.carrier := L.preimage_subset W
  let ρ := L.restrict hD₀'
  have hρ : ∀ a : D₀', ∀ j : Fin (1 + s), (ρ a).val j ≠ 0 := by
    intro a
    obtain ⟨b, hb, hW⟩ := a.property
    have hb_eq : b = ⟨a.val, hD₀' a.property⟩ := Subtype.ext hb
    rw [hb_eq] at hW
    exact (mem_rvValueTarget_univ C_base _).mp hW
  obtain ⟨N, P, hP⟩ := coneCharts_volume D₀' ρ hρ
  let T_L := rescalingTarget s m I hI
  let T_R := rescalingTarget s 1 (scaleSet m I) (isRationalPolyhedralSet_scaleSet m I hI)
  let D_L := milnorSlice (mixedToS (valueRestrictTuple (setCToS0 D₀) (mapCToS0 φ) I hI))
    ((vfMapToS (mapCToS0 (powMap h m))).restrict
      (valueRestrictTuple_subset (setCToS0 D₀) (mapCToS0 φ) I hI))
  let D_R := milnorSlice
    (mixedToS (valueRestrictTuple (setCToS0 D₀) (mapCToS0 φ) (scaleSet m I)
      (isRationalPolyhedralSet_scaleSet m I hI)))
    ((vfMapToS (mapCToS0 h)).restrict
      (valueRestrictTuple_subset (setCToS0 D₀) (mapCToS0 φ) (scaleSet m I)
        (isRationalPolyhedralSet_scaleSet m I hI)))
  have hD_L : ∀ x, x ∈ D_L.carrier ↔ ∃ a : D₀', a.val = x ∧ (ρ a).val ∈ T_L.carrier := by
    intro x
    constructor
    · rintro ⟨a, rfl, hrv⟩
      obtain ⟨b, hb, t, htI, ht_eq⟩ := a.property
      let bC : D₀ := ⟨a.val, hb ▸ b.property⟩
      have hbC : bC = ⟨b.val, b.property⟩ := Subtype.ext hb.symm
      have hrv' : (Section2.rv 𝕌 ((h bC).val 0)) ^ (m : ℕ) = Section2.rv 𝕌 tElem := by
        rw [← rv_pow]
        exact hrv
      have hW : (L bC).val ∈ W.carrier := by
        rw [mem_rvValueTarget_univ]
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · rw [Fin.eq_zero i, rescalingLabels_val_zero]
          intro h0
          rw [h0, zero_pow m.ne_zero] at hrv'
          exact rv_tElem_ne_zero hrv'.symm
        · rw [rescalingLabels_val_succ]
          intro h0
          apply (t j).property
          have hbj : (φ bC).val j = ((mapCToS0 φ) b).val j := by
            change (φ bC).val j = (φ ⟨b.val, b.property⟩).val j
            rw [hbC]
          rw [ht_eq j, ← hbj, Values.infinity_eq_zero]
          change Values.vrv (Section2.rv 𝕌 ((φ bC).val j)) = 0
          rw [h0]
          exact RVOperations.vrv_zero
      let a' : D₀' := ⟨a.val, ⟨bC, rfl, hW⟩⟩
      refine ⟨a', rfl, (mem_rescalingTarget s m I hI _).mpr ?_⟩
      refine ⟨?_, t, htI, fun j => ?_⟩
      · change (L bC).val (Fin.castAdd s 0) ^ (m : ℕ) = Section2.rv 𝕌 tElem
        rw [rescalingLabels_val_zero]
        exact hrv'
      · change (t j).val = Values.vrv ((L bC).val (Fin.natAdd 1 j))
        rw [rescalingLabels_val_succ]
        have hbj : (φ bC).val j = ((mapCToS0 φ) b).val j := by
          change (φ bC).val j = (φ ⟨b.val, b.property⟩).val j
          rw [hbC]
        rw [ht_eq j, ← hbj]
        rfl
    · rintro ⟨a', rfl, hT⟩
      rw [mem_rescalingTarget] at hT
      obtain ⟨hpow, t, htI, ht_eq⟩ := hT
      let bC : D₀ := ⟨a'.val, hD₀' a'.property⟩
      let bS0 : setCToS0 D₀ := ⟨a'.val, hD₀' a'.property⟩
      have hpow' : Section2.rv 𝕌 ((h bC).val 0 ^ (m : ℕ)) = Section2.rv 𝕌 tElem := by
        rw [rv_pow]
        change (L bC).val (Fin.castAdd s 0) ^ (m : ℕ) = Section2.rv 𝕌 tElem at hpow
        rw [rescalingLabels_val_zero] at hpow
        exact hpow
      have ht_eq' : ∀ j : Fin s, (t j).val = Values.vfValueHom ((mapCToS0 φ bS0).val j) := by
        intro j
        have hj := ht_eq j
        change (t j).val = Values.vrv ((L bC).val (Fin.natAdd 1 j)) at hj
        rw [rescalingLabels_val_succ] at hj
        exact hj
      let p : mixedToS (valueRestrictTuple (setCToS0 D₀) (mapCToS0 φ) I hI) :=
        ⟨a'.val, ⟨bS0, rfl, t, htI, ht_eq'⟩⟩
      exact ⟨p, rfl, hpow'⟩
  have hD_R : ∀ x, x ∈ D_R.carrier ↔ ∃ a : D₀', a.val = x ∧ (ρ a).val ∈ T_R.carrier := by
    intro x
    constructor
    · rintro ⟨a, rfl, hrv⟩
      obtain ⟨b, hb, t, htI, ht_eq⟩ := a.property
      let bC : D₀ := ⟨a.val, hb ▸ b.property⟩
      have hbC : bC = ⟨b.val, b.property⟩ := Subtype.ext hb.symm
      have hrv' : Section2.rv 𝕌 ((h bC).val 0) = Section2.rv 𝕌 tElem := hrv
      have hW : (L bC).val ∈ W.carrier := by
        rw [mem_rvValueTarget_univ]
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · rw [Fin.eq_zero i, rescalingLabels_val_zero]
          intro h0
          rw [h0] at hrv'
          exact rv_tElem_ne_zero hrv'.symm
        · rw [rescalingLabels_val_succ]
          intro h0
          apply (t j).property
          have hbj : (φ bC).val j = ((mapCToS0 φ) b).val j := by
            change (φ bC).val j = (φ ⟨b.val, b.property⟩).val j
            rw [hbC]
          rw [ht_eq j, ← hbj, Values.infinity_eq_zero]
          change Values.vrv (Section2.rv 𝕌 ((φ bC).val j)) = 0
          rw [h0]
          exact RVOperations.vrv_zero
      let a' : D₀' := ⟨a.val, ⟨bC, rfl, hW⟩⟩
      refine ⟨a', rfl, (mem_rescalingTarget s 1 (scaleSet m I)
        (isRationalPolyhedralSet_scaleSet m I hI) _).mpr ?_⟩
      refine ⟨?_, t, htI, fun j => ?_⟩
      · change (L bC).val (Fin.castAdd s 0) ^ (1 : ℕ) = Section2.rv 𝕌 tElem
        rw [pow_one, rescalingLabels_val_zero]
        exact hrv'
      · change (t j).val = Values.vrv ((L bC).val (Fin.natAdd 1 j))
        rw [rescalingLabels_val_succ]
        have hbj : (φ bC).val j = ((mapCToS0 φ) b).val j := by
          change (φ bC).val j = (φ ⟨b.val, b.property⟩).val j
          rw [hbC]
        rw [ht_eq j, ← hbj]
        rfl
    · rintro ⟨a', rfl, hT⟩
      rw [mem_rescalingTarget] at hT
      obtain ⟨hpow, t, htI, ht_eq⟩ := hT
      let bC : D₀ := ⟨a'.val, hD₀' a'.property⟩
      let bS0 : setCToS0 D₀ := ⟨a'.val, hD₀' a'.property⟩
      have hpow' : Section2.rv 𝕌 ((h bC).val 0) = Section2.rv 𝕌 tElem := by
        change (L bC).val (Fin.castAdd s 0) ^ (1 : ℕ) = Section2.rv 𝕌 tElem at hpow
        rw [pow_one, rescalingLabels_val_zero] at hpow
        exact hpow
      have ht_eq' : ∀ j : Fin s, (t j).val = Values.vfValueHom ((mapCToS0 φ bS0).val j) := by
        intro j
        have hj := ht_eq j
        change (t j).val = Values.vrv ((L bC).val (Fin.natAdd 1 j)) at hj
        rw [rescalingLabels_val_succ] at hj
        exact hj
      let p : mixedToS (valueRestrictTuple (setCToS0 D₀) (mapCToS0 φ) (scaleSet m I)
          (isRationalPolyhedralSet_scaleSet m I hI)) :=
        ⟨a'.val, ⟨bS0, rfl, t, htI, ht_eq'⟩⟩
      exact ⟨p, rfl, hpow'⟩
  obtain ⟨V_L, d_L, X_L, hbij_L, hV_L, hvol_L⟩ := hP T_L D_L hD_L
  obtain ⟨V_R, d_R, X_R, hbij_R, hV_R, hvol_R⟩ := hP T_R D_R hD_R
  change VolObj (vfSetObject D_L) = Rm m (VolObj (vfSetObject D_R))
  rw [hvol_L, hvol_R, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨eL⟩ := hbij_L i
  obtain ⟨eR⟩ := hbij_R i
  exact coneChart_rescale (P i) I hI m (V_L i) (V_R i) (hV_L i) (hV_R i) (X_L i) eL (X_R i) eR

private theorem milnorOnValues_eq_tuple
    (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    milnorOnValues A h φ I hI = milnorOnValuesTuple A h φ I hI := by
  refine milnorOp_eq_of_carrier_eq ?_ ?_
  · ext x
    change (∃ a : A, a.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0)) ↔
      (∃ a : A, a.val = x ∧ ∃ t ∈ I, ∀ i : Fin 1, (t i).val = Values.vfValueHom ((φ a).val i))
    simp only [Fin.forall_fin_one]
  · intro a₁ a₂ ha
    change (h ⟨a₁.val, valueRestrict_subset A φ I hI a₁.property⟩).val =
      (h ⟨a₂.val, valueRestrictTuple_subset A φ I hI a₂.property⟩).val
    congr 2
    exact Subtype.ext ha

/-- **Lemma 6.1** for a single function `φ : D₀ → VF` (`s = 1`), with Section 5's `milnorOnValues`:
`𝒮_{h^m}([D₀ ∩ {v(φ) ∈ I}]) = R_m 𝒮_h([D₀ ∩ {v(φ) ∈ mI}])` for every rational polyhedral `I ⊆ Γ`. -/
theorem lemma_6_1_one
    (D₀ : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h φ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (m : ℕ+) :
    milnorOnValues (setCToS0 D₀) (mapCToS0 (powMap h m)) (mapCToS0 φ) I hI =
      Rm m (milnorOnValues (setCToS0 D₀) (mapCToS0 h) (mapCToS0 φ) (scaleSet m I)
        (isRationalPolyhedralSet_scaleSet m I hI)) := by
  rw [milnorOnValues_eq_tuple, milnorOnValues_eq_tuple]
  exact lemma_6_1 D₀ h φ I hI m

end AllExponent.Section6
