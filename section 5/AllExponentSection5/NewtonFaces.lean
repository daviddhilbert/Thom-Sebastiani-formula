import AllExponentSection5.Basic

/-! # Section 5.2: the sets `Ω_{q,c}` and the leading terms of polynomials on `(𝔐 ∖ 0)²`

* `rvPosSq`: `(RV^{∘∘})² = {(u, w) ∈ RV² : vrv(u), vrv(w) > 0}`.
* `omegaSet q c`: `Ω_{q,c} = {(u, w) ∈ RV² : vrv(u), vrv(w) > 0, w^r = c u^p}`, for `q = p/r` in lowest
  terms (`p = q.num`, `r = q.den`) and `c ∈ ℂ^×` (the scalar `c` acts on `RV` through `rv(c)`).
* `leadingTerm_off_omega`: the core of the proof of Proposition 5.4. For a polynomial
  `P ∈ ℂ[A, B]` there is a finite set `E_P ⊆ ℚ⁺ × ℂ^×` (the slopes `q` of the faces of positive
  slope of the Newton polygon of `P`, with the nonzero roots `c` of the face polynomials `P_q`) such
  that, for `a, b ∈ 𝔐 ∖ 0`, the leading term `rv(P(a, b))` only depends on `(rv(a), rv(b))` as long
  as `(rv(a), rv(b)) ∉ ⋃_{(q,c) ∈ E_P} Ω_{q,c}`. -/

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

/-- `(RV^{∘∘})² = {(u, w) : u, w ≠ 0, vrv(u) > 0, vrv(w) > 0}`. -/
def rvPosSq : Set (Fin 2 → RV0U) := {uw | ∀ i, uw i ≠ 0 ∧ 1 < Values.vrv (uw i)}

/-- `Ω_{q,c} = {(u, w) ∈ RV² : vrv(u), vrv(w) > 0, w^r = c u^p}`, where `q = p/r > 0` in lowest terms
(the definition uses `p = |q.num|`, so it is meant for `q > 0`; it is empty for `c = 0`). -/
def omegaSet (q : ℚ) (c : ℂ) : Set (Fin 2 → RV0U) :=
  {uw | uw ∈ rvPosSq ∧ uw 1 ^ q.den = rvU (cVF c) * uw 0 ^ q.num.natAbs}

/-! ### Valuation, perturbation, Newton faces, and residue reduction -/

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private abbrev cVFHom : ℂ →+* VFU :=
  DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_lt_one_iff (x : VFU) :
    valU x < 1 ↔ 1 < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  have h := valU_le_iff 1 x
  simpa only [map_one] using not_congr h

private theorem valU_cVF_eq_one {c : ℂ} (hc : c ≠ 0) : valU (cVF c) = 1 := by
  apply le_antisymm
  · exact (Valuation.mem_valuationSubring_iff valU _).mp (complex_mem_valuationSubring c)
  · have h := (valU_le_iff 1 (cVF c)).mpr
      (by rw [map_one, DiamondIntegral.Section8.Milnor.complex_value ambient c hc])
    simpa only [map_one] using h

private theorem rvU_eq_iff_valU_sub_lt {x y : VFU} (hx : x ≠ 0) (hy : y ≠ 0) :
    rvU x = rvU y ↔ valU (x - y) < valU x := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ valU (x - y) < valU x
  rw [← CanonicalRV.same_fibers valU Values.presentation_compatible x y,
    _root_.RVCalc.rv_eq_iff hx hy]

private theorem rvU_eq_of_valU_sub_lt {x y : VFU} (hx : x ≠ 0)
    (h : valU (x - y) < valU x) : rvU x = rvU y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [sub_zero] at h
    exact lt_irrefl _ h
  exact (rvU_eq_iff_valU_sub_lt hx hy).mpr h

private theorem valU_pow_sub_lt {x y : VFU} (hx : x ≠ 0)
    (h : valU (y - x) < valU x) (n : ℕ) :
    valU (y ^ n - x ^ n) < valU (x ^ n) := by
  have hxpos : 0 < valU x := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hx)
  have hyx : valU y = valU x := by
    have hsum : y = x + (y - x) := by ring
    rw [hsum]
    exact Valuation.map_add_eq_of_lt_left valU h
  induction n with
  | zero =>
    simpa only [pow_zero, sub_self, map_zero, map_one] using
      (zero_lt_one : (0 : Values.presentationType (M := 𝕌)) < 1)
  | succ k ih =>
    have hsplit : y ^ (k + 1) - x ^ (k + 1) = y * (y ^ k - x ^ k) + (y - x) * x ^ k := by ring
    rw [hsplit, pow_succ', map_mul]
    apply Valuation.map_add_lt
    · rw [map_mul, hyx]
      exact mul_lt_mul_of_pos_left ih hxpos
    · rw [map_mul]
      have hxkpos : 0 < valU (x ^ k) := by
        rw [map_pow]
        exact zero_lt_iff.mpr (pow_ne_zero k hxpos.ne')
      exact mul_lt_mul_of_pos_right h hxkpos

private theorem valU_monomial_sub_lt {a a' b b' : VFU} (ha : a ≠ 0) (hb : b ≠ 0)
    (hda : valU (a' - a) < valU a) (hdb : valU (b' - b) < valU b) (i j : ℕ) :
    valU (a' ^ i * b' ^ j - a ^ i * b ^ j) < valU (a ^ i * b ^ j) := by
  have hapos : 0 < valU a := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr ha)
  have hbpos : 0 < valU b := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hb)
  have ha' : valU a' = valU a := by
    have hsum : a' = a + (a' - a) := by ring
    rw [hsum]
    exact Valuation.map_add_eq_of_lt_left valU hda
  have hsplit : a' ^ i * b' ^ j - a ^ i * b ^ j =
      a' ^ i * (b' ^ j - b ^ j) + (a' ^ i - a ^ i) * b ^ j := by ring
  rw [hsplit, map_mul]
  apply Valuation.map_add_lt
  · rw [map_mul, map_pow, ha', ← map_pow]
    have haipos : 0 < valU (a ^ i) := by
      rw [map_pow]
      exact zero_lt_iff.mpr (pow_ne_zero i hapos.ne')
    exact mul_lt_mul_of_pos_left (valU_pow_sub_lt hb hdb j) haipos
  · rw [map_mul]
    have hbjpos : 0 < valU (b ^ j) := by
      rw [map_pow]
      exact zero_lt_iff.mpr (pow_ne_zero j hbpos.ne')
    exact mul_lt_mul_of_pos_right (valU_pow_sub_lt ha hda i) hbjpos

private def cTerm (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) (m : Fin 2 →₀ ℕ) : VFU :=
  cVF (P.coeff m) * (ab 0 ^ m 0 * ab 1 ^ m 1)

private theorem cEval_eq_sum (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval P ab = ∑ m ∈ P.support, cTerm P ab m := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [cTerm, Fin.prod_univ_two]

private theorem valU_cTerm (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    valU (cTerm P ab m) = valU (ab 0) ^ m 0 * valU (ab 1) ^ m 1 := by
  have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  simp only [cTerm, map_mul, map_pow, valU_cVF_eq_one hcoeff, one_mul]

private def pairSlope (m₁ m₂ : Fin 2 →₀ ℕ) : ℚ :=
  ((m₂ 0 - m₁ 0 : ℕ) : ℚ) / ((m₁ 1 - m₂ 1 : ℕ) : ℚ)

private def newtonSlopes (P : MvPolynomial (Fin 2) ℂ) : Finset ℚ :=
  ((P.support ×ˢ P.support).filter (fun p => p.1 0 < p.2 0 ∧ p.2 1 < p.1 1)).image
    (fun p => pairSlope p.1 p.2)

private theorem newtonSlopes_pos {P : MvPolynomial (Fin 2) ℂ} {q : ℚ}
    (hq : q ∈ newtonSlopes P) : 0 < q := by
  simp only [newtonSlopes, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hq
  rcases hq with ⟨⟨m₁, m₂⟩, ⟨_, h0, h1⟩, rfl⟩
  dsimp only [pairSlope]
  have h0' : (0 : ℚ) < ((m₂ 0 - m₁ 0 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h0)
  have h1' : (0 : ℚ) < ((m₁ 1 - m₂ 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h1)
  exact div_pos h0' h1'

private def slopeWeight (q : ℚ) (m : Fin 2 →₀ ℕ) : ℕ :=
  q.den * m 0 + q.num.natAbs * m 1

private def newtonFace (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) : Finset (Fin 2 →₀ ℕ) :=
  P.support.filter (fun m => ∀ m' ∈ P.support, slopeWeight q m ≤ slopeWeight q m')

private theorem newtonFace_nonempty (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ) :
    (newtonFace P q).Nonempty := by
  have hS : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hmS, hmMin⟩ := Finset.exists_min_image P.support (slopeWeight q) hS
  exact ⟨m, Finset.mem_filter.mpr ⟨hmS, hmMin⟩⟩

private def faceBase (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ) : Fin 2 →₀ ℕ :=
  Classical.choose (Finset.exists_min_image (newtonFace P q) (fun m => m 1)
    (newtonFace_nonempty P hP q))

private theorem faceBase_mem (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ) :
    faceBase P hP q ∈ newtonFace P q :=
  (Classical.choose_spec (Finset.exists_min_image (newtonFace P q) (fun m => m 1)
    (newtonFace_nonempty P hP q))).1

private theorem faceBase_le_snd (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) :
    faceBase P hP q 1 ≤ m 1 :=
  (Classical.choose_spec (Finset.exists_min_image (newtonFace P q) (fun m => m 1)
    (newtonFace_nonempty P hP q))).2 m hm

private def faceStep (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ)
    (m : Fin 2 →₀ ℕ) : ℕ :=
  (m 1 - faceBase P hP q 1) / q.den

private theorem faceStep_spec (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) {q : ℚ}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) :
    m 1 = faceBase P hP q 1 + faceStep P hP q m * q.den ∧
      faceBase P hP q 0 = m 0 + faceStep P hP q m * q.num.natAbs := by
  set m0 := faceBase P hP q
  have hm0 : m0 ∈ newtonFace P q := faceBase_mem P hP q
  have hw : slopeWeight q m = slopeWeight q m0 := by
    have h1 := (Finset.mem_filter.mp hm).2 m0 (Finset.mem_filter.mp hm0).1
    have h2 := (Finset.mem_filter.mp hm0).2 m (Finset.mem_filter.mp hm).1
    exact le_antisymm h1 h2
  have hle1 : m0 1 ≤ m 1 := faceBase_le_snd P hP q hm
  have hle0 : m 0 ≤ m0 0 := by
    have hmul : q.den * m 0 ≤ q.den * m0 0 := by
      have : q.den * m 0 + q.num.natAbs * m0 1 ≤ q.den * m0 0 + q.num.natAbs * m0 1 := by
        calc q.den * m 0 + q.num.natAbs * m0 1
            ≤ q.den * m 0 + q.num.natAbs * m 1 :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hle1) _
          _ = q.den * m0 0 + q.num.natAbs * m0 1 := hw
      exact Nat.le_of_add_le_add_right this
    exact Nat.le_of_mul_le_mul_left hmul q.pos
  have hsub : q.num.natAbs * (m 1 - m0 1) = q.den * (m0 0 - m 0) := by
    have hwt : q.den * m 0 + q.num.natAbs * m 1 = q.den * m0 0 + q.num.natAbs * m0 1 := hw
    zify [hle1, hle0] at hwt ⊢
    linarith
  have hdvd : q.den ∣ (m 1 - m0 1) :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨m0 0 - m 0, hsub⟩
  have h1eq : faceStep P hP q m * q.den = m 1 - m0 1 := Nat.div_mul_cancel hdvd
  have h0eq : faceStep P hP q m * q.num.natAbs = m0 0 - m 0 := by
    apply Nat.eq_of_mul_eq_mul_left q.pos
    calc q.den * (faceStep P hP q m * q.num.natAbs)
        = q.num.natAbs * (faceStep P hP q m * q.den) := by ring
      _ = q.num.natAbs * (m 1 - m0 1) := by rw [h1eq]
      _ = q.den * (m0 0 - m 0) := hsub
  omega

private theorem faceStep_eq_zero_iff (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) {q : ℚ}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) :
    faceStep P hP q m = 0 ↔ m = faceBase P hP q := by
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := faceStep_spec P hP hm
    rw [h0, zero_mul, add_zero] at h1 h2
    ext i
    fin_cases i
    · exact h2.symm
    · exact h1
  · rintro rfl
    simp only [faceStep, Nat.sub_self, Nat.zero_div]

private def facePoly (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ) : Polynomial ℂ :=
  ∑ m ∈ newtonFace P q, Polynomial.monomial (faceStep P hP q m) (P.coeff m)

private theorem facePoly_coeff_zero (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ) :
    (facePoly P hP q).coeff 0 = P.coeff (faceBase P hP q) := by
  rw [facePoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single (faceBase P hP q)]
  · have h0 : faceStep P hP q (faceBase P hP q) = 0 :=
      (faceStep_eq_zero_iff P hP (faceBase_mem P hP q)).mpr rfl
    simp only [Polynomial.coeff_monomial, h0, ↓reduceIte]
  · intro m hm hne
    have hne0 : faceStep P hP q m ≠ 0 := fun h0 => hne ((faceStep_eq_zero_iff P hP hm).mp h0)
    simp only [Polynomial.coeff_monomial, hne0, ↓reduceIte]
  · intro hnot
    exact absurd (faceBase_mem P hP q) hnot

private theorem facePoly_ne_zero (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ) :
    facePoly P hP q ≠ 0 := by
  intro h0
  have hcoeff : P.coeff (faceBase P hP q) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp (faceBase_mem P hP q)).1
  rw [← facePoly_coeff_zero P hP q, h0, Polynomial.coeff_zero] at hcoeff
  exact hcoeff rfl

private theorem facePoly_root_ne_zero (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ)
    {c : ℂ} (hc : c ∈ (facePoly P hP q).roots) : c ≠ 0 := by
  intro hc0
  subst hc0
  have hroot : (facePoly P hP q).IsRoot 0 := (Polynomial.mem_roots (facePoly_ne_zero P hP q)).mp hc
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, facePoly_coeff_zero P hP q] at hroot
  exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp (faceBase_mem P hP q)).1 hroot

private theorem slope_of_eq_monomial_val_ordered
    {α β : Values.presentationType (M := 𝕌)}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {P : MvPolynomial (Fin 2) ℂ} {m₁ m₂ : Fin 2 →₀ ℕ}
    (hm₁ : m₁ ∈ P.support) (hm₂ : m₂ ∈ P.support) (hlt : m₁ 0 < m₂ 0)
    (heq : α ^ m₁ 0 * β ^ m₁ 1 = α ^ m₂ 0 * β ^ m₂ 1) :
    ∃ q ∈ newtonSlopes P, β ^ q.den = α ^ q.num.natAbs := by
  have hlt1 : m₂ 1 < m₁ 1 := by
    by_contra hge
    push Not at hge
    have hαlt : α ^ m₂ 0 < α ^ m₁ 0 := pow_lt_pow_right_of_lt_one₀ hα0 hα1 hlt
    have hβle : β ^ m₂ 1 ≤ β ^ m₁ 1 := (pow_le_pow_iff_right_of_lt_one₀ hβ0 hβ1).mpr hge
    have hβpos : 0 < β ^ m₁ 1 := zero_lt_iff.mpr (pow_ne_zero _ hβ0.ne')
    have hαpos : 0 < α ^ m₂ 0 := zero_lt_iff.mpr (pow_ne_zero _ hα0.ne')
    have hstrict : α ^ m₂ 0 * β ^ m₂ 1 < α ^ m₁ 0 * β ^ m₁ 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hβle hαpos.le) (mul_lt_mul_of_pos_right hαlt hβpos)
    exact hstrict.ne heq.symm
  set d₀ : ℕ := m₂ 0 - m₁ 0
  set d₁ : ℕ := m₁ 1 - m₂ 1
  have hd₀ : 0 < d₀ := Nat.sub_pos_of_lt hlt
  have hd₁ : 0 < d₁ := Nat.sub_pos_of_lt hlt1
  have hpow_eq : β ^ d₁ = α ^ d₀ := by
    have hbase : α ^ m₁ 0 * β ^ m₂ 1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hα0.ne') (pow_ne_zero _ hβ0.ne')
    apply mul_left_cancel₀ hbase
    have h0add : m₁ 0 + d₀ = m₂ 0 := Nat.add_sub_cancel' hlt.le
    have h1add : m₂ 1 + d₁ = m₁ 1 := Nat.add_sub_cancel' hlt1.le
    calc α ^ m₁ 0 * β ^ m₂ 1 * β ^ d₁
        = α ^ m₁ 0 * (β ^ m₂ 1 * β ^ d₁) := by rw [mul_assoc]
      _ = α ^ m₁ 0 * β ^ m₁ 1 := by rw [← pow_add, h1add]
      _ = α ^ m₂ 0 * β ^ m₂ 1 := heq
      _ = α ^ (m₁ 0 + d₀) * β ^ m₂ 1 := by rw [h0add]
      _ = α ^ m₁ 0 * β ^ m₂ 1 * α ^ d₀ := by rw [pow_add, mul_right_comm]
  set q : ℚ := pairSlope m₁ m₂
  have hqmem : q ∈ newtonSlopes P := by
    simp only [newtonSlopes, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(m₁, m₂), ⟨⟨hm₁, hm₂⟩, hlt, hlt1⟩, rfl⟩
  have hqpos : 0 < q := newtonSlopes_pos hqmem
  have hnum_int : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hqpos).le
  have hnum_cast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, hnum_int]
  have hcross : q.num.natAbs * d₁ = d₀ * q.den := by
    have hqeq : ((q.num.natAbs : ℕ) : ℚ) / (q.den : ℚ) = (d₀ : ℚ) / (d₁ : ℚ) := by
      rw [hnum_cast, Rat.num_div_den]
      rfl
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hd₁_ne : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
    have hqcross : ((q.num.natAbs : ℕ) : ℚ) * (d₁ : ℚ) = (d₀ : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hden_ne hd₁_ne).mp hqeq
    exact_mod_cast hqcross
  refine ⟨q, hqmem, ?_⟩
  apply (pow_left_inj₀ zero_le zero_le hd₁.ne').mp
  calc (β ^ q.den) ^ d₁
      = (β ^ d₁) ^ q.den := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (α ^ d₀) ^ q.den := by rw [hpow_eq]
    _ = α ^ (d₀ * q.den) := by rw [← pow_mul]
    _ = α ^ (q.num.natAbs * d₁) := by rw [hcross]
    _ = (α ^ q.num.natAbs) ^ d₁ := by rw [pow_mul]

private theorem slope_of_eq_monomial_val
    {α β : Values.presentationType (M := 𝕌)}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {P : MvPolynomial (Fin 2) ℂ} {m₁ m₂ : Fin 2 →₀ ℕ}
    (hm₁ : m₁ ∈ P.support) (hm₂ : m₂ ∈ P.support) (hne : m₁ ≠ m₂)
    (heq : α ^ m₁ 0 * β ^ m₁ 1 = α ^ m₂ 0 * β ^ m₂ 1) :
    ∃ q ∈ newtonSlopes P, β ^ q.den = α ^ q.num.natAbs := by
  rcases lt_trichotomy (m₁ 0) (m₂ 0) with hlt | h0eq | hgt
  · exact slope_of_eq_monomial_val_ordered hα0 hα1 hβ0 hβ1 hm₁ hm₂ hlt heq
  · exfalso
    apply hne
    rw [h0eq] at heq
    have hβeq : β ^ m₁ 1 = β ^ m₂ 1 := mul_left_cancel₀ (pow_ne_zero _ hα0.ne') heq
    have h1eq : m₁ 1 = m₂ 1 := (pow_right_inj₀ hβ0 hβ1.ne).mp hβeq
    ext i
    fin_cases i
    · exact h0eq
    · exact h1eq
  · exact slope_of_eq_monomial_val_ordered hα0 hα1 hβ0 hβ1 hm₂ hm₁ hgt heq.symm

private theorem face_eq_filter_of_slope
    {α β : Values.presentationType (M := 𝕌)}
    (hα0 : 0 < α) (hα1 : α < 1)
    (P : MvPolynomial (Fin 2) ℂ) {q : ℚ} (hrel : β ^ q.den = α ^ q.num.natAbs)
    {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ P.support)
    (hm₀max : ∀ m ∈ P.support, α ^ m 0 * β ^ m 1 ≤ α ^ m₀ 0 * β ^ m₀ 1) :
    P.support.filter (fun m => α ^ m 0 * β ^ m 1 = α ^ m₀ 0 * β ^ m₀ 1) = newtonFace P q := by
  have hpow : ∀ m : Fin 2 →₀ ℕ, (α ^ m 0 * β ^ m 1) ^ q.den = α ^ slopeWeight q m := by
    intro m
    calc (α ^ m 0 * β ^ m 1) ^ q.den
        = (α ^ m 0) ^ q.den * (β ^ m 1) ^ q.den := mul_pow _ _ _
      _ = α ^ (q.den * m 0) * (β ^ q.den) ^ m 1 := by
          rw [← pow_mul, mul_comm (m 0), pow_right_comm]
      _ = α ^ (q.den * m 0) * (α ^ q.num.natAbs) ^ m 1 := by rw [hrel]
      _ = α ^ (q.den * m 0 + q.num.natAbs * m 1) := by rw [← pow_mul, ← pow_add]
  have hle_iff : ∀ m m' : Fin 2 →₀ ℕ,
      α ^ m 0 * β ^ m 1 ≤ α ^ m' 0 * β ^ m' 1 ↔ slopeWeight q m' ≤ slopeWeight q m := by
    intro m m'
    rw [← pow_le_pow_iff_left₀ zero_le zero_le q.den_nz,
      hpow m, hpow m', pow_le_pow_iff_right_of_lt_one₀ hα0 hα1]
  ext m
  simp only [newtonFace, Finset.mem_filter]
  constructor
  · rintro ⟨hmS, hmeq⟩
    refine ⟨hmS, fun m' hm'S => (hle_iff m' m).mp ?_⟩
    rw [hmeq]
    exact hm₀max m' hm'S
  · rintro ⟨hmS, hmin⟩
    refine ⟨hmS, le_antisymm (hm₀max m hmS) ((hle_iff m₀ m).mpr (hmin m₀ hm₀))⟩

private theorem sum_newtonFace_eq
    (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) (q : ℚ)
    (ab : Fin 2 → VFU) (ha : ab 0 ≠ 0) :
    ∑ m ∈ newtonFace P q, cTerm P ab m =
      (ab 0 ^ faceBase P hP q 0 * ab 1 ^ faceBase P hP q 1) *
        Polynomial.eval₂ cVFHom (ab 1 ^ q.den / ab 0 ^ q.num.natAbs) (facePoly P hP q) := by
  set y : VFU := ab 1 ^ q.den / ab 0 ^ q.num.natAbs
  rw [facePoly, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.eval₂_monomial]
  obtain ⟨h1, h0⟩ := faceStep_spec P hP hm
  have hmon : ab 0 ^ m 0 * ab 1 ^ m 1 =
      (ab 0 ^ faceBase P hP q 0 * ab 1 ^ faceBase P hP q 1) * y ^ faceStep P hP q m := by
    have hap : ab 0 ^ (faceStep P hP q m * q.num.natAbs) ≠ 0 := pow_ne_zero _ ha
    dsimp only [y]
    rw [div_pow, ← pow_mul, ← pow_mul, h0, h1, pow_add, pow_add,
      mul_comm q.den (faceStep P hP q m), mul_comm q.num.natAbs (faceStep P hP q m)]
    field_simp [hap]
  simp only [cTerm, cVFHom, hmon]
  ring

private theorem valU_eval₂_eq_one_of_not_root
    (Q : Polynomial ℂ) (hQ : Q ≠ 0) (y : VFU) (hvy : valU y = 1)
    (hnot : ∀ c ∈ Q.roots, rvU y ≠ rvU (cVF c)) :
    valU (Polynomial.eval₂ cVFHom y Q) = 1 := by
  let cO : ℂ →+* valU.valuationSubring :=
    cVFHom.codRestrict valU.valuationSubring complex_mem_valuationSubring
  let yO : valU.valuationSubring := ⟨y, (Valuation.mem_valuationSubring_iff valU y).mpr hvy.le⟩
  let zO : valU.valuationSubring := Polynomial.eval₂ cO yO Q
  have hzO_val : (zO : VFU) = Polynomial.eval₂ cVFHom y Q := by
    change valU.valuationSubring.subtype (Polynomial.eval₂ cO yO Q) = Polynomial.eval₂ cVFHom y Q
    rw [Polynomial.hom_eval₂]
    rfl
  rw [← hzO_val]
  by_contra hne1
  have hres0 : IsLocalRing.residue valU.valuationSubring zO = 0 := by
    by_contra hres_ne
    exact hne1 ((CanonicalResidue.residue_nonzero_iff valU zO).mp hres_ne)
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
  apply hnot c hc_root
  have htoRV := congrArg SpecialTransformations.Section4.ResiduePurity.residueRV hcy
  rw [residueRV_cRes c] at htoRV
  have hy_rv : SpecialTransformations.Section4.ResiduePurity.residueRV
      (IsLocalRing.residue valU.valuationSubring yO) = rvU y := by
    change CanonicalResidue.toRV valU Values.presentation_compatible
      (IsLocalRing.residue valU.valuationSubring yO) = CanonicalRV.encodedRv y
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction]
    simp only [yO, hvy, ↓reduceIte]
  exact hy_rv.symm.trans htoRV.symm

/-- **Leading terms of a complex polynomial on `(𝔐 ∖ 0)²`.** For every `P ∈ ℂ[A, B]` there is a
finite set `E_P ⊆ ℚ⁺ × ℂ^×` such that for all `(a, b)`, `(a', b')` with
`(rv(a), rv(b)) = (rv(a'), rv(b')) ∈ (RV^{∘∘})² ∖ ⋃_{(q,c) ∈ E_P} Ω_{q,c}`, the leading terms
`rv(P(a, b))` and `rv(P(a', b'))` are equal. -/
theorem leadingTerm_off_omega (P : MvPolynomial (Fin 2) ℂ) :
    ∃ E : Finset (ℚ × ℂ), (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      ∀ ab ab' : Fin 2 → VFU, (fun i => rvU (ab i)) = (fun i => rvU (ab' i)) →
        (fun i => rvU (ab i)) ∈ rvPosSq →
        (∀ e ∈ E, (fun i => rvU (ab i)) ∉ omegaSet e.1 e.2) →
        rvU (cEval P ab) = rvU (cEval P ab') := by
  by_cases hP : P = 0
  · refine ⟨∅, by simp, fun ab ab' _ _ _ => ?_⟩
    subst hP
    simp only [cEval, DiamondIntegral.Section8.Milnor.fN, map_zero]
  let E : Finset (ℚ × ℂ) :=
    (newtonSlopes P).biUnion (fun q => (facePoly P hP q).roots.toFinset.image (fun c => (q, c)))
  refine ⟨E, ?_, ?_⟩
  · intro e he
    simp only [E, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset] at he
    rcases he with ⟨q, hq, c, hc, rfl⟩
    exact ⟨newtonSlopes_pos hq, facePoly_root_ne_zero P hP q hc⟩
  intro ab ab' hrv hpos hoff
  set a := ab 0
  set b := ab 1
  set a' := ab' 0
  set b' := ab' 1
  have ha : a ≠ 0 := (RVOperations.rv_ne_zero a).mp (hpos 0).1
  have hb : b ≠ 0 := (RVOperations.rv_ne_zero b).mp (hpos 1).1
  have hrv0 : rvU a = rvU a' := congrFun hrv 0
  have hrv1 : rvU b = rvU b' := congrFun hrv 1
  have ha' : a' ≠ 0 := (RVOperations.rv_ne_zero a').mp (by
    change rvU a' ≠ 0; rw [← hrv0]; exact (hpos 0).1)
  have hb' : b' ≠ 0 := (RVOperations.rv_ne_zero b').mp (by
    change rvU b' ≠ 0; rw [← hrv1]; exact (hpos 1).1)
  have hda : valU (a' - a) < valU a := by
    rw [Valuation.map_sub_swap]
    exact (rvU_eq_iff_valU_sub_lt ha ha').mp hrv0
  have hdb : valU (b' - b) < valU b := by
    rw [Valuation.map_sub_swap]
    exact (rvU_eq_iff_valU_sub_lt hb hb').mp hrv1
  have hva0 : 0 < valU a := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr ha)
  have hvb0 : 0 < valU b := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hb)
  have hva1 : valU a < 1 := (valU_lt_one_iff a).mpr (hpos 0).2
  have hvb1 : valU b < 1 := (valU_lt_one_iff b).mpr (hpos 1).2
  have hS : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  let w : (Fin 2 →₀ ℕ) → Values.presentationType (M := 𝕌) :=
    fun m => valU a ^ m 0 * valU b ^ m 1
  obtain ⟨m₀, hm₀S, hm₀max⟩ := Finset.exists_max_image P.support w hS
  set M := w m₀
  have hMpos : 0 < M :=
    zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hva0.ne') (pow_ne_zero _ hvb0.ne'))
  have hdiff : valU (cEval P ab - cEval P ab') < M := by
    rw [Valuation.map_sub_swap, cEval_eq_sum, cEval_eq_sum, ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt' valU hMpos
    intro m hm
    have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hsub : cTerm P ab' m - cTerm P ab m =
        cVF (P.coeff m) * (a' ^ m 0 * b' ^ m 1 - a ^ m 0 * b ^ m 1) := by
      simp only [cTerm, a, b, a', b']
      ring
    rw [hsub, map_mul, valU_cVF_eq_one hcoeff, one_mul]
    exact lt_of_lt_of_le (valU_monomial_sub_lt ha hb hda hdb (m 0) (m 1)) (by
      rw [map_mul, map_pow, map_pow]
      exact hm₀max m hm)
  have hval : valU (cEval P ab) = M := by
    set F : Finset (Fin 2 →₀ ℕ) := P.support.filter (fun m => w m = M)
    have hsplit : cEval P ab =
        (∑ m ∈ F, cTerm P ab m) + (∑ m ∈ P.support \ F, cTerm P ab m) := by
      rw [cEval_eq_sum, ← Finset.sum_sdiff (Finset.filter_subset (fun m => w m = M) P.support),
        add_comm]
    have htail : valU (∑ m ∈ P.support \ F, cTerm P ab m) < M := by
      apply Valuation.map_sum_lt' valU hMpos
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_filter] at hm
      have hmS : m ∈ P.support := hm.1
      have hneM : w m ≠ M := fun heq => hm.2 ⟨hmS, heq⟩
      rw [valU_cTerm P ab hmS]
      exact lt_of_le_of_ne (hm₀max m hmS) hneM
    have hface_val : valU (∑ m ∈ F, cTerm P ab m) = M := by
      by_cases huniq : ∀ m ∈ F, m = m₀
      · have hF_eq : F = {m₀} := by
          ext m
          simp only [Finset.mem_singleton]
          exact ⟨huniq m, fun h => h ▸ Finset.mem_filter.mpr ⟨hm₀S, rfl⟩⟩
        rw [hF_eq, Finset.sum_singleton, valU_cTerm P ab hm₀S]
      · push Not at huniq
        obtain ⟨m₁, hm₁F, hm₁ne⟩ := huniq
        have hm₁S : m₁ ∈ P.support := (Finset.mem_filter.mp hm₁F).1
        have hm₁w : w m₁ = w m₀ := (Finset.mem_filter.mp hm₁F).2
        obtain ⟨q, hqmem, hrel⟩ :=
          slope_of_eq_monomial_val hva0 hva1 hvb0 hvb1 hm₁S hm₀S hm₁ne hm₁w
        have hFeq : F = newtonFace P q :=
          face_eq_filter_of_slope hva0 hva1 P hrel hm₀S hm₀max
        rw [hFeq, sum_newtonFace_eq P hP q ab ha, map_mul]
        set y : VFU := b ^ q.den / a ^ q.num.natAbs
        have hvy : valU y = 1 := by
          dsimp only [y]
          rw [map_div₀, map_pow, map_pow, hrel, div_self (pow_ne_zero _ hva0.ne')]
        have hnotroot : ∀ c ∈ (facePoly P hP q).roots, rvU y ≠ rvU (cVF c) := by
          intro c hc hyc
          have hqcE : (q, c) ∈ E := by
            simp only [E, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset]
            exact ⟨q, hqmem, c, hc, rfl⟩
          apply hoff (q, c) hqcE
          refine ⟨hpos, ?_⟩
          have hbr : b ^ q.den = y * a ^ q.num.natAbs :=
            (div_mul_cancel₀ (b ^ q.den) (pow_ne_zero q.num.natAbs ha)).symm
          have hrv_eq := congrArg RVOperations.rvHom hbr
          simp only [map_mul, map_pow] at hrv_eq
          change rvU b ^ q.den = rvU y * rvU a ^ q.num.natAbs at hrv_eq
          rw [hrv_eq, hyc]
        have hQval : valU (Polynomial.eval₂ cVFHom y (facePoly P hP q)) = 1 :=
          valU_eval₂_eq_one_of_not_root (facePoly P hP q) (facePoly_ne_zero P hP q) y hvy hnotroot
        rw [hQval, mul_one, map_mul, map_pow, map_pow]
        have hbaseF : faceBase P hP q ∈ F := hFeq ▸ faceBase_mem P hP q
        exact (Finset.mem_filter.mp hbaseF).2
    rw [hsplit]
    exact (Valuation.map_add_eq_of_lt_left valU (hface_val.symm ▸ htail)).trans hface_val
  have hne : cEval P ab ≠ 0 := (Valuation.ne_zero_iff valU).mp (hval.symm ▸ hMpos.ne')
  exact rvU_eq_of_valU_sub_lt hne (hval.symm ▸ hdiff)

end AllExponent.Section5
