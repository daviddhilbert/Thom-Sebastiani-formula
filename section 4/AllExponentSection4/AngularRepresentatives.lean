import AllExponentSection4.AngularBases
import AllExponentSection3.Elimination
import FubiniTheorems.Fubini.NativeMixedSortedRealization
import FubiniTheorems.Prerequisites.Euler.Section3RVCodeBridge
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRealFibres
import FubiniTheorems.Prerequisites.Grothendieck.TupleRVMap
import IntegrationSection6.GammaTuplePromotion

/-! # Section 4.4, proof of Lemma 4.6: stable representatives and descent of RV sets

The key mathematical step of the proof of Lemma 4.6 (`paper/all-exponent.tex`, lines 859–911):
over each label `r` in a paper label space (`1^♯` or `(kβ)^♯ × β^♯`), choose a VF representative
`a` and a `Br r`-definable locus containing `a` on which `rv(f(b))` is constant for every complex
polynomial `f`, and deduce that every RV-predicate definable over `Vr r a = 𝕊₀ ∪ {r} ∪ {a}` is
already definable over `Br r = 𝕊₀ ∪ {r}`.

* `paper_one`, `paper_theta`: `oneSharp` and `labelSpace ϑ` satisfy `PaperLabels`.
* `rv_generic_unit`, `rv_weighted`: for `v(t) > 0`, `v(z) = 0`, and `z` either a fixed complex
  number or having non-complex leading term, `rv(f(z t^k, t))` depends only on `rv(t)` and `rv(z)`.
* `GoodRep r`: a VF representative `a` of `r` together with a `Br r`-definable locus containing `a`
  on which `rv(f(b))` is constant for all `f ∈ ℂ[X₁, …, X_e]`.
* `goodRep_exists`: every `r ∈ Λ` in a `PaperLabels` space admits a `GoodRep`.
* `GoodRep.descend`: pure-RV transfer `RVTransfer (Vr r g.a) (Br r)`, proved from
  `AllExponent.Section3.lemma_3_1_params` and locus stability. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section4

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2
open AllExponent.Section3 (rvU cEval lemma_3_1_params)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ## Label spaces -/

private theorem weightSeq_den_dvd_lam (ϑ : WeightSeq) (i : Fin ϑ.len) :
    (ϑ.weights i).den ∣ (ϑ.lam : ℕ) :=
  (Nat.find_spec ϑ.exists_clearing_pos).2 i

private theorem weightSeq_scaledWeight_rat (ϑ : WeightSeq) (i : Fin ϑ.len) :
    (ϑ.scaledWeight i : ℚ) = ((ϑ.lam : ℕ) : ℚ) * ϑ.weights i := by
  unfold WeightSeq.scaledWeight
  have hnum_pos : 0 < (ϑ.weights i).num := Rat.num_pos.mpr (ϑ.pos i)
  have hdiv_nonneg : 0 ≤ (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ) := Int.natCast_nonneg _
  have hprod_nonneg : 0 ≤ (ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ) :=
    mul_nonneg hnum_pos.le hdiv_nonneg
  have htoNat : (((ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ)).toNat : ℤ) =
      (ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hprod_nonneg
  have hdvd : (ϑ.weights i).den ∣ (ϑ.lam : ℕ) := weightSeq_den_dvd_lam ϑ i
  have hden_ne : ((ϑ.weights i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ϑ.weights i).den_nz
  calc ((((ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ)).toNat : ℕ) : ℚ)
      = ((((ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ)).toNat : ℤ) : ℚ) := by
          norm_cast
    _ = ((ϑ.weights i).num : ℚ) * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℚ) := by
          rw [htoNat]; push_cast; rfl
    _ = ((ϑ.weights i).num : ℚ) * (((ϑ.lam : ℕ) : ℚ) / ((ϑ.weights i).den : ℚ)) := by
          rw [Nat.cast_div hdvd hden_ne]
    _ = ((ϑ.lam : ℕ) : ℚ) * (((ϑ.weights i).num : ℚ) / ((ϑ.weights i).den : ℚ)) := by ring
    _ = ((ϑ.lam : ℕ) : ℚ) * ϑ.weights i := by rw [Rat.num_div_den]

/-- The label space `1^♯` satisfies `PaperLabels` (case (i)). -/
theorem paper_one : PaperLabels oneSharp :=
  Or.inl ⟨rfl, fun _ hr => hr⟩

/-- The label space `ϑ₁^♯ × (1/λ)^♯` of a weight sequence `ϑ` satisfies `PaperLabels`
(case (ii), with `β = 1/λ` and `k = λ ϑ₁`). -/
theorem paper_theta (ϑ : WeightSeq) : PaperLabels (labelSpace ϑ) := by
  refine Or.inr ⟨rfl, ϑ.scaledWeight ⟨0, ϑ.hlen⟩, 1 / ((ϑ.lam : ℕ) : ℚ), ?_, ?_, ?_⟩
  · have hlam_pos : (0 : ℚ) < ((ϑ.lam : ℕ) : ℚ) := Nat.cast_pos.mpr ϑ.lam.pos
    have hk_rat : (0 : ℚ) < (ϑ.scaledWeight ⟨0, ϑ.hlen⟩ : ℚ) := by
      rw [weightSeq_scaledWeight_rat]
      exact mul_pos hlam_pos (ϑ.pos ⟨0, ϑ.hlen⟩)
    exact Nat.cast_pos.mp hk_rat
  · exact one_div_pos.mpr (Nat.cast_pos.mpr ϑ.lam.pos)
  · intro r hr
    have hlam_ne : ((ϑ.lam : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ϑ.lam.ne_zero
    have hkβ : (ϑ.scaledWeight ⟨0, ϑ.hlen⟩ : ℚ) * (1 / ((ϑ.lam : ℕ) : ℚ)) = ϑ.w1 := by
      rw [weightSeq_scaledWeight_rat, WeightSeq.w1]
      field_simp [hlam_ne]
    rw [hkβ]
    exact hr

/-! ## Polynomial leading-term calculation -/

private abbrev ιC : ℂ →+* VFU := ambientComplexFieldHom ambient.e

private theorem vfValueHom_ne_zero_of_eq_one {x : VFU} (hx : Values.vfValueHom x = 1) : x ≠ 0 := by
  intro h0
  subst h0
  rw [map_zero] at hx
  exact zero_ne_one hx

private theorem rvU_mul (x y : VFU) : rvU (x * y) = rvU x * rvU y :=
  RVOperations.rv_mul x y

private theorem rvU_pow (x : VFU) (n : ℕ) : rvU (x ^ n) = rvU x ^ n :=
  map_pow (RVOperations.rvHom (M := 𝕌)) x n

private theorem rvU_inv (x : VFU) : rvU x⁻¹ = (rvU x)⁻¹ :=
  map_inv₀ (RVOperations.rvHom (M := 𝕌)) x

private theorem vrv_rvU (x : VFU) : Values.vrv (rvU x) = Values.vfValueHom x := rfl

private theorem vfValueHom_eq_of_rvU_eq {x y : VFU} (h : rvU x = rvU y) :
    Values.vfValueHom x = Values.vfValueHom y :=
  congrArg Values.vrv h

private theorem rv_linear_generic (z z' : VFU)
    (hz : Values.vfValueHom z = 1)
    (he : rvU z = rvU z')
    (hg : ∀ c : ℂ, rvU z ≠ rvU (ιC c))
    (c : ℂ) :
    Values.vfValueHom (z - ιC c) = 1 ∧ rvU (z - ιC c) = rvU (z' - ιC c) := by
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero]
    exact ⟨hz, he⟩
  · have hιc_ne : ιC c ≠ 0 := map_ne_zero_iff ιC ιC.injective |>.mpr hc
    have hιc_val : Values.vfValueHom (ιC c) = 1 := Milnor.complex_value ambient c hc
    have hge : (1 : Values.GammaTop (M := 𝕌)) ≤ Values.vfValueHom (z - ιC c) := by
      have hmin := SpecialTransformations.Section9.vfValue_min_le_sub z (ιC c)
      rw [hz, hιc_val, min_self] at hmin
      exact hmin
    have hle : Values.vfValueHom (z - ιC c) ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have hclose : DiamondIntegral.Section2.vfValue (ιC c) <
          DiamondIntegral.Section2.vfValue (z - ιC c) := by
        change Values.vfValueHom (ιC c) < Values.vfValueHom (z - ιC c)
        rw [hιc_val]
        exact hlt
      exact hg c (DiamondIntegral.Section6.rv_eq_of_value_close hιc_ne hclose)
    have hval : Values.vfValueHom (z - ιC c) = 1 := le_antisymm hle hge
    have hz_ne : z ≠ 0 := vfValueHom_ne_zero_of_eq_one hz
    have hsub_ne : z - ιC c ≠ 0 := vfValueHom_ne_zero_of_eq_one hval
    have hzz' : Values.vfValueHom z < Values.vfValueHom (z' - z) := by
      exact (DiamondIntegral.Section6.rv_eq_iff_value_close hz_ne).mp he.symm
    have hrv_sub : rvU (z' - ιC c) = rvU (z - ιC c) := by
      apply DiamondIntegral.Section6.rv_eq_of_value_close hsub_ne
      change Values.vfValueHom (z - ιC c) < Values.vfValueHom ((z' - ιC c) - (z - ιC c))
      rw [hval, show (z' - ιC c) - (z - ιC c) = z' - z by ring]
      rwa [hz] at hzz'
    exact ⟨hval, hrv_sub.symm⟩

/-- If `z, z' ∈ VF(𝕌)` are units with the same leading term and that leading term is not the
leading term of any complex number, then for every nonzero `p ∈ ℂ[X]`, `p(z)` is a unit and
`rv(p(z)) = rv(p(z'))`. -/
theorem rv_generic_unit (z z' : VFU)
    (hz : Values.vfValueHom z = 1)
    (he : rvU z = rvU z')
    (hg : ∀ c : ℂ, rvU z ≠ rvU (ambientComplexFieldHom ambient.e c))
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    Values.vfValueHom (p.eval₂ (ambientComplexFieldHom ambient.e) z) = 1 ∧
      rvU (p.eval₂ (ambientComplexFieldHom ambient.e) z) =
        rvU (p.eval₂ (ambientComplexFieldHom ambient.e) z') := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hfac : p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := hsplit.eq_prod_roots
  have heval (w : VFU) :
      p.eval₂ ιC w = ιC p.leadingCoeff * (p.roots.map (fun a => w - ιC a)).prod := by
    conv_lhs => rw [hfac]
    change (Polynomial.eval₂RingHom ιC w)
      (Polynomial.C p.leadingCoeff *
        (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod) = _
    rw [map_mul, map_multiset_prod, Multiset.map_map]
    simp
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_val : Values.vfValueHom (ιC p.leadingCoeff) = 1 :=
    Milnor.complex_value ambient p.leadingCoeff hlc
  constructor
  · rw [heval z, map_mul, hlc_val, one_mul, map_multiset_prod, Multiset.map_map]
    have hall : ∀ x ∈ p.roots.map (Values.vfValueHom ∘ fun a => z - ιC a), x = 1 := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact (rv_linear_generic z z' hz he hg a).1
    exact Multiset.prod_eq_one hall
  · rw [heval z, heval z']
    change RVOperations.rvHom (ιC p.leadingCoeff * (p.roots.map (fun a => z - ιC a)).prod) =
      RVOperations.rvHom (ιC p.leadingCoeff * (p.roots.map (fun a => z' - ιC a)).prod)
    rw [map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro a _
    exact (rv_linear_generic z z' hz he hg a).2

private theorem poly_complex_integral (p : Polynomial ℂ) {w : VFU}
    (hw : 1 ≤ Values.vfValueHom w) :
    1 ≤ Values.vfValueHom (p.eval₂ ιC w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add]
    exact Milnor.value_add_ge ambient hp hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    refine one_le_mul ?_ (one_le_pow_of_one_le' hw n)
    by_cases ha : a = 0
    · subst ha
      rw [map_zero, map_zero, ← Values.infinity_eq_zero]
      exact Values.le_infinity _
    · exact (Milnor.complex_value ambient a ha).symm.le

private theorem poly_poly_complex_integral (R : Polynomial (Polynomial ℂ)) {w u : VFU}
    (hw : 1 ≤ Values.vfValueHom w) (hu : 1 ≤ Values.vfValueHom u) :
    1 ≤ Values.vfValueHom (R.eval₂ (Polynomial.eval₂RingHom ιC w) u) := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.eval₂_add]
    exact Milnor.value_add_ge ambient hP hQ
  | monomial n p =>
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    exact one_le_mul (poly_complex_integral p hw) (one_le_pow_of_one_le' hu n)

private theorem rv_poly_complex_eq (q : Polynomial ℂ) {t t' : VFU}
    (ht : 1 < Values.vfValueHom t) (he : rvU t = rvU t') :
    rvU (q.eval₂ ιC t) = rvU (q.eval₂ ιC t') := by
  let eE : ℂ →+* Remark815.EE ambient :=
    { toFun := fun c => ⟨ιC c, ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one ιC)
      map_mul' := fun x y => Subtype.ext (map_mul ιC x y)
      map_zero' := Subtype.ext (map_zero ιC)
      map_add' := fun x y => Subtype.ext (map_add ιC x y) }
  have heval (u : VFU) : q.eval₂ ιC u = (q.map eE).eval₂ (Remark815.EE ambient).subtype u := by
    rw [Polynomial.eval₂_map]
    rfl
  rw [heval t, heval t']
  exact DiamondIntegral.Section8.SameType.rv_poly_eq
    (Remark815.EE ambient) (Remark815.EE_value ambient) (q.map eE) ht he

/-- For `v(t) > 0`, `v(z) = 0`, `rv(t) = rv(t')`, `rv(z) = rv(z')`, and either `z = z' ∈ ℂ` or
`rv(z)` not the leading term of any complex number, every complex polynomial `f(X₀, X₁)` satisfies
`rv(f(z t^k, t)) = rv(f(z' t'^k, t'))`. -/
theorem rv_weighted (k : ℕ) (t t' z z' : VFU)
    (ht : 1 < Values.vfValueHom t)
    (he : rvU t = rvU t')
    (hz : Values.vfValueHom z = 1)
    (hez : rvU z = rvU z')
    (hc :
      (∃ c : ℂ, z = ambientComplexFieldHom ambient.e c ∧
        z' = ambientComplexFieldHom ambient.e c) ∨
      (∀ c : ℂ, rvU z ≠ rvU (ambientComplexFieldHom ambient.e c)))
    (f : MvPolynomial (Fin 2) ℂ) :
    rvU (cEval f ![z * t ^ k, t]) = rvU (cEval f ![z' * t' ^ k, t']) := by
  have ht' : 1 < Values.vfValueHom t' := by
    rwa [← vfValueHom_eq_of_rvU_eq he]
  have hz' : Values.vfValueHom z' = 1 := by
    rw [← vfValueHom_eq_of_rvU_eq hez, hz]
  rcases hc with ⟨c, rfl, rfl⟩ | hg
  · -- Constant branch: substitute `Y = c` inside `ℂ[X]` first to handle any cancellation.
    let φ : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C c * Polynomial.X ^ k, Polynomial.X]
    have hsub (u : VFU) : cEval f ![ιC c * u ^ k, u] = (φ f).eval₂ ιC u := by
      have hhom : (MvPolynomial.eval₂Hom ιC ![ιC c * u ^ k, u]) =
          (Polynomial.eval₂RingHom ιC u).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [φ]
        · intro i
          fin_cases i <;> simp [φ]
      change MvPolynomial.eval ![ιC c * u ^ k, u] (MvPolynomial.map ιC f) = _
      rw [MvPolynomial.eval_map]
      exact RingHom.congr_fun hhom f
    rw [hsub t, hsub t']
    exact rv_poly_complex_eq (φ f) ht he
  · -- Generic branch: substitute into `(ℂ[Y])[T]` and factor out the lowest power of `T`.
    let ψ : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ k, Polynomial.X]
    have hsub (w u : VFU) :
        cEval f ![w * u ^ k, u] = (ψ f).eval₂ (Polynomial.eval₂RingHom ιC w) u := by
      have hhom : (MvPolynomial.eval₂Hom ιC ![w * u ^ k, u]) =
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom ιC w) u).comp ψ := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [ψ]
        · intro i
          fin_cases i <;> simp [ψ]
      change MvPolynomial.eval ![w * u ^ k, u] (MvPolynomial.map ιC f) = _
      rw [MvPolynomial.eval_map]
      exact RingHom.congr_fun hhom f
    rw [hsub z t, hsub z' t']
    set H : Polynomial (Polynomial ℂ) := ψ f
    by_cases hH : H = 0
    · simp [hH]
    · set j : ℕ := H.natTrailingDegree
      have hdvd : Polynomial.X ^ j ∣ H :=
        Polynomial.X_pow_dvd_iff.mpr fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
      obtain ⟨Q, hHQ⟩ := hdvd
      set b : Polynomial ℂ := Q.coeff 0
      have hb_eq : H.coeff j = b := by
        have hc0 := Polynomial.coeff_X_pow_mul Q j 0
        rw [zero_add, ← hHQ] at hc0
        exact hc0
      have hb_ne : b ≠ 0 := by
        rw [← hb_eq]
        exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hH
      have hXdvd : Polynomial.X ∣ Q - Polynomial.C b := by
        rw [Polynomial.X_dvd_iff]
        simp [b]
      obtain ⟨R, hQR⟩ := hXdvd
      have hH_decomp : H = Polynomial.X ^ j * (Polynomial.C b + Polynomial.X * R) := by
        have hQ : Q = Polynomial.C b + Polynomial.X * R := by
          rw [← hQR]
          ring
        rw [hHQ, hQ]
      have heval_decomp (w u : VFU) :
          H.eval₂ (Polynomial.eval₂RingHom ιC w) u =
            u ^ j * (b.eval₂ ιC w + u * R.eval₂ (Polynomial.eval₂RingHom ιC w) u) := by
        conv_lhs => rw [hH_decomp]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      have hgen := rv_generic_unit z z' hz hez hg b hb_ne
      have hbz_val : Values.vfValueHom (b.eval₂ ιC z) = 1 := hgen.1
      have hbz'_val : Values.vfValueHom (b.eval₂ ιC z') = 1 := by
        rw [← vfValueHom_eq_of_rvU_eq hgen.2, hbz_val]
      have hbz_ne : b.eval₂ ιC z ≠ 0 := vfValueHom_ne_zero_of_eq_one hbz_val
      have hbz'_ne : b.eval₂ ιC z' ≠ 0 := vfValueHom_ne_zero_of_eq_one hbz'_val
      have hlead (w u : VFU) (hw : Values.vfValueHom w = 1) (hu : 1 < Values.vfValueHom u)
          (hbw : Values.vfValueHom (b.eval₂ ιC w) = 1) (hbw_ne : b.eval₂ ιC w ≠ 0) :
          rvU (b.eval₂ ιC w + u * R.eval₂ (Polynomial.eval₂RingHom ιC w) u) =
            rvU (b.eval₂ ιC w) := by
        apply DiamondIntegral.Section6.rv_eq_of_value_close hbw_ne
        change Values.vfValueHom (b.eval₂ ιC w) <
          Values.vfValueHom ((b.eval₂ ιC w + u * R.eval₂ (Polynomial.eval₂RingHom ιC w) u) -
            b.eval₂ ιC w)
        rw [hbw, add_sub_cancel_left, map_mul]
        exact hu.trans_le (le_mul_of_one_le_right' (poly_poly_complex_integral R hw.ge hu.le))
      rw [heval_decomp z t, heval_decomp z' t', rvU_mul, rvU_mul, rvU_pow, rvU_pow,
        hlead z t hz ht hbz_val hbz_ne, hlead z' t' hz' ht' hbz'_val hbz'_ne, he, hgen.2]

private theorem rv_univariate (t t' : VFU)
    (ht : 1 < Values.vfValueHom t) (he : rvU t = rvU t')
    (f : MvPolynomial (Fin 1) ℂ) :
    rvU (cEval f ![t]) = rvU (cEval f ![t']) := by
  let φ : MvPolynomial (Fin 1) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X]
  have hsub (u : VFU) : cEval f ![u] = (φ f).eval₂ ιC u := by
    have hhom : MvPolynomial.eval₂Hom ιC ![u] = (Polynomial.eval₂RingHom ιC u).comp φ := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [φ]
      · intro i
        fin_cases i
        simp [φ]
    change MvPolynomial.eval ![u] (MvPolynomial.map ιC f) = _
    rw [MvPolynomial.eval_map]
    exact RingHom.congr_fun hhom f
  rw [hsub t, hsub t']
  exact rv_poly_complex_eq (φ f) ht he

/-! ## Good representatives and stable loci -/

/-- A good VF representative `a` of an RV tuple `r`: `rv(a) = r`, and `a` lies in a `Br r`-definable
locus of `VF^e` on which `rv(f(b))` is constant for every complex polynomial `f ∈ ℂ[X₁, …, X_e]`. -/
structure GoodRep {e : ℕ} (r : Fin e → RV0U) where
  a : Fin e → VFU
  rv_eq : DiamondIntegral.Section2.tupleRV 𝕌 a = r
  locus : GammaGroundDefSet ambient.hc (Br r) (rawVFSpace (M := 𝕌) e)
  mem : a ∈ locus.carrier
  stable : ∀ b ∈ locus.carrier, ∀ f : MvPolynomial (Fin e) ℂ,
    rvU (cEval f a) = rvU (cEval f b)

private theorem ratVal_pos_gt_one {q : ℚ} (hq : 0 < q) : (1 : GammaU) < ratVal q := by
  rw [← ι_lt_iff, ι_one, ι_qpow]
  have ht : (0 : Hull GammaU) < ι tVal := pos_ι_of_one_lt (one_lt_uniformizerValue ambient)
  simpa only [zero_smul] using smul_lt_smul_of_pos_right hq ht

private theorem ratVal_pow_eq (q : ℚ) (n : ℕ) : ratVal q ^ n = ratVal ((n : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem vrv_ne_zero_of_eq_gamma {u : RV0U} {γ : GammaU} (h : Values.vrv u = γ.val) :
    u ≠ 0 := by
  intro hu
  subst hu
  rw [RVOperations.vrv_zero, ← Values.infinity_eq_zero] at h
  exact γ.property h.symm

private theorem vf_ne_zero_of_value_eq_gamma {x : VFU} {γ : GammaU}
    (h : Values.vfValueHom x = γ.val) : x ≠ 0 := by
  intro hx
  subst hx
  rw [map_zero, ← Values.infinity_eq_zero] at h
  exact γ.property h.symm

private def rvFibreLocus {e : ℕ} (r : Fin e → RV0U) :
    GammaGroundDefSet ambient.hc (Br r) (rawVFSpace (M := 𝕌) e) where
  carrier := {b : Fin e → VFU | DiamondIntegral.Section2.tupleRV 𝕌 b = r}
  definable := by
    let f : GammaGroundMap
        (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e))
        (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e)) :=
      GammaGroundMap.ofReal (universalTupleRVMap S0_base.real e)
    let c : (rawRVSpace (M := 𝕌) e).domain := ⟨rvValues r, ⟨r, rfl⟩⟩
    have hc : (rawRVSpace (M := 𝕌) e).decode c = r := decode_rvValues r
    have hfib := (f.fibre ⟨r, Set.mem_univ _⟩ c hc).definable
    exact hfib.congr fun b => by
      change (∃ a : GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e),
        a.val = b ∧ f a = ⟨r, Set.mem_univ _⟩) ↔ DiamondIntegral.Section2.tupleRV 𝕌 b = r
      constructor
      · rintro ⟨a, rfl, hfa⟩
        exact congrArg Subtype.val hfa
      · intro hbr
        exact ⟨⟨b, Set.mem_univ _⟩, rfl, Subtype.ext hbr⟩

private theorem polyZero_definable {e : ℕ} {B : Base (M := 𝕌)}
    (hC : Remark815.CC ambient ⊆ B.real) (g : MvPolynomial (Fin e) ℂ) :
    GammaGroundDefinable ambient.hc B (rawVFSpace (M := 𝕌) e)
      {b : Fin e → VFU | cEval g b = 0} := by
  apply GammaGroundDefinable.of_real
  have hp := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) (S := B.real)
    (Milnor.fN ambient g) (fun d => hC (Remark815.CC_coeff ambient g d))
  change @Set.DefinableFun 𝕌 LRV (CanonicalStructure.normalize (M := 𝕌)) (Fin e ⊕ Fin 0) B.real
    (SpecialTransformations.Section5.mvPolynomialCode (m := 0) (Milnor.fN ambient g)) at hp
  rw [SpecialTransformations.Section4.canonical_normalize_eq ambient.hc] at hp
  have h0 : B.real.DefinableFun LRV (fun _ : Fin e ⊕ Fin 0 → 𝕌 => (0 : VFU).val) :=
    LRV.definableFun_const _ (hC (Remark815.CC_zero ambient))
  have hzero : B.real.Definable LRV {z : Fin e ⊕ Fin 0 → 𝕌 |
      SpecialTransformations.Section5.mvPolynomialCode (m := 0) (Milnor.fN ambient g) z =
        (0 : VFU).val} :=
    hp.ofPred_eq h0
  let emb : Fin e ⊕ Fin 0 → Fin e := Sum.elim id Fin.elim0
  have hpre : B.real.Definable LRV
      ((fun w : Fin e → 𝕌 => w ∘ emb) ⁻¹' {z : Fin e ⊕ Fin 0 → 𝕌 |
        SpecialTransformations.Section5.mvPolynomialCode (m := 0) (Milnor.fN ambient g) z =
          (0 : VFU).val}) :=
    hzero.preimage_comp emb
  have hdom : B.real.Definable LRV (rawVFSpace (M := 𝕌) e).domain :=
    (rawVFSpace (M := 𝕌) e).domain_definable.mono (Set.empty_subset B.real)
  change B.real.Definable LRV ((rawVFSpace (M := 𝕌) e).preimage {b | cEval g b = 0})
  convert hdom.inter hpre using 1
  ext w
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hg0⟩
    refine ⟨hw, ?_⟩
    set b := (rawVFSpace (M := 𝕌) e).decode ⟨w, hw⟩
    have hdec : vfValues b = w :=
      Space.ofEmbedding_decode vfValues vfValues_injective
        (rawVFSpace (M := 𝕌) e).domain_definable ⟨w, hw⟩
    have hcode := SpecialTransformations.Section5.mvPolynomialCode_eq (m := 0)
      (Milnor.fN ambient g) (w ∘ emb) b (fun i => by
        change w i = (b i).val
        exact (congrFun hdec i).symm)
    rw [hcode]
    exact congrArg Subtype.val hg0
  · rintro ⟨hw, hcode0⟩
    refine ⟨hw, ?_⟩
    set b := (rawVFSpace (M := 𝕌) e).decode ⟨w, hw⟩
    have hdec : vfValues b = w :=
      Space.ofEmbedding_decode vfValues vfValues_injective
        (rawVFSpace (M := 𝕌) e).domain_definable ⟨w, hw⟩
    have hcode := SpecialTransformations.Section5.mvPolynomialCode_eq (m := 0)
      (Milnor.fN ambient g) (w ∘ emb) b (fun i => by
        change w i = (b i).val
        exact (congrFun hdec i).symm)
    rw [hcode] at hcode0
    exact Subtype.ext hcode0

/-- Every label `r` in a `PaperLabels` label space admits a `GoodRep`. -/
theorem goodRep_exists {e : ℕ} {Λ : Labels e} (hΛ : PaperLabels Λ) (r : Λ) :
    Nonempty (GoodRep r.val) := by
  rcases hΛ with ⟨rfl, h1⟩ | ⟨rfl, k, β, hk, hβ, h2⟩
  · -- Case (i): `e = 1`, `v_rv(r 0) = 1`.
    have hv0 : Values.vrv (r.val 0) = (ratVal 1).val := h1 r.val r.property
    obtain ⟨T, hT⟩ := CanonicalRV.encodedRv_surjective (r.val 0)
    have hT_rv : rvU T = r.val 0 := hT
    have hT_gt : (1 : Values.GammaTop (M := 𝕌)) < Values.vfValueHom T := by
      rw [← vrv_rvU, hT_rv, hv0, ratVal_one]
      exact one_lt_uniformizerValue ambient
    let a : Fin 1 → VFU := ![T]
    have ha_rv : DiamondIntegral.Section2.tupleRV 𝕌 a = r.val := by
      funext i
      fin_cases i
      exact hT_rv
    refine ⟨⟨a, ha_rv, rvFibreLocus r.val, ha_rv, ?_⟩⟩
    intro b hb f
    have hb0 : rvU (b 0) = r.val 0 := congrFun hb 0
    have hbeq : b = ![b 0] := by
      funext i
      fin_cases i
      rfl
    rw [hbeq]
    exact rv_univariate T (b 0) hT_gt (hT_rv.trans hb0.symm) f
  · -- Case (ii): `e = 2`, `v_rv(r 0) = k β`, `v_rv(r 1) = β` with `k > 0`, `β > 0`.
    have hv0 : Values.vrv (r.val 0) = (ratVal ((k : ℚ) * β)).val := (h2 r.val r.property).1
    have hv1 : Values.vrv (r.val 1) = (ratVal β).val := (h2 r.val r.property).2
    obtain ⟨T, hT⟩ := CanonicalRV.encodedRv_surjective (r.val 1)
    have hT_rv : rvU T = r.val 1 := hT
    have hT_val : Values.vfValueHom T = (ratVal β).val := by
      rw [← vrv_rvU, hT_rv, hv1]
    have hT_gt : (1 : Values.GammaTop (M := 𝕌)) < Values.vfValueHom T := by
      rw [hT_val]
      exact ratVal_pos_gt_one hβ
    have hr1_ne : r.val 1 ≠ 0 := vrv_ne_zero_of_eq_gamma hv1
    have hr1k_ne : r.val 1 ^ k ≠ 0 := pow_ne_zero k hr1_ne
    let ζ : RV0U := r.val 0 * (r.val 1 ^ k)⁻¹
    have hζ_mul : ζ * r.val 1 ^ k = r.val 0 := inv_mul_cancel_right₀ hr1k_ne (r.val 0)
    have hv_pow : Values.vrv (r.val 1 ^ k) = (ratVal ((k : ℚ) * β)).val := by
      change RVOperations.vrvHom (r.val 1 ^ k) = _
      rw [map_pow]
      change Values.vrv (r.val 1) ^ k = _
      rw [hv1]
      change Values.gammaValHom (ratVal β) ^ k = Values.gammaValHom (ratVal ((k : ℚ) * β))
      rw [← map_pow, ratVal_pow_eq]
    have hζ_val : Values.vrv ζ = 1 := by
      have hmul : Values.vrv ζ * Values.vrv (r.val 1 ^ k) = Values.vrv (r.val 0) := by
        rw [← RVOperations.vrv_mul, hζ_mul]
      rw [hv_pow, hv0] at hmul
      have hγ_ne : ((ratVal ((k : ℚ) * β)).val : Values.GammaTop (M := 𝕌)) ≠ 0 := by
        rw [← Values.infinity_eq_zero]
        exact (ratVal ((k : ℚ) * β)).property
      exact mul_right_cancel₀ hγ_ne (hmul.trans (one_mul _).symm)
    by_cases hcomplex : ∃ c : ℂ, ζ = rvU (ιC c)
    · -- Constant branch: `ζ = rv(c)` for some `c ∈ ℂ`.
      obtain ⟨c, hcζ⟩ := hcomplex
      let Z : VFU := ιC c
      let a : Fin 2 → VFU := ![Z * T ^ k, T]
      have hZ_val : Values.vfValueHom Z = 1 := by
        rw [← vrv_rvU, ← hcζ, hζ_val]
      have ha_rv : DiamondIntegral.Section2.tupleRV 𝕌 a = r.val := by
        funext i
        fin_cases i
        · change rvU (Z * T ^ k) = r.val 0
          rw [rvU_mul, rvU_pow, hT_rv, ← hcζ, hζ_mul]
        · exact hT_rv
      let gpoly : MvPolynomial (Fin 2) ℂ :=
        MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1 ^ k
      have hgpoly_zero (b : Fin 2 → VFU) : cEval gpoly b = 0 ↔ b 0 = ιC c * b 1 ^ k := by
        have hev : cEval gpoly b = b 0 - ιC c * b 1 ^ k := by
          unfold cEval Milnor.fN
          rw [MvPolynomial.eval_map]
          simp only [gpoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
            MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
        rw [hev, sub_eq_zero]
      let eqLocus : GammaGroundDefSet ambient.hc (Br r.val) (rawVFSpace (M := 𝕌) 2) :=
        ⟨{b | b 0 = ιC c * b 1 ^ k},
          (polyZero_definable (B := Br r.val) Set.subset_union_left gpoly).congr hgpoly_zero⟩
      let locus : GammaGroundDefSet ambient.hc (Br r.val) (rawVFSpace (M := 𝕌) 2) :=
        ⟨(rvFibreLocus r.val).carrier ∩ eqLocus.carrier,
          (rvFibreLocus r.val).definable.inter eqLocus.definable⟩
      have ha_mem : a ∈ locus.carrier := ⟨ha_rv, rfl⟩
      refine ⟨⟨a, ha_rv, locus, ha_mem, ?_⟩⟩
      intro b hb f
      have hb_rv : DiamondIntegral.Section2.tupleRV 𝕌 b = r.val := hb.1
      have hb_eq : b 0 = ιC c * b 1 ^ k := hb.2
      have hbeq : b = ![Z * b 1 ^ k, b 1] := by
        funext i
        fin_cases i
        · exact hb_eq
        · rfl
      have htb : rvU T = rvU (b 1) := hT_rv.trans (congrFun hb_rv 1).symm
      rw [hbeq]
      exact rv_weighted k T (b 1) Z Z hT_gt htb hZ_val rfl (Or.inl ⟨c, rfl, rfl⟩) f
    · -- Generic branch: `ζ` is not the leading term of any complex number.
      push Not at hcomplex
      obtain ⟨Z, hZ⟩ := CanonicalRV.encodedRv_surjective ζ
      have hZ_rv : rvU Z = ζ := hZ
      have hZ_val : Values.vfValueHom Z = 1 := by
        rw [← vrv_rvU, hZ_rv, hζ_val]
      have hZ_gen : ∀ c : ℂ, rvU Z ≠ rvU (ιC c) := fun c => by
        rw [hZ_rv]
        exact hcomplex c
      let a : Fin 2 → VFU := ![Z * T ^ k, T]
      have ha_rv : DiamondIntegral.Section2.tupleRV 𝕌 a = r.val := by
        funext i
        fin_cases i
        · change rvU (Z * T ^ k) = r.val 0
          rw [rvU_mul, rvU_pow, hZ_rv, hT_rv, hζ_mul]
        · exact hT_rv
      refine ⟨⟨a, ha_rv, rvFibreLocus r.val, ha_rv, ?_⟩⟩
      intro b hb f
      have hb0 : rvU (b 0) = r.val 0 := congrFun hb 0
      have hb1 : rvU (b 1) = r.val 1 := congrFun hb 1
      have hb1_val : Values.vfValueHom (b 1) = (ratVal β).val := by
        rw [← vrv_rvU, hb1, hv1]
      have hb1_ne : b 1 ≠ 0 := vf_ne_zero_of_value_eq_gamma hb1_val
      have hb1k_ne : b 1 ^ k ≠ 0 := pow_ne_zero k hb1_ne
      let z' : VFU := b 0 * (b 1 ^ k)⁻¹
      have hbeq : b = ![z' * b 1 ^ k, b 1] := by
        funext i
        fin_cases i
        · exact (inv_mul_cancel_right₀ hb1k_ne (b 0)).symm
        · rfl
      have hz'_rv : rvU Z = rvU z' := by
        rw [hZ_rv]
        change ζ = rvU (b 0 * (b 1 ^ k)⁻¹)
        rw [rvU_mul, rvU_inv, rvU_pow, hb0, hb1]
      rw [hbeq]
      exact rv_weighted k T (b 1) Z z' hT_gt (hT_rv.trans hb1.symm) hZ_val hz'_rv (Or.inr hZ_gen) f

/-! ## Pure RV descent -/

/-- A set of `RV`-tuples definable over `Vr r g.a = 𝕊₀ ∪ {r} ∪ {a}` is already definable over
`Br r = 𝕊₀ ∪ {r}`: promote `a` into a `VF`-variable, apply Lemma 3.1 over `Br r`, restrict to the
stable locus `g.locus`, and project onto the `RV`-coordinates. -/
theorem GoodRep.descend {e : ℕ} {r : Fin e → RV0U} (g : GoodRep r) :
    RVTransfer (Vr r g.a) (Br r) := by
  intro m D hD
  -- 1. Promote the VF tuple `g.a` out of the parameters over `Br r`.
  have hD' : DefinableOverBase ⟨(Br r).real ∪ Set.range (vfValues g.a), (Br r).gamma⟩
      (fun _ : Fin m => SortTag.rv) D := hD
  obtain ⟨P, hP, hrow⟩ := IntegrationInACVF.Section6.gamma_tuple_parameter_promotion
    (Br r) (fun _ : Fin e => SortTag.vf) (fun _ : Fin m => SortTag.rv)
    (vfValues g.a) (fun i => (g.a i).property) D hD'
  -- 2. Package the mixed relation as a `GammaGroundDefSet` over `Br r`.
  let A : GammaGroundDefSet ambient.hc (Br r) (rawMixedSpace (M := 𝕌) e m) :=
    DiamondIntegral.Section5.nativeMixedOfRaw (hc := ambient.hc) _ hP
  have hA_mem (x : Fin e → VFU) (w : Fin m → RV0U) :
      (x, w) ∈ A.carrier ↔ (vfValues x, rvValues w) ∈ P := by
    change ((fun i => DiamondIntegral.Section5.nativeMixedCode (x, w) (Fin.castAdd m i)),
      fun j => DiamondIntegral.Section5.nativeMixedCode (x, w) (Fin.natAdd e j)) ∈ P ↔ _
    have hl : (fun i => DiamondIntegral.Section5.nativeMixedCode (x, w) (Fin.castAdd m i)) =
        vfValues x := by
      funext i
      exact Fin.append_left (vfValues x) (rvValues w) i
    have hr : (fun j => DiamondIntegral.Section5.nativeMixedCode (x, w) (Fin.natAdd e j)) =
        rvValues w := by
      funext j
      exact Fin.append_right (vfValues x) (rvValues w) j
    rw [hl, hr]
  have hA_ga (w : Fin m → RV0U) : (g.a, w) ∈ A.carrier ↔ rvValues w ∈ D := by
    rw [hA_mem, ← hrow]
    rfl
  -- 3. Apply Lemma 3.1 over `Br r` (its VF parameters are all in `ℂ`).
  have hBr_vf : ∀ b ∈ (Br r).real, iVF b → b ∈ Remark815.CC ambient := by
    intro b hb hbVF
    rcases hb with hC | ⟨i, rfl⟩
    · exact hC
    · have hh := CanonicalStructure.sort_unique (inferInstance : 𝕌 ⊨ Axioms.ACVF)
        (s := .vf) (t := .rv) hbVF (r i).property
      cases hh
  obtain ⟨s, F, hF⟩ := lemma_3_1_params (Br r) hBr_vf A
  -- 4. By stability on `g.locus`, every point of `g.locus` has the same RV fiber as `g.a`.
  have hfibre_eq : ∀ b ∈ g.locus.carrier, ∀ w : Fin m → RV0U,
      (g.a, w) ∈ A.carrier ↔ (b, w) ∈ A.carrier := fun b hb w =>
    hF g.a b (fun j => g.stable b hb (F j)) w
  -- 5–6. Intersect `A` with `g.locus × RV₀^m` and project onto `RV₀^m`.
  have hL : GammaGroundDefinable ambient.hc (Br r) (rawMixedSpace (M := 𝕌) e m)
      {p : (Fin e → VFU) × (Fin m → RV0U) | p.1 ∈ g.locus.carrier} :=
    g.locus.definable.preimage
      (universalProductFst (rawVFSpace (M := 𝕌) e) (rawRVSpace (M := 𝕌) m) (Br r).real)
  have hProj : GammaGroundDefinable ambient.hc (Br r) (rawRVSpace (M := 𝕌) m)
      {w : Fin m → RV0U | ∃ p ∈ A.carrier ∩ {p | p.1 ∈ g.locus.carrier}, p.2 = w} :=
    (A.definable.inter hL).image
      (universalProductSnd (rawVFSpace (M := 𝕌) e) (rawRVSpace (M := 𝕌) m) (Br r).real)
  let D' : GammaGroundDefSet ambient.hc (Br r) (rawRVSpace (M := 𝕌) m) := ⟨_, hProj⟩
  -- 7. Identify the projected raw RV set with `D`.
  have hD'_eq : DiamondIntegral.Section4.Section3RVCodeBridge.rawDomain D' = D := by
    ext x
    constructor
    · rintro ⟨w, ⟨⟨b, w'⟩, ⟨hbw, hb⟩, rfl⟩, rfl⟩
      exact (hA_ga w').mp ((hfibre_eq b hb w').mpr hbw)
    · intro hx
      let w : Fin m → RV0U := fun j => ⟨x j, hD.proper x hx j⟩
      have hw_val : rvValues w = x := rfl
      refine ⟨w, ⟨(g.a, w), ⟨(hA_ga w).mpr (hw_val.symm ▸ hx), g.mem⟩, rfl⟩, hw_val⟩
  rw [← hD'_eq]
  exact DiamondIntegral.Section4.Section3RVCodeBridge.rawDomain_definable D'

end AllExponent.Section4
