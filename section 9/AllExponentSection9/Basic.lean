import AllExponentSection8

/-! # Section 9: common definitions (a polynomial in the second function)

Throughout, `A ⊆ VF^n` and `g, f : A → VF` are definable over `ℂ` (in the paper, the tube `𝒳` and
the functions `g`, `f`), `N`, `M` are positive integers, `q = N/M = p/r` and `d = gcd(N, M)`, as in
Sections 7 and 8.

The polynomial of Proposition 9.1 is `P(Y) = ∑_{2 ≤ i ≤ ℓ} c_i Y^{m_i}` with `c_i ∈ ℂ^×` and
`M = m_2 < m_3 < … < m_ℓ`. These are exactly the complex polynomials `P` with
`P.natTrailingDegree = M ≥ 1`: then `P ≠ 0`, `P(0) = 0`, the exponents `m_i` are the degrees of the
nonzero monomials of `P`, `M` is the least one and `c_2 = P.trailingCoeff` (`trailingCoeff_ne_zero`,
`coeff_zero_eq_zero`). The statements take any `P : Polynomial ℂ` with
`hM : P.natTrailingDegree = M`.

* `polyEval P x = P(x)` for `x ∈ VF`; `polyCompMap h P = P ∘ h`; `sumPolyMap g f N P = g^N + P(f)`;
  `milnorSumPoly A g f N P = 𝒮_{g^N + P(f)}`.
* `polyQ P M = Q`, with `Q(Y) = P(Y) / (c_2 Y^M)` (`eq_C_mul_X_pow_mul_polyQ`, `polyQ_eval_zero`).
* `contactMapP A g f N M P = g^N B^*`, with `B^* = 1 + c_2 U^d Q(f)` and `U = f^r / g^p`; on
  `{g ≠ 0}` it is `g^N + P(f)` (`contactMapP_apply_of_ne_zero`).
* `fPowSliceScaled`, `angularInputBc A g f N M c hc = B^c_{N,M}`: the class `B_{N,M}` with the second
  label multiplied by `c`.
* `negOneRootsScaled d c₂ = {c ∈ ℂ : c₂ c^d = −1}`; `contactClassP A g f N M P c = C_{q,P}(c; N)`;
  `contactTermP A g f N M P = K_{q,P}`.
* `polyPart A g f N P R hR`: the part of `𝒮_{g^N + P(f)}` on a subset `R ⊆ A` defined over `𝕊₀`. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8

/-! ## The polynomial `P` -/

/-- If `P.natTrailingDegree = M ≥ 1`, then `P ≠ 0`, so its trailing coefficient `c_2` is nonzero. -/
theorem trailingCoeff_ne_zero {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M) :
    P.trailingCoeff ≠ 0 := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hM
    exact (PNat.ne_zero M) (by exact_mod_cast hM.symm)
  exact mt Polynomial.trailingCoeff_eq_zero.mp hP

/-- If `P.natTrailingDegree = M ≥ 1`, then `P` has no constant term. -/
theorem coeff_zero_eq_zero {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M) :
    P.coeff 0 = 0 := by
  apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
  rw [hM]
  exact M.pos

/-- The polynomial `Q(Y) = P(Y) / (c_2 Y^M)`, with `c_2` the trailing coefficient of `P`. -/
def polyQ (P : Polynomial ℂ) (M : ℕ) : Polynomial ℂ :=
  Polynomial.C P.trailingCoeff⁻¹ * (P /ₘ Polynomial.X ^ M)

/-- `P(Y) = c_2 Y^M Q(Y)`. -/
theorem eq_C_mul_X_pow_mul_polyQ {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M) :
    P = Polynomial.C P.trailingCoeff * Polynomial.X ^ (M : ℕ) * polyQ P M := by
  have hdvd : Polynomial.X ^ (M : ℕ) ∣ P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hM ▸ hd)
  have hmon : (Polynomial.X ^ (M : ℕ) : Polynomial ℂ).Monic := Polynomial.monic_X_pow (M : ℕ)
  have hmod : P %ₘ (Polynomial.X ^ (M : ℕ)) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
  have hdiv : Polynomial.X ^ (M : ℕ) * (P /ₘ Polynomial.X ^ (M : ℕ)) = P := by
    have h := Polynomial.modByMonic_add_div P (Polynomial.X ^ (M : ℕ))
    rw [hmod, zero_add] at h
    exact h
  have hc2 : P.trailingCoeff ≠ 0 := trailingCoeff_ne_zero hM
  unfold polyQ
  calc
    P = Polynomial.X ^ (M : ℕ) * (P /ₘ Polynomial.X ^ (M : ℕ)) := hdiv.symm
    _ = 1 * (Polynomial.X ^ (M : ℕ) * (P /ₘ Polynomial.X ^ (M : ℕ))) := (one_mul _).symm
    _ = (Polynomial.C P.trailingCoeff * Polynomial.C P.trailingCoeff⁻¹) *
          (Polynomial.X ^ (M : ℕ) * (P /ₘ Polynomial.X ^ (M : ℕ))) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hc2, Polynomial.C_1]
    _ = Polynomial.C P.trailingCoeff * Polynomial.X ^ (M : ℕ) *
          (Polynomial.C P.trailingCoeff⁻¹ * (P /ₘ Polynomial.X ^ (M : ℕ))) := by ring

/-- `Q(0) = 1`. -/
theorem polyQ_eval_zero {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M) :
    (polyQ P M).eval 0 = 1 := by
  have hP : P = Polynomial.X ^ (M : ℕ) * (Polynomial.C P.trailingCoeff * polyQ P M) := by
    calc
      P = Polynomial.C P.trailingCoeff * Polynomial.X ^ (M : ℕ) * polyQ P M :=
        eq_C_mul_X_pow_mul_polyQ hM
      _ = Polynomial.X ^ (M : ℕ) * (Polynomial.C P.trailingCoeff * polyQ P M) := by ring
  have hcoeff := congrArg (fun R : Polynomial ℂ => R.coeff (M : ℕ)) hP
  have hlhs : P.coeff (M : ℕ) = P.trailingCoeff := by
    rw [← hM]
    rfl
  have hrhs : (Polynomial.X ^ (M : ℕ) * (Polynomial.C P.trailingCoeff * polyQ P M)).coeff (M : ℕ) =
      P.trailingCoeff * (polyQ P M).eval 0 := by
    simp only [Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hlhs, hrhs] at hcoeff
  exact mul_left_cancel₀ (trailingCoeff_ne_zero hM) (hcoeff.symm.trans (mul_one _).symm)

/-! ## Polynomials evaluated in `VF` -/

/-- `P(x)` for a complex polynomial `P` and `x ∈ VF`, through the embedding `ℂ ⊆ VF`. -/
abbrev polyEval (P : Polynomial ℂ) (x : VFU) : VFU :=
  P.eval₂ (ambientComplexFieldHom ambient.e) x

private theorem one_le_polyEval_value (S : Polynomial ℂ) {x : VFU}
    (hx : 1 ≤ Values.vfValueHom x) : 1 ≤ Values.vfValueHom (polyEval S x) := by
  induction S using Polynomial.induction_on with
  | C a =>
    rw [polyEval, Polynomial.eval₂_C]
    exact DiamondIntegral.Section8.Milnor.complex_value_ge ambient a
  | add p q hp hq =>
    rw [polyEval, Polynomial.eval₂_add]
    exact DiamondIntegral.Section8.Milnor.value_add_ge ambient hp hq
  | monomial n a ih =>
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hmul, polyEval, Polynomial.eval₂_mul, Polynomial.eval₂_X, map_mul]
    exact one_le_mul ih hx

private theorem vfValueHom_ne_zeroS9 {x : VFU} (hx : x ≠ 0) : Values.vfValueHom x ≠ 0 := by
  intro h
  apply hx
  change Values.vrv (CanonicalRV.encodedRv x) = 0 at h
  rw [← Values.infinity_eq_zero, Values.vrv_eq_infinity_iff] at h
  exact (CanonicalRV.encodedRv_zero_iff x).mp h

private theorem value_lt_mul_iffS9 {G z : VFU} (hG : G ≠ 0) :
    Values.vfValueHom G < Values.vfValueHom (G * z) ↔ 1 < Values.vfValueHom z := by
  rw [map_mul, mul_comm (Values.vfValueHom G)]
  have h : 1 * Values.vfValueHom G < Values.vfValueHom z * Values.vfValueHom G ↔
      1 < Values.vfValueHom z := by
    rw [lt_iff_not_ge, lt_iff_not_ge,
      DiamondIntegral.Section5.GammaQE.gammaTop_mul_le_mul_iff _ _ _ (vfValueHom_ne_zeroS9 hG)]
  simpa only [one_mul] using h

/-- If `v(x) > 0`, then `v(Q(x) − 1) > 0`. -/
theorem polyQ_eval_sub_one_value {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M)
    {x : VFU} (hx : 1 < Values.vfValueHom x) :
    1 < Values.vfValueHom (polyEval (polyQ P M) x - 1) := by
  let R : Polynomial ℂ := polyQ P M - 1
  have hR0 : R.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_one, polyQ_eval_zero hM, sub_self]
  obtain ⟨S, hS⟩ := Polynomial.X_dvd_iff.mpr hR0
  have heval : polyEval (polyQ P M) x - 1 = x * polyEval S x := by
    calc
      polyEval (polyQ P M) x - 1 = polyEval R x := by
        simp [R, polyEval, Polynomial.eval₂_sub, Polynomial.eval₂_one]
      _ = polyEval (Polynomial.X * S) x := by rw [hS]
      _ = x * polyEval S x := by
        simp [polyEval, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  rw [heval, map_mul]
  exact hx.trans_le (le_mul_of_one_le_right' (one_le_polyEval_value S hx.le))

/-- If `v(x) > 0` and `x ≠ 0`, then `P(x) = c_2 x^M (1 + o(1))`: `v(P(x) − c_2 x^M) > v(x^M)`. -/
theorem polyEval_sub_lead_value {P : Polynomial ℂ} {M : ℕ+} (hM : P.natTrailingDegree = M)
    {x : VFU} (hx : 1 < Values.vfValueHom x) (hx0 : x ≠ 0) :
    Values.vfValueHom (x ^ (M : ℕ)) <
      Values.vfValueHom (polyEval P x - cVF P.trailingCoeff * x ^ (M : ℕ)) := by
  have hP : polyEval P x = cVF P.trailingCoeff * x ^ (M : ℕ) * polyEval (polyQ P M) x := by
    conv_lhs => rw [eq_C_mul_X_pow_mul_polyQ hM]
    simp [polyEval, cVF, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hdiff : polyEval P x - cVF P.trailingCoeff * x ^ (M : ℕ) =
      x ^ (M : ℕ) * (cVF P.trailingCoeff * (polyEval (polyQ P M) x - 1)) := by
    rw [hP]
    ring
  rw [hdiff, value_lt_mul_iffS9 (pow_ne_zero _ hx0), map_mul,
    DiamondIntegral.Section8.Milnor.complex_value ambient P.trailingCoeff (trailingCoeff_ne_zero hM),
    one_mul]
  exact polyQ_eval_sub_one_value hM hx

variable {n : ℕ}

private def vfAddMapS9 (S : Set 𝕌) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 2) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 2
  let Q := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : Q.Carrier := fun _ => x 0 + x 1
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFAdd (z 0) (z 1)
  have hF : S.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfAdd)).comp
      (show S.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 0, z 1]) from by
        intro j
        fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change iVFAdd (vfValues (P.decode c) 0) (vfValues (P.decode c) 1) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

private def vfMulMapS9 (S : Set 𝕌) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 2) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 2
  let Q := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : Q.Carrier := fun _ => x 0 * x 1
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFMul (z 0) (z 1)
  have hF : S.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfMul)).comp
      (show S.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 0, z 1]) from by
        intro j
        fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change iVFMul (vfValues (P.decode c) 0) (vfValues (P.decode c) 1) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

private def vfConstMapS9 (c : ℂ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real) := by
  let P := rawVFSpace (M := 𝕌) 1
  let f (_ : P.Carrier) : P.Carrier := fun _ => cVF c
  let F (_ : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => (cVF c).val
  have hF : C_base.real.DefinableMap LRV F := fun _ =>
    LRV.definableFun_const _ (DiamondIntegral.Section8.Remark815.CC_complex ambient c)
  have hcode (x : P.domain) : vfValues (f (P.decode x)) = F x.val := by
    funext i
    rfl
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun x => ⟨f (P.decode x), hcode x⟩)
    (fun x => vfValues_injective ((vfValues_decode _).trans (hcode x).symm))

private def pairMapCS9 {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2)) :=
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  append.comp (h₁.pair h₂)

private def addMapCS9 {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let add := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfAddMapS9 C_base.real) (fun _ => Set.mem_univ _)
  add.comp (pairMapCS9 h₁ h₂)

private def mulMapCS9 {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let mul := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfMulMapS9 C_base.real) (fun _ => Set.mem_univ _)
  mul.comp (pairMapCS9 h₁ h₂)

private def constMapCS9 {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let cst := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfConstMapS9 c) (fun _ => Set.mem_univ _)
  cst.comp h

/-- The graph of `x ↦ P(h(x))` is definable over `ℂ`. -/
theorem polyCompMap_graph_definable
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (P : Polynomial ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : D, a.val = z.1 ∧ (fun _ : Fin 1 => polyEval P ((h a).val 0)) = z.2} := by
  induction P using Polynomial.induction_on with
  | C c =>
    apply (constMapCS9 h c).graph_definable.congr
    intro z
    simp only [Set.mem_ofPred_eq, polyEval, Polynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    let mp : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
      ⟨fun a => ⟨fun _ => polyEval p ((h a).val 0), Set.mem_univ _⟩, hp⟩
    let mq : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
      ⟨fun a => ⟨fun _ => polyEval q ((h a).val 0), Set.mem_univ _⟩, hq⟩
    apply (addMapCS9 mp mq).graph_definable.congr
    intro z
    change (∃ a : D, a.val = z.1 ∧
      (fun _ : Fin 1 => polyEval p ((h a).val 0) + polyEval q ((h a).val 0)) = z.2) ↔ _
    simp only [Set.mem_ofPred_eq, polyEval, Polynomial.eval₂_add]
  | monomial k c ih =>
    let mk : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
      ⟨fun a => ⟨fun _ => polyEval (Polynomial.C c * Polynomial.X ^ k) ((h a).val 0), Set.mem_univ _⟩, ih⟩
    apply (mulMapCS9 mk h).graph_definable.congr
    intro z
    change (∃ a : D, a.val = z.1 ∧
      (fun _ : Fin 1 => polyEval (Polynomial.C c * Polynomial.X ^ k) ((h a).val 0) * (h a).val 0) = z.2) ↔ _
    have hmul (x : VFU) :
        polyEval (Polynomial.C c * Polynomial.X ^ k) x * x =
          polyEval (Polynomial.C c * Polynomial.X ^ (k + 1)) x := by
      simp [polyEval, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
        pow_succ, mul_assoc]
    simp only [Set.mem_ofPred_eq, hmul]

/-- The map `P ∘ h : D → VF`, for a complex polynomial `P`. -/
def polyCompMap {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (P : Polynomial ℂ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => polyEval P ((h a).val 0), Set.mem_univ _⟩
  graph_definable := polyCompMap_graph_definable h P

/-- The graph of `x ↦ g(x)^N + P(f(x))` is definable over `ℂ`. -/
theorem sumPolyMap_graph_definable
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (g f : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N : ℕ) (P : Polynomial ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : D, a.val = z.1 ∧
        (fun _ : Fin 1 => (g a).val 0 ^ N + polyEval P ((f a).val 0)) = z.2} := by
  exact (addMapCS9 (powMap g N) (polyCompMap f P)).graph_definable

/-- The map `g^N + P(f) : D → VF`. -/
def sumPolyMap {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (g f : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N : ℕ) (P : Polynomial ℂ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (g a).val 0 ^ N + polyEval P ((f a).val 0), Set.mem_univ _⟩
  graph_definable := sumPolyMap_graph_definable g f N P

variable (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- `𝒮_{g^N + P(f)} = 𝒮_{g^N + P(f)}([A])`. -/
def milnorSumPoly (N : ℕ) (P : Polynomial ℂ) : KMuHatVar :=
  milnorOpC A (sumPolyMap g f N P)

/-- The part of `𝒮_{g^N + P(f)}` on a subset `R ⊆ A` definable over `𝕊₀`:
`Vol({x ∈ R : rv(g(x)^N + P(f(x))) = rv(t)})`. -/
def polyPart (N : ℕ) (P : Polynomial ℂ)
    (R : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (hR : R.carrier ⊆ A.carrier) : KMuHatVar :=
  milnorOp (mixedToS R) ((vfMapToS (mapCToS0 (sumPolyMap g f N P))).restrict hR)

/-! ## The classes `B^c_{N,M}` -/

/-- The map `c f^M` on the slice `N v(g) = M v(f) = 1`, regarded over `𝕊₀` (the polynomial
`c Y^M` composed with `f`). -/
def fPowSliceScaled (N M : ℕ+) (c : ℂ) :
    GammaGroundMap (equalSlice A g f N M) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
  (mapCToS0 (polyCompMap f (Polynomial.C c * Polynomial.X ^ (M : ℕ)))).restrict
    (equalSlice_subset A g f N M)

/-- `v(c f^M) = 1` on the slice, for `c ≠ 0`. -/
theorem fPowSliceScaled_value (N M : ℕ+) {c : ℂ} (hc : c ≠ 0) (x : equalSlice A g f N M) :
    Values.vfValueHom ((fPowSliceScaled A g f N M c x).val 0) = Values.vfValueHom tElem := by
  obtain ⟨a, ha, _, hf⟩ := x.property
  have heq : (⟨x.val, equalSlice_subset A g f N M x.property⟩ : A) = a := Subtype.ext ha.symm
  change Values.vfValueHom
    (polyEval (Polynomial.C c * Polynomial.X ^ (M : ℕ))
      ((f ⟨x.val, equalSlice_subset A g f N M x.property⟩).val 0)) = Values.vfValueHom tElem
  rw [heq]
  simp only [polyEval, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul]
  rw [DiamondIntegral.Section8.Milnor.complex_value ambient c hc, one_mul]
  exact hf

/-- **The class `B^c_{N,M}`** (Proposition 9.1 (iv)), for `c ∈ ℂ^×`: defined as `B_{N,M}`
(Definition 7.1) but with the second label multiplied by `c`,
`B^c_{N,M} = ∫^ac[{N v(g) = M v(f) = 1}, (rv(g^N), rv(c f^M))] ∈ K RV^ac_{(1,1)}[*] / (P − 1)`. -/
def angularInputBc (N M : ℕ+) (c : ℂ) (hc : c ≠ 0) : KLabelledRVModP (labelSpace WeightSeq.oneOne) :=
  intAc (pairLeadingTermMap (gPowSlice A g f N M) (fPowSliceScaled A g f N M c)
    (gPowSlice_value A g f N M) (fPowSliceScaled_value A g f N M hc))

private theorem pairLeadingTermMap_congr_rightS9
    {D : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {h₁ h₂ h₂' : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))}
    (heq : h₂ = h₂')
    (hv₁ : ∀ x : D, Values.vfValueHom ((h₁ x).val 0) = Values.vfValueHom tElem)
    (hv₂ : ∀ x : D, Values.vfValueHom ((h₂ x).val 0) = Values.vfValueHom tElem)
    (hv₂' : ∀ x : D, Values.vfValueHom ((h₂' x).val 0) = Values.vfValueHom tElem) :
    pairLeadingTermMap h₁ h₂ hv₁ hv₂ = pairLeadingTermMap h₁ h₂' hv₁ hv₂' := by
  subst heq
  rfl

/-- `B^1_{N,M} = B_{N,M}`. -/
theorem angularInputBc_one (N M : ℕ+) :
    angularInputBc A g f N M 1 one_ne_zero = angularInputB A g f N M := by
  have hmap : fPowSliceScaled A g f N M 1 = fPowSlice A g f N M := by
    apply GammaGroundMap.ext
    intro x
    apply Subtype.ext
    funext _
    change polyEval (Polynomial.C (1 : ℂ) * Polynomial.X ^ (M : ℕ))
        ((f ⟨x.val, equalSlice_subset A g f N M x.property⟩).val 0) =
      (f ⟨x.val, equalSlice_subset A g f N M x.property⟩).val 0 ^ (M : ℕ)
    simp [polyEval, Polynomial.eval₂_X_pow]
  unfold angularInputBc angularInputB
  rw [pairLeadingTermMap_congr_rightS9 hmap]

/-! ## Contact classes and the contact term of `P` -/

/-- The set `{c ∈ ℂ : c₂ c^d = −1}`, for `c₂ ≠ 0` and `d ≥ 1`: the `d`-th roots of `−c₂⁻¹`. -/
def negOneRootsScaled (d : ℕ) (c₂ : ℂ) : Finset ℂ := (Polynomial.nthRoots d (-c₂⁻¹)).toFinset

theorem mem_negOneRootsScaled {d : ℕ} (hd : 0 < d) {c₂ : ℂ} (hc₂ : c₂ ≠ 0) (c : ℂ) :
    c ∈ negOneRootsScaled d c₂ ↔ c₂ * c ^ d = -1 := by
  rw [negOneRootsScaled, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd]
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    have h' : c ^ d = -1 / c₂ := by
      rw [eq_div_iff hc₂, mul_comm]
      exact h
    rw [h', neg_div, one_div]

/-- For `c₂ = 1` these are the `d`-th roots of `−1`. -/
theorem negOneRootsScaled_one (d : ℕ) : negOneRootsScaled d 1 = negOneRoots d := by
  rw [negOneRootsScaled, negOneRoots, inv_one]

/-- The graph of `x ↦ g(x)^N (1 + c_2 U(x)^d Q(f(x)))` is definable over `ℂ`. -/
theorem contactMapP_graph_definable (N M : ℕ+) (P : Polynomial ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧
        (fun _ : Fin 1 => (g a).val 0 ^ (N : ℕ) *
          (1 + cVF P.trailingCoeff * (ratioMap A g f ((N : ℚ) / M) a).val 0 ^ Nat.gcd N M *
            polyEval (polyQ P M) ((f a).val 0))) = z.2} := by
  let m := mulMapCS9 (powMap g (N : ℕ))
    (addMapCS9 (constMapCS9 g 1)
      (mulMapCS9 (mulMapCS9 (constMapCS9 g P.trailingCoeff)
        (powMap (ratioMap A g f ((N : ℚ) / M)) (Nat.gcd N M)))
        (polyCompMap f (polyQ P M))))
  apply m.graph_definable.congr
  intro z
  have hone : cVF (1 : ℂ) = 1 := map_one (ambientComplexFieldHom ambient.e)
  change (∃ a : A, a.val = z.1 ∧
    (fun _ : Fin 1 => (g a).val 0 ^ (N : ℕ) *
      (cVF (1 : ℂ) + cVF P.trailingCoeff * (ratioMap A g f ((N : ℚ) / M) a).val 0 ^ Nat.gcd N M *
        polyEval (polyQ P M) ((f a).val 0))) = z.2) ↔ _
  simp only [Set.mem_ofPred_eq, hone]

/-- The function `g^N B^* : A → VF`, where `B^* = 1 + c_2 U^d Q(f)`, `U = f^r / g^p` (Section 7's
`ratioMap`, with `0⁻¹ = 0`), `q = N/M = p/r` and `d = gcd(N, M)`. -/
def contactMapP (N M : ℕ+) (P : Polynomial ℂ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (g a).val 0 ^ (N : ℕ) *
    (1 + cVF P.trailingCoeff * (ratioMap A g f ((N : ℚ) / M) a).val 0 ^ Nat.gcd N M *
      polyEval (polyQ P M) ((f a).val 0)), Set.mem_univ _⟩
  graph_definable := contactMapP_graph_definable A g f N M P

/-- On `{g ≠ 0}`, `g^N B^* = g^N + P(f)` (since `g^N U^d = f^M` and `P = c_2 Y^M Q`). -/
theorem contactMapP_apply_of_ne_zero (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M)
    (a : A) (ha : (g a).val 0 ≠ 0) :
    (contactMapP A g f N M P a).val 0 = (sumPolyMap g f N P a).val 0 := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  have hgp : ((g a).val 0 ^ q.num.natAbs) ^ d = (g a).val 0 ^ (N : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.num.natAbs d, show d * q.num.natAbs = N from slope_num N M]
  have hfp : ((f a).val 0 ^ q.den) ^ d = (f a).val 0 ^ (M : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.den d, show d * q.den = M from slope_den N M]
  have hratio : (g a).val 0 ^ (N : ℕ) * (ratioMap A g f q a).val 0 ^ d = (f a).val 0 ^ (M : ℕ) := by
    change (g a).val 0 ^ (N : ℕ) * ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) ^ d = _
    rw [mul_pow, inv_pow, hfp, hgp, mul_comm ((f a).val 0 ^ (M : ℕ)), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hP : polyEval P ((f a).val 0) =
      cVF P.trailingCoeff * (f a).val 0 ^ (M : ℕ) * polyEval (polyQ P M) ((f a).val 0) := by
    conv_lhs => rw [eq_C_mul_X_pow_mul_polyQ hM]
    simp [polyEval, cVF, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  change (g a).val 0 ^ (N : ℕ) *
    (1 + cVF P.trailingCoeff * (ratioMap A g f q a).val 0 ^ d *
      polyEval (polyQ P M) ((f a).val 0)) =
    (g a).val 0 ^ (N : ℕ) + polyEval P ((f a).val 0)
  rw [hP, ← hratio]
  ring

/-- **The contact class of `P`** (Proposition 9.1). For `q = N/M` and `c ∈ ℂ`,
`C_{q,P}(c; N) = 𝒮_{g^N B^*}([g ≠ 0, v(U − c) > 0])`. -/
def contactClassP (N M : ℕ+) (P : Polynomial ℂ) (c : ℂ) : KMuHatVar :=
  milnorOpC (contactSet A g f ((N : ℚ) / M) c)
    ((contactMapP A g f N M P).restrict (contactSet_subset A g f ((N : ℚ) / M) c))

/-- **The contact term of `P`** (Proposition 9.1).
`K_{q,P} = ∑_{c_2 c^d = −1} (C_{q,P}(c; N) + D_q(c))`, with `q = N/M`, `d = gcd(N, M)` and `c_2`
the trailing coefficient of `P`. -/
def contactTermP (N M : ℕ+) (P : Polynomial ℂ) : KMuHatVar :=
  ∑ c ∈ negOneRootsScaled (Nat.gcd N M) P.trailingCoeff,
    (contactClassP A g f N M P c + dq A g f ((N : ℚ) / M) c)

end AllExponent.Section9
