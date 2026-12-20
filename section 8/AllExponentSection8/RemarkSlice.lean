import AllExponentSection8.Remark
import AllExponentSection7.ContactPieces
import AllExponentSection7.SliceCancellation

/-! # Section 8: the slices of Remark 8.2 and the vanishing of the integrand

For a slope `q = p/r`, `c ∈ ℂ`, `m ∈ ℤ⁺` and a rational `α`, Section 8's
`contactSlice A g f q c m α` is `𝒞_{q,c;m}(α) = 𝒮_{g^m (U − c)}([v(U − c) > 0, m v(g) = α])`, written
as Section 5's slice function `A_g` for the triple (contact set, `g^m (U − c)`, `g^m`).

* `contactSlice_eq_contactSliceClass`: it is Section 7's `contactSliceClass A g f q c m α`, the
  same class written with the slice `{g ≠ 0, v(U − c) > 0, m v(g) = α}` of the contact set.
* `remark_8_2_integrand_eq_zero`: "the proof of Theorem 7.6 shows that it vanishes whenever the
  exact fibers are uniformly presented on the relevant leading polydiscs". Under the hypotheses of
  Theorem 7.6 (`c ≠ 0`, a uniform exact presentation of `(g, f)` on `Ω_{q,c}`, and `v(g) > 0` on
  `A`), the integrand `𝒞_{q,c;m}(α) − D_q(c)` of Remark 8.2 vanishes for every `m ∈ ℤ⁺` and every
  rational `α ∈ (0, 1)`.
* `contactSliceCell P m α`: for a piece `Z × D^♯` of Proposition 7.5 (`ConePiece 2`, with value
  functions `α_P(t) = a_0 · t` of `G` and `e_P(t) = a_1 · t` of `H`), the set
  `{t ∈ D : m α_P(t) + e_P(t) = 1, m α_P(t) = α}`, whose bounded Euler characteristic is the
  coefficient of `E_P(m)` in the presentation of `𝒞_{q,c;m}(α)` (`remark_8_2_presentation`,
  `RemarkPresentation`). -/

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
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7

/-- For a piece `Z × D^♯` of Proposition 7.5, with value functions `α_P(t) = a_0 · t` of `G` and
`e_P(t) = a_1 · t` of `H`, the set `{t ∈ D : m α_P(t) + e_P(t) = 1, m α_P(t) = α}` (in the
multiplicative notation of `Γ`, `a · t` is the monomial `∏ t_i^{a_i}`). -/
def contactSliceCell (P : ConePiece 2) (m : ℕ) (α : ℚ) : Set (Fin P.k → GammaU) :=
  {t ∈ P.D | monomial t ((m : ℤ) • P.a 0 + P.a 1) = ratVal 1 ∧
    monomial t ((m : ℤ) • P.a 0) = ratVal α}

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

private theorem rs_milnorOp_eq_of_carrier_eq {m : ℕ}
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

/-- Section 8's `𝒞_{q,c;m}(α)` (Section 5's slice function for the contact set, `g^m (U − c)` and
`g^m`) is Section 7's `C_{q,c;m}(α) = 𝒮_{g^m (U − c)}([v(U − c) > 0, m v(g) = α])`. -/
theorem contactSlice_eq_contactSliceClass (q : ℚ) (c : ℂ) (m : ℕ) (α : ℚ) :
    contactSlice A g f q c m α = contactSliceClass A g f q c m α := by
  unfold contactSlice sliceG milnorOnValues contactSliceClass
  refine rs_milnorOp_eq_of_carrier_eq ?_ ?_
  · ext x
    constructor
    · rintro ⟨b, rfl, s, hs, hval⟩
      obtain ⟨a, ha, hg0, hgt⟩ := b.property
      have hs0 : s 0 = ratVal α := hs
      have hba : (⟨b.val, contactSet_subset A g f q c b.property⟩ : A) = a :=
        Subtype.ext ha.symm
      refine ⟨a, ha, hg0, hgt, ?_⟩
      have hpow :
          (mapCToS0 ((powMap g m).restrict (contactSet_subset A g f q c)) b).val 0 =
            (g a).val 0 ^ m := by
        change (g ⟨b.val, contactSet_subset A g f q c b.property⟩).val 0 ^ m = _
        rw [hba]
      rw [hpow] at hval
      exact hval.symm.trans (congrArg Subtype.val hs0)
    · rintro ⟨a, rfl, hg0, hgt, hval⟩
      refine ⟨⟨a.val, ⟨a, rfl, hg0, hgt⟩⟩, rfl, fun _ => ratVal α, rfl, ?_⟩
      exact hval.symm
  · intro a₁ a₂ ha
    exact congrArg (fun a : A => (contactMap A g f q c m a).val) (Subtype.ext ha)

/-- **Remark 8.2 (the integrand vanishes on uniformly presented polydiscs).** Suppose that

* (i) `q > 0` and `c ∈ ℂ^×`,
* (ii) `(g, f)` admits a uniform exact presentation on `Ω_{q,c}`,
* (iii) `v(g) > 0` on `A`

(the hypotheses of Theorem 7.6). Then the integrand of Remark 8.2 vanishes:
`𝒞_{q,c;m}(α) − D_q(c) = 0` for every `m ∈ ℤ⁺` and every rational `α ∈ (0, 1)`. -/
theorem remark_8_2_integrand_eq_zero (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (hP : AdmitsUniformExactPresentation A g f (omegaSetDef q c))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (m : ℕ+) (α : ℚ) (hα₀ : 0 < α)
    (hα₁ : α < 1) :
    contactSlice A g f q c m α - dq A g f q c = 0 := by
  rw [contactSlice_eq_contactSliceClass]
  exact contactSlice_integrand_eq_zero A g f q hq c hc hP hg m α hα₀ hα₁

end AllExponent.Section8
