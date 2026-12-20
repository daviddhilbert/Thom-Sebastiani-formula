import AllExponentSection7

/-! # Section 8: common definitions

Throughout, `A ⊆ VF^n` and `g, f : A → VF` are definable over `ℂ` (in the paper, the tube `𝒳` and
the functions `g`, `f`), and `N`, `M` are positive integers, with

  `q = N/M = p/r`, `gcd(p, r) = 1`, `d = gcd(N, M)`, `N = dp`, `M = dr`,

as in Section 7 (`p = |q.num|`, `r = q.den`; `slope_num`, `slope_den`).

The proof of Theorem 8.1 decomposes the Milnor fiber `{x ∈ A : rv(g^N + f^M) = rv(t)}` according to
the comparison of `N v(g)` and `M v(f)` (with `v(0) = ∞`):

* the regions `N v(g) < M v(f)` and `M v(f) < N v(g)` (Section 6's `regionLt`; tails `T_g`, `T_f`);
* the slice `N v(g) = M v(f) = 1` (Section 7's `equalSlice`);
* the region `N v(g) = M v(f) > 1` (it does not meet the Milnor fiber);
* the region `N v(g) = M v(f) < 1` (`cancelRegion`), whose contribution to `𝒮_{g^N + f^M}` is
  `cancelContribution`.

On the last region the two leading terms cancel: with `U = f^r / g^p`, `g^N + f^M = g^N (1 + U^d)`,
and the part of the Milnor fiber in the region is the disjoint union over `c^d = −1` of the sets
`{g ≠ 0, v(U − c) > 0, rv(g^N (U − c)) = λ_c rv(t)}`, with `λ_c = (d c^{d−1})^{−1}`
(`cancelScalar d c`). -/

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

/-! ## The slope `q = N/M` -/

private theorem slope_num_den_gcd (N M : ℕ+) :
    Nat.gcd N M * ((N : ℚ) / M).num.natAbs = N ∧
      Nat.gcd N M * ((N : ℚ) / M).den = M := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  let p : ℕ := q.num.natAbs
  let r : ℕ := q.den
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hp_cast : (p : ℚ) = q.num := by
    have h : (p : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    exact_mod_cast h
  have hcross_q : (p : ℚ) * (M : ℚ) = (r : ℚ) * (N : ℚ) := by
    have hnum_div : (p : ℚ) / (r : ℚ) = (N : ℚ) / (M : ℚ) := by
      rw [hp_cast]
      exact Rat.num_div_den q
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.ne_zero
    field_simp [hr0, hM0] at hnum_div
    exact hnum_div
  have hcross : p * (M : ℕ) = r * (N : ℕ) := by exact_mod_cast hcross_q
  have hNd : d * ((N : ℕ) / d) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N M)
  have hMd : d * ((M : ℕ) / d) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right N M)
  have hcross' : p * ((M : ℕ) / d) = r * ((N : ℕ) / d) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc d * (p * ((M : ℕ) / d)) = p * (d * ((M : ℕ) / d)) := by ring
      _ = p * M := by rw [hMd]
      _ = r * N := hcross
      _ = r * (d * ((N : ℕ) / d)) := by rw [hNd]
      _ = d * (r * ((N : ℕ) / d)) := by ring
  have hcop_pr : Nat.Coprime p r := q.reduced
  have hcop_NM : Nat.Coprime ((N : ℕ) / d) ((M : ℕ) / d) := Nat.coprime_div_gcd_div_gcd hd
  have hp_eq : p = (N : ℕ) / d := Nat.dvd_antisymm
    (hcop_pr.dvd_of_dvd_mul_left ⟨(M : ℕ) / d, by linarith⟩)
    (hcop_NM.dvd_of_dvd_mul_left ⟨r, by linarith⟩)
  have hr_eq : r = (M : ℕ) / d := Nat.dvd_antisymm
    (hcop_pr.symm.dvd_of_dvd_mul_left ⟨(N : ℕ) / d, by linarith⟩)
    (hcop_NM.symm.dvd_of_dvd_mul_left ⟨p, by linarith⟩)
  exact ⟨by change d * p = N; rw [hp_eq, hNd], by change d * r = M; rw [hr_eq, hMd]⟩

/-- With `q = N/M = p/r` in lowest terms and `d = gcd(N, M)`: `N = dp`. -/
theorem slope_num (N M : ℕ+) : Nat.gcd N M * ((N : ℚ) / M).num.natAbs = N := by
  exact (slope_num_den_gcd N M).1

/-- With `q = N/M = p/r` in lowest terms and `d = gcd(N, M)`: `M = dr`. -/
theorem slope_den (N M : ℕ+) : Nat.gcd N M * ((N : ℚ) / M).den = M := by
  exact (slope_num_den_gcd N M).2

/-! ## The region `N v(g) = M v(f) < 1` -/

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- The set `{x ∈ A : v(g(x)^N) = v(f(x)^M) < v(t)}` is definable over `𝕊₀`. -/
theorem cancelRegion_definable (N M : ℕ+) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) < Values.vfValueHom tElem} := by
  have hEq : GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      (A.carrier ∩ ((regionLt A g f N M).carrier ∪ (regionLt A f g M N).carrier)ᶜ) :=
    (A.definable.inter
      ((regionLt A g f N M).definable.union (regionLt A f g M N).definable).compl).monoBase
      C_base_real_subset_S0 C_base_gamma_subset_S0
  let I : Set (Fin 1 → GammaU) := {s | s 0 < ratVal 1}
  have hI : IsRationalPolyhedralSet I := by
    have hneg : ratVal (-1) = (ratVal 1)⁻¹ := by
      have h := DiamondIntegral.Section8.Truncation.qpow_add' ambient 1 (-1)
      rw [add_neg_cancel, DiamondIntegral.Section8.Hm.qpow_zero' ambient] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    refine ⟨1, ![![-1] ], ![-1], fun b => !(b 0), ?_⟩
    ext s
    simp only [I, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
      Matrix.cons_val_zero, Bool.not_eq_true', decide_eq_false_iff_not,
      zpow_neg, zpow_one, hneg, inv_le_inv_iff, not_le]
  have hLt := valueRestrict_definable (setCToS0 A) (mapCToS0 (powMap g N)) I hI
  have ht : (ratVal 1).val = Values.vfValueHom tElem := by
    rw [ratVal_one, DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val]
  apply (hEq.inter hLt).congr
  intro x
  constructor
  · rintro ⟨⟨_, hnot⟩, ⟨aS0, rfl, s, hsI, hsval⟩⟩
    let a : A := ⟨aS0.val, aS0.property⟩
    refine ⟨a, rfl, ?_, ?_⟩
    · apply le_antisymm
      · exact not_lt.mp fun hgt => hnot (Or.inr ⟨a, rfl, hgt⟩)
      · exact not_lt.mp fun hlt => hnot (Or.inl ⟨a, rfl, hlt⟩)
    · have hlt : (s 0).val < (ratVal 1).val := hsI
      rw [hsval, ht] at hlt
      exact hlt
  · rintro ⟨a, rfl, heq, hlt⟩
    refine ⟨⟨a.property, ?_⟩, ?_⟩
    · rintro (⟨a', ha', h⟩ | ⟨a', ha', h⟩)
      · have ha'eq : a' = a := Subtype.ext ha'
        rw [ha'eq, heq] at h
        exact lt_irrefl _ h
      · have ha'eq : a' = a := Subtype.ext ha'
        rw [ha'eq, heq] at h
        exact lt_irrefl _ h
    · have hne : Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) ≠ Values.infinity := by
        intro hinf
        rw [hinf] at hlt
        exact (not_le_of_gt hlt) (Values.le_infinity _)
      let γ : GammaU := ⟨Values.vfValueHom ((g a).val 0 ^ (N : ℕ)), hne⟩
      refine ⟨⟨a.val, a.property⟩, rfl, fun _ => γ, ?_, rfl⟩
      change γ.val < (ratVal 1).val
      rw [ht]
      exact hlt

/-- The region `N v(g) = M v(f) < 1` of `A`, that is, `{x ∈ A : v(g(x)^N) = v(f(x)^M) < v(t)}`,
regarded over `𝕊₀` (the value `v(t) = 1` is a rational value). On it `g ≠ 0` and `f ≠ 0`. -/
def cancelRegion (N M : ℕ+) : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧
    Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) ∧
    Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) < Values.vfValueHom tElem}
  definable := cancelRegion_definable A g f N M

theorem cancelRegion_subset (N M : ℕ+) : (cancelRegion A g f N M).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- The contribution of the region `N v(g) = M v(f) < 1` to `𝒮_{g^N + f^M}`:
`Vol({x ∈ A : N v(g(x)) = M v(f(x)) < 1, rv(g(x)^N + f(x)^M) = rv(t)})`. -/
def cancelContribution (N M : ℕ+) : KMuHatVar :=
  milnorOp (mixedToS (cancelRegion A g f N M))
    ((vfMapToS (sumPowMap g f N M)).restrict (cancelRegion_subset A g f N M))

/-- The scalar `λ_c = (d c^{d−1})^{−1}`: on `v(U − c) > 0`, for `c^d = −1`,
`rv(1 + U^d) = d c^{d−1} rv(U − c)`, so `rv(g^N + f^M) = rv(t)` is `rv(g^N (U − c)) = λ_c rv(t)`. -/
def cancelScalar (d : ℕ) (c : ℂ) : ℂ := ((d : ℂ) * c ^ (d - 1))⁻¹

end AllExponent.Section8
