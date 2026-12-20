import AllExponentSection9.Basic

/-! # Section 9: the arrangement of Fichou and Yin

Let `M = m_2 < m_3 < … < m_ℓ` be positive integers and `N` a positive integer. The sequence is
`m : ℕ → ℕ+`, of which only the values `m_i`, `2 ≤ i ≤ ℓ`, are used, strictly increasing on
`[2, ℓ]` (`hm : StrictMonoOn m (Set.Icc 2 ℓ)`).

* `powSumPoly m i = ∑_{2 ≤ j ≤ i} Y^{m_j}`, `hMap g f N m i = H_i = g^N + ∑_{2 ≤ j ≤ i} f^{m_j}`;
  `natTrailingDegree_powSumPoly`, `trailingCoeff_powSumPoly` (the trailing exponent is `m_2 = M`,
  with coefficient `1`).
* `bPrime m i = b'_i = gcd(m_2, …, m_i)`.
* `lClass A g f N m i = L_i = 𝒮_{f^{m_i}}([Z_{H_{i−1}}])`; `antidiagSet A g f N M` is the set
  `{gf ≠ 0, rv(g^N) = −rv(f^M)}` (over `ℂ`); `aClass A g f N m i = A_i = 𝒮_{f^{m_i}}([gf ≠ 0,
  rv(g^N) = −rv(f^M)])`.
* `thetaSeq m ℓ hm i = ϑ^{(i)} = (M/m_i, M/m_i, m_3/m_i, …, m_i/m_i)`, a weight sequence of length
  `i`, for `2 ≤ i ≤ ℓ`; `lam_thetaSeq`: its `λ` is `λ_i = m_i / b'_i`.
* `sliceS A g f N m i = S_i = {v(g^N) = M/m_i, v(f^{b'_i}) = b'_i/m_i}` (over `𝕊₀`), with
  `bLeadingTermMap` (the leading-term map `(rv(g^N), rv(f^{b'_i}))` of type (ii) of Section 4, with
  `β = 1/λ_i` and `k = M/b'_i`) and its angular class `bClass A g f N m ℓ hm i = B_i`.
* `thetaSeq_two`, `bClass_two`, `psi_bClass_two`: `ϑ^{(2)} = (1, 1)` and `B_2 = B_{N,M}`.
* `psiB A g f N m ℓ hm i = Ψ_{ϑ^{(i)}}(B_i)` for `2 ≤ i ≤ ℓ` (and `0` for other `i`), the terms of
  the sum in Theorem 9.4. -/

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

/-! ## The functions `H_i` and the integers `b'_i` -/

/-- `∑_{2 ≤ j ≤ i} Y^{m_j}`. -/
def powSumPoly (m : ℕ → ℕ+) (i : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.Icc 2 i, Polynomial.X ^ (m j : ℕ)

private theorem coeff_powSumPoly_m2 {m : ℕ → ℕ+} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) :
    (powSumPoly m ℓ).coeff (m 2 : ℕ) = 1 := by
  rw [powSumPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 2]
  · simp
  · intro j hj hne
    have hlt : m 2 < m j :=
      hm ⟨le_rfl, hℓ⟩ ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩
        (lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hne))
    have hne' : (m 2 : ℕ) ≠ (m j : ℕ) := ne_of_lt hlt
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩) hnot

private theorem coeff_powSumPoly_eq_zero_of_lt {m : ℕ → ℕ+} {ℓ k : ℕ} (hℓ : 2 ≤ ℓ)
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hk : k < (m 2 : ℕ)) :
    (powSumPoly m ℓ).coeff k = 0 := by
  rw [powSumPoly, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Polynomial.coeff_X_pow]
  have hle : (m 2 : ℕ) ≤ (m j : ℕ) :=
    hm.monotoneOn ⟨le_rfl, hℓ⟩ ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩
      (Finset.mem_Icc.mp hj).1
  have hne' : k ≠ (m j : ℕ) := ne_of_lt (lt_of_lt_of_le hk hle)
  simp [hne']

/-- For `M = m_2 < m_3 < … < m_ℓ`, the least exponent of `∑_{2 ≤ j ≤ ℓ} Y^{m_j}` is `m_2 = M`. -/
theorem natTrailingDegree_powSumPoly {m : ℕ → ℕ+} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) :
    (powSumPoly m ℓ).natTrailingDegree = (m 2 : ℕ) := by
  have hc : (powSumPoly m ℓ).coeff (m 2 : ℕ) ≠ 0 := by
    rw [coeff_powSumPoly_m2 hℓ hm]
    exact one_ne_zero
  have hne : powSumPoly m ℓ ≠ 0 := fun h => hc (by simp [h])
  apply le_antisymm
  · exact Polynomial.natTrailingDegree_le_of_ne_zero hc
  · by_contra hlt
    have hlt' : (powSumPoly m ℓ).natTrailingDegree < (m 2 : ℕ) := lt_of_not_ge hlt
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hne)
      (coeff_powSumPoly_eq_zero_of_lt hℓ hm hlt')

/-- For `M = m_2 < m_3 < … < m_ℓ`, the coefficient of `Y^M` in `∑_{2 ≤ j ≤ ℓ} Y^{m_j}` is `1`. -/
theorem trailingCoeff_powSumPoly {m : ℕ → ℕ+} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) :
    (powSumPoly m ℓ).trailingCoeff = 1 := by
  rw [Polynomial.trailingCoeff, natTrailingDegree_powSumPoly hℓ hm]
  exact coeff_powSumPoly_m2 hℓ hm

variable {n : ℕ} {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- `H_i = g^N + ∑_{2 ≤ j ≤ i} f^{m_j}`. -/
def hMap (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  sumPolyMap g f N (powSumPoly m i)

theorem hMap_apply (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) (a : A) :
    (hMap g f N m i a).val 0 = (g a).val 0 ^ N + ∑ j ∈ Finset.Icc 2 i, (f a).val 0 ^ (m j : ℕ) := by
  simp [hMap, sumPolyMap, polyEval, powSumPoly, Polynomial.eval₂_finsetSum]

/-- `b'_i = gcd(m_2, …, m_i)`. -/
def bPrime (m : ℕ → ℕ+) (i : ℕ) : ℕ := (Finset.Icc 2 i).gcd (fun j => (m j : ℕ))

/-! ## The classes `L_i` and `A_i` -/

variable (A)

private def pairMapC_s9 {n : ℕ}
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2)) :=
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  append.comp (h₁.pair h₂)

private theorem nonzeroLocusC_definable_s9 {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ (h a).val 0 ≠ 0} := by
  apply (D.definable.inter (zeroLocusC_definable D h).compl).congr
  intro x
  constructor
  · rintro ⟨hx, hnz⟩
    exact ⟨⟨x, hx⟩, rfl, fun h0 => hnz ⟨⟨x, hx⟩, rfl, h0⟩⟩
  · rintro ⟨a, rfl, hnz⟩
    refine ⟨a.property, ?_⟩
    rintro ⟨a', ha', h0⟩
    have heq : a' = a := Subtype.ext ha'
    exact hnz (heq ▸ h0)

/-- The set `{x ∈ A : g(x) f(x) ≠ 0, rv(g(x)^N) = −rv(f(x)^M)}` is definable over `ℂ`. -/
theorem antidiagSet_definable (N M : ℕ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
        Section2.rv 𝕌 ((g a).val 0 ^ N) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ M))} := by
  let P := rawVFSpace (M := 𝕌) 2
  let T : Set P.Carrier := {x | Section2.rv 𝕌 (x 0) = Section2.rv 𝕌 (-x 1)}
  have hT : GammaGroundDefinable ambient.hc C_base P T := by
    have hneg : C_base.real.DefinableFun LRV (fun z : Fin 2 → 𝕌 => iVFNeg (z 1)) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfNeg)).comp
        (show C_base.real.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 1]) from by
          intro i
          fin_cases i
          exact Set.DefinableFun.proj LRV)
    have hrvneg : C_base.real.DefinableFun LRV (fun z : Fin 2 → 𝕌 => iRv (iVFNeg (z 1))) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
        (show C_base.real.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![iVFNeg (z 1)]) from by
          intro i
          fin_cases i
          exact hneg)
    have he := (DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real
      (0 : Fin 2)).ofPred_eq hrvneg
    apply GammaGroundDefinable.of_real
    change C_base.real.Definable LRV (P.preimage T)
    convert (P.definable_domain C_base.real).inter he using 1
    ext z
    change (∃ hz : z ∈ P.domain, P.decode ⟨z, hz⟩ ∈ T) ↔
      (z ∈ P.domain ∧ iRv (z (0 : Fin 2)) = iRv (iVFNeg (z (1 : Fin 2))))
    have hdecode (hz : z ∈ P.domain) :
        P.decode ⟨z, hz⟩ ∈ T ↔ iRv (z (0 : Fin 2)) = iRv (iVFNeg (z (1 : Fin 2))) := by
      change Section2.rv 𝕌 (P.decode ⟨z, hz⟩ 0) = Section2.rv 𝕌 (-P.decode ⟨z, hz⟩ 1) ↔ _
      rw [Subtype.ext_iff]
      change iRv (vfValues (P.decode ⟨z, hz⟩) 0) = iRv (iVFNeg (vfValues (P.decode ⟨z, hz⟩) 1)) ↔ _
      rw [vfValues_decode ⟨z, hz⟩]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mpr h⟩⟩
  have hgnz := nonzeroLocusC_definable_s9 A g
  have hfnz := nonzeroLocusC_definable_s9 A f
  have hanti := (pairMapC_s9 (powMap g N) (powMap f M)).definable_preimage hT
  apply ((hgnz.inter hfnz).inter hanti).congr
  intro x
  constructor
  · rintro ⟨⟨⟨a, rfl, hga⟩, ⟨a₁, ha₁, hfa⟩⟩, ⟨a₂, ha₂, hrv⟩⟩
    have ha₁eq : a₁ = a := Subtype.ext ha₁
    have ha₂eq : a₂ = a := Subtype.ext ha₂
    refine ⟨a, rfl, hga, ha₁eq ▸ hfa, ?_⟩
    rw [rvNeg_rv]
    exact ha₂eq ▸ hrv
  · rintro ⟨a, rfl, hga, hfa, hrv⟩
    refine ⟨⟨⟨a, rfl, hga⟩, ⟨a, rfl, hfa⟩⟩, ⟨a, rfl, ?_⟩⟩
    change Section2.rv 𝕌 ((g a).val 0 ^ N) = Section2.rv 𝕌 (-((f a).val 0 ^ M))
    rwa [← rvNeg_rv]

/-- The set `{x ∈ A : g(x) f(x) ≠ 0, rv(g(x)^N) = −rv(f(x)^M)}`, over `ℂ`. -/
def antidiagSet (N M : ℕ) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
    Section2.rv 𝕌 ((g a).val 0 ^ N) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ M))}
  definable := antidiagSet_definable A g f N M

theorem antidiagSet_subset (N M : ℕ) : (antidiagSet A g f N M).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- **`L_i`** (the arrangement of Fichou and Yin), for `3 ≤ i ≤ ℓ`:
`L_i = 𝒮_{f^{m_i}}([Z_{H_{i−1}}])`. -/
def lClass (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) : KMuHatVar :=
  milnorOpZero A (powMap f (m i)) (hMap g f N m (i - 1))

/-- **`A_i`** (the arrangement of Fichou and Yin), for `3 ≤ i ≤ ℓ` and `M = m_2`:
`A_i = 𝒮_{f^{m_i}}([gf ≠ 0, rv(g^N) = −rv(f^M)])`. -/
def aClass (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) : KMuHatVar :=
  milnorOpC (antidiagSet A g f N (m 2))
    ((powMap f (m i)).restrict (antidiagSet_subset A g f N (m 2)))

/-! ## The weight sequences `ϑ^{(i)}` -/

/-- **The weight sequence `ϑ^{(i)}`** `= (M/m_i, M/m_i, m_3/m_i, …, m_i/m_i)` of length `i`, for
`2 ≤ i ≤ ℓ` and `M = m_2 < m_3 < … < m_ℓ`: its entry of index `0` is `m_2/m_i`, and its entry of
index `j ≥ 1` is `m_{j+1}/m_i`. -/
def thetaSeq (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ) (hi : 2 ≤ i)
    (hiℓ : i ≤ ℓ) : WeightSeq where
  len := i
  hlen := by omega
  weights j := if j.val = 0 then (m 2 : ℚ) / (m i : ℚ) else (m (j.val + 1) : ℚ) / (m i : ℚ)
  pos j := by
    split_ifs <;> exact div_pos (Nat.cast_pos.mpr (m _).pos) (Nat.cast_pos.mpr (m i).pos)
  le_one j := by
    split_ifs with hj
    · exact (div_le_one (Nat.cast_pos.mpr (m i).pos)).mpr
        (Nat.cast_le.mpr (hm.monotoneOn ⟨le_rfl, by omega⟩ ⟨hi, hiℓ⟩ hi))
    · exact (div_le_one (Nat.cast_pos.mpr (m i).pos)).mpr
        (Nat.cast_le.mpr (hm.monotoneOn ⟨by omega, by omega⟩ ⟨hi, hiℓ⟩ (by omega)))
  last_one := by
    have hne : (i - 1 : ℕ) ≠ 0 := by omega
    have hadd : i - 1 + 1 = i := by omega
    simp only [hne, ↓reduceIte, hadd]
    exact div_self (ne_of_gt (Nat.cast_pos.mpr (m i).pos))
  first_eq_second _ := by
    simp
  increasing j k hj hjk := by
    have hj0 : j.val ≠ 0 := by omega
    have hk0 : k.val ≠ 0 := by
      have : j.val < k.val := hjk
      omega
    have hlt : j.val + 1 < k.val + 1 := by
      have : j.val < k.val := hjk
      omega
    simp only [hj0, hk0, ↓reduceIte]
    exact div_lt_div_of_pos_right
      (Nat.cast_lt.mpr (hm ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hlt))
      (Nat.cast_pos.mpr (m i).pos)

theorem two_le_thetaSeq_len (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) : 2 ≤ (thetaSeq m ℓ hm i hi hiℓ).len :=
  hi

/-- `b'_i` divides `m_i`. -/
theorem bPrime_dvd (m : ℕ → ℕ+) {i : ℕ} (hi : 2 ≤ i) : bPrime m i ∣ (m i : ℕ) :=
  Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩)

private theorem rat_div_den_dvd_iff {a c k : ℕ} (hc : 0 < c) :
    ((a : ℚ) / (c : ℚ)).den ∣ k ↔ c ∣ k * a := by
  let q : ℚ := (a : ℚ) / (c : ℚ)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hq : (q.num : ℚ) * (c : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hdiv : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (c : ℚ) := q.num_div_den
    exact (div_eq_div_iff hden_ne hc_ne).mp hdiv
  have hz : q.num * (c : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hq
  have hcross : q.num.natAbs * c = a * q.den := by
    have habs := congrArg Int.natAbs hz
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s * q.num.natAbs, ?_⟩
    calc
      k * a = s * (a * q.den) := by rw [hs]; ring
      _ = s * (q.num.natAbs * c) := by rw [← hcross]
      _ = c * (s * q.num.natAbs) := by ring
  · rintro ⟨t, ht⟩
    have hmul : c * (t * q.den) = c * (k * q.num.natAbs) := by
      calc
        c * (t * q.den) = (c * t) * q.den := by ring
        _ = (k * a) * q.den := by rw [← ht]
        _ = k * (a * q.den) := by ring
        _ = k * (q.num.natAbs * c) := by rw [← hcross]
        _ = c * (k * q.num.natAbs) := by ring
    have heq : t * q.den = k * q.num.natAbs := Nat.eq_of_mul_eq_mul_left hc hmul
    have hdvd : q.den ∣ k * q.num.natAbs := ⟨t, by rw [← heq, mul_comm]⟩
    exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

/-- The least common denominator of `ϑ^{(i)}` is `λ_i = m_i / b'_i`. -/
theorem lam_thetaSeq (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    ((thetaSeq m ℓ hm i hi hiℓ).lam : ℕ) = (m i : ℕ) / bPrime m i := by
  let ϑ := thetaSeq m ℓ hm i hi hiℓ
  let b := bPrime m i
  let L := (m i : ℕ) / b
  have hb_dvd_i : b ∣ (m i : ℕ) := bPrime_dvd m hi
  have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd_i (m i).pos
  have hLb : L * b = (m i : ℕ) := Nat.div_mul_cancel hb_dvd_i
  have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd (m i).pos hb_dvd_i) hb_pos
  apply le_antisymm
  · refine Nat.find_min' ϑ.exists_clearing_pos ⟨hL_pos, fun k => ?_⟩
    have hstep : ∀ j ∈ Finset.Icc 2 i, ((m j : ℚ) / (m i : ℚ)).den ∣ L := by
      intro j hj
      rw [rat_div_den_dvd_iff (m i).pos]
      have hbt : b ∣ (m j : ℕ) := Finset.gcd_dvd hj
      obtain ⟨t, ht⟩ := hbt
      refine ⟨t, ?_⟩
      calc
        L * (m j : ℕ) = L * (b * t) := by rw [ht]
        _ = (L * b) * t := by ring
        _ = (m i : ℕ) * t := by rw [hLb]
    have hklt : k.val < i := k.isLt
    change (if k.val = 0 then (m 2 : ℚ) / (m i : ℚ) else (m (k.val + 1) : ℚ) / (m i : ℚ)).den ∣ L
    split_ifs with hk
    · exact hstep 2 (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)
    · exact hstep (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · have hspec : ∀ k : Fin ϑ.len, (ϑ.weights k).den ∣ (ϑ.lam : ℕ) :=
      (Nat.find_spec ϑ.exists_clearing_pos).2
    have hdvd_all : ∀ j ∈ Finset.Icc 2 i, (m i : ℕ) ∣ (ϑ.lam : ℕ) * (m j : ℕ) := by
      intro j hj
      have hj1 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ i := (Finset.mem_Icc.mp hj).2
      let k : Fin ϑ.len := ⟨j - 1, by change j - 1 < i; omega⟩
      have hk0 : k.val ≠ 0 := by change j - 1 ≠ 0; omega
      have hk_wt : ϑ.weights k = (m j : ℚ) / (m i : ℚ) := by
        change (if k.val = 0 then (m 2 : ℚ) / (m i : ℚ) else (m (k.val + 1) : ℚ) / (m i : ℚ)) = _
        have hadd : k.val + 1 = j := by change j - 1 + 1 = j; omega
        simp only [hk0, ↓reduceIte, hadd]
      have hd := hspec k
      rw [hk_wt, rat_div_den_dvd_iff (m i).pos] at hd
      exact hd
    have hdvd_gcd : (m i : ℕ) ∣ (Finset.Icc 2 i).gcd (fun j => (ϑ.lam : ℕ) * (m j : ℕ)) :=
      Finset.dvd_gcd hdvd_all
    rw [Finset.gcd_mul_left, normalize_eq] at hdvd_gcd
    have hdvd_mul : L * b ∣ (ϑ.lam : ℕ) * b := by
      rwa [hLb]
    have hdvd : L ∣ (ϑ.lam : ℕ) := Nat.dvd_of_mul_dvd_mul_right hb_pos hdvd_mul
    exact Nat.le_of_dvd ϑ.lam.pos hdvd

/-- `ϑ^{(2)} = (1, 1)`. -/
theorem thetaSeq_two (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hℓ : 2 ≤ ℓ) :
    thetaSeq m ℓ hm 2 le_rfl hℓ = WeightSeq.oneOne :=
  WeightSeq.eq_oneOne_of_len_two _ rfl

/-! ## The slices `S_i` and the classes `B_i` -/

private theorem valueEqRat_definable_s9 {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (γ : ℚ) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ Values.vfValueHom ((h a).val 0) = (ratVal γ).val} := by
  apply (valueRestrict_definable (setCToS0 D) (mapCToS0 h) (ratPoint γ)
    (isRationalPolyhedralSet_ratPoint γ)).congr
  intro x
  constructor
  · rintro ⟨a, rfl, s, hs, he⟩
    have hs0 : s 0 = ratVal γ := hs
    refine ⟨⟨a.val, a.property⟩, rfl, ?_⟩
    rw [← mapCToS0_apply h a, ← he, hs0]
  · rintro ⟨a, rfl, he⟩
    exact ⟨⟨a.val, a.property⟩, rfl, fun _ => ratVal γ, rfl, he.symm⟩

/-- The set `{x ∈ A : v(g(x)^N) = M/m_i, v(f(x)^{b'_i}) = b'_i/m_i}` is definable over `𝕊₀`. -/
theorem sliceS_definable (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ N) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
        Values.vfValueHom ((f a).val 0 ^ bPrime m i) =
          (ratVal ((bPrime m i : ℚ) / (m i : ℚ))).val} := by
  have hg := valueEqRat_definable_s9 A (powMap g N) ((m 2 : ℚ) / (m i : ℚ))
  have hf := valueEqRat_definable_s9 A (powMap f (bPrime m i)) ((bPrime m i : ℚ) / (m i : ℚ))
  apply (hg.inter hf).congr
  intro x
  constructor
  · rintro ⟨⟨a, rfl, hga⟩, ⟨a', ha', hfa⟩⟩
    have ha'eq : a' = a := Subtype.ext ha'
    exact ⟨a, rfl, hga, ha'eq ▸ hfa⟩
  · rintro ⟨a, rfl, hga, hfa⟩
    exact ⟨⟨a, rfl, hga⟩, ⟨a, rfl, hfa⟩⟩

/-- **The slice `S_i`** `= {x ∈ A : v(g^N) = M/m_i, v(f^{b'_i}) = b'_i/m_i}`, with `M = m_2`,
regarded over `𝕊₀`. -/
def sliceS (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧
    Values.vfValueHom ((g a).val 0 ^ N) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
    Values.vfValueHom ((f a).val 0 ^ bPrime m i) = (ratVal ((bPrime m i : ℚ) / (m i : ℚ))).val}
  definable := sliceS_definable A g f N m i

theorem sliceS_subset (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) : (sliceS A g f N m i).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- The leading-term map `(rv(g^N), rv(f^{b'_i}))` on `S_i`, with labels in the label space
`ϑ^{(i)}_1^♯ × (1/λ_i)^♯` of `RV^ac_{ϑ^{(i)}}[*]`: type (ii) of Section 4, with `β = 1/λ_i` and
`k = M/b'_i` (`v(g^N) = M/m_i = kβ`, `v(f^{b'_i}) = b'_i/m_i = β`). -/
def bLeadingTermMap (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    LeadingTermMap (sliceS A g f N m i) (labelSpace (thetaSeq m ℓ hm i hi hiℓ)) where
  h := pairMap ((mapCToS0 (powMap g N)).restrict (sliceS_subset A g f N m i))
    ((mapCToS0 (powMap f (bPrime m i))).restrict (sliceS_subset A g f N m i))
  mem := by
    have hb_dvd_2 : bPrime m i ∣ (m 2 : ℕ) := Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)
    have hb_dvd_i : bPrime m i ∣ (m i : ℕ) := bPrime_dvd m hi
    have hb_pos : 0 < bPrime m i := Nat.pos_of_dvd_of_pos hb_dvd_i (m i).pos
    have hk_pos : 0 < (m 2 : ℕ) / bPrime m i :=
      Nat.div_pos (Nat.le_of_dvd (m 2).pos hb_dvd_2) hb_pos
    let k : ℕ+ := ⟨(m 2 : ℕ) / bPrime m i, hk_pos⟩
    let β : ℚ := (bPrime m i : ℚ) / (m i : ℚ)
    have hβ : 0 < β := div_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr (m i).pos)
    have hkβ : ((k : ℕ) : ℚ) * β = (m 2 : ℚ) / (m i : ℚ) := by
      have hkm : (k : ℕ) * bPrime m i = (m 2 : ℕ) := Nat.div_mul_cancel hb_dvd_2
      calc
        ((k : ℕ) : ℚ) * ((bPrime m i : ℚ) / (m i : ℚ))
            = (((k : ℕ) * bPrime m i : ℕ) : ℚ) / (m i : ℚ) := by
              rw [Nat.cast_mul, mul_div_assoc]
        _ = (m 2 : ℚ) / (m i : ℚ) := by rw [hkm]
    have hlam : 1 / (((thetaSeq m ℓ hm i hi hiℓ).lam : ℕ) : ℚ) = β := by
      rw [lam_thetaSeq m ℓ hm i hi hiℓ,
        Nat.cast_div hb_dvd_i (Nat.cast_ne_zero.mpr hb_pos.ne'), one_div_div]
    refine leadingTermMap_case_ii
      (pairMap ((mapCToS0 (powMap g N)).restrict (sliceS_subset A g f N m i))
        ((mapCToS0 (powMap f (bPrime m i))).restrict (sliceS_subset A g f N m i)))
      k β hβ ?_ ?_ (thetaSeq m ℓ hm i hi hiℓ) ?_ hlam
    · intro x
      obtain ⟨a, ha, hga, _⟩ := x.property
      have heq : (⟨x.val, sliceS_subset A g f N m i x.property⟩ : A) = a := Subtype.ext ha.symm
      change Values.vfValueHom
          ((g ⟨x.val, sliceS_subset A g f N m i x.property⟩).val 0 ^ N) =
        (ratVal (((k : ℕ) : ℚ) * β)).val
      rw [heq, hkβ]
      exact hga
    · intro x
      obtain ⟨a, ha, _, hfa⟩ := x.property
      have heq : (⟨x.val, sliceS_subset A g f N m i x.property⟩ : A) = a := Subtype.ext ha.symm
      change Values.vfValueHom
          ((f ⟨x.val, sliceS_subset A g f N m i x.property⟩).val 0 ^ bPrime m i) =
        (ratVal β).val
      rw [heq]
      exact hfa
    · exact hkβ.symm

/-- **The class `B_i`** `= ∫^ac[S_i, (rv(g^N), rv(f^{b'_i}))] ∈ K RV^ac_{ϑ^{(i)}}[*] / (P − 1)`, the
angular class of the slice `S_i`, for `2 ≤ i ≤ ℓ`. -/
def bClass (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ) (hi : 2 ≤ i)
    (hiℓ : i ≤ ℓ) : KLabelledRVModP (labelSpace (thetaSeq m ℓ hm i hi hiℓ)) :=
  intAc (bLeadingTermMap A g f N m ℓ hm i hi hiℓ)

private theorem gammaGroundDefSet_ext {n : ℕ}
    {D D' : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D.carrier = D'.carrier) : D = D' := by
  cases D
  cases D'
  dsimp only at h
  subst h
  rfl

private theorem intAc_heq {n e : ℕ}
    {D D' : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {Λ Λ' : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    (hD : D = D') (hΛ : Λ = Λ')
    (L : LeadingTermMap D Λ) (L' : LeadingTermMap D' Λ')
    (hL : ∀ (x : D) (x' : D'), x.val = x'.val → (L.h x).val = (L'.h x').val) :
    HEq (intAc L) (intAc L') := by
  subst hD
  subst hΛ
  have heq : L = L' := by
    cases L with
    | mk h1 mem1 =>
      cases L' with
      | mk h2 mem2 =>
        have hh : h1 = h2 := GammaGroundMap.ext fun x => Subtype.ext (hL x x rfl)
        subst hh
        rfl
  rw [heq]

/-- **`B_2 = B_{N,M}`**: `ϑ^{(2)} = (1, 1)` (`thetaSeq_two`), and `B_2` is the class `B_{N,M}` of
Definition 7.1, with `M = m_2`. -/
theorem bClass_two (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hℓ : 2 ≤ ℓ) :
    HEq (bClass A g f N m ℓ hm 2 le_rfl hℓ) (angularInputB A g f N (m 2)) := by
  have hb2 : bPrime m 2 = (m 2 : ℕ) := by
    unfold bPrime
    rw [Finset.Icc_self, Finset.gcd_singleton, normalize_eq]
  have hdiv : ((m 2 : ℚ) / (m 2 : ℚ)) = 1 := div_self (ne_of_gt (Nat.cast_pos.mpr (m 2).pos))
  have ht : (ratVal 1).val = Values.vfValueHom tElem := by
    rw [ratVal_one]
    exact DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient
  have hD : sliceS A g f N m 2 = equalSlice A g f N (m 2) := by
    apply gammaGroundDefSet_ext
    ext x
    change (∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = (ratVal ((m 2 : ℚ) / (m 2 : ℚ))).val ∧
        Values.vfValueHom ((f a).val 0 ^ bPrime m 2) =
          (ratVal ((bPrime m 2 : ℚ) / (m 2 : ℚ))).val) ↔
      (∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
        Values.vfValueHom ((f a).val 0 ^ (m 2 : ℕ)) = Values.vfValueHom tElem)
    simp only [hb2, hdiv, ht]
  have hΛ : labelSpace (thetaSeq m ℓ hm 2 le_rfl hℓ) = labelSpace WeightSeq.oneOne :=
    congrArg labelSpace (thetaSeq_two m ℓ hm hℓ)
  refine intAc_heq hD hΛ (bLeadingTermMap A g f N m ℓ hm 2 le_rfl hℓ)
    (pairLeadingTermMap (gPowSlice A g f N (m 2)) (fPowSlice A g f N (m 2))
      (gPowSlice_value A g f N (m 2)) (fPowSlice_value A g f N (m 2))) ?_
  intro x x' hx
  have ha : (⟨x.val, sliceS_subset A g f N m 2 x.property⟩ : A) =
      ⟨x'.val, equalSlice_subset A g f N (m 2) x'.property⟩ := Subtype.ext hx
  funext j
  fin_cases j
  · change (g ⟨x.val, sliceS_subset A g f N m 2 x.property⟩).val 0 ^ (N : ℕ) =
      (g ⟨x'.val, equalSlice_subset A g f N (m 2) x'.property⟩).val 0 ^ (N : ℕ)
    rw [ha]
  · change (f ⟨x.val, sliceS_subset A g f N m 2 x.property⟩).val 0 ^ bPrime m 2 =
      (f ⟨x'.val, equalSlice_subset A g f N (m 2) x'.property⟩).val 0 ^ (m 2 : ℕ)
    rw [ha, hb2]

private theorem psi_heq_oneOne (ϑ : WeightSeq) (hϑ : ϑ = WeightSeq.oneOne) (h : 2 ≤ ϑ.len)
    (x : KLabelledRVModP (labelSpace ϑ)) (y : KLabelledRVModP (labelSpace WeightSeq.oneOne))
    (hxy : HEq x y) :
    psiDot ϑ h x = psiDot WeightSeq.oneOne le_rfl y ∧
    psiDdot ϑ h x = psiDdot WeightSeq.oneOne le_rfl y ∧
    psiConv ϑ h x = psiConv WeightSeq.oneOne le_rfl y := by
  subst hϑ
  cases hxy
  exact ⟨rfl, rfl, rfl⟩

/-- `B_2 = B_{N,M}`, for the convolutions: `Ψ̇_{ϑ^{(2)}}(B_2) = Ψ̇(B_{N,M})`,
`Ψ̈_{ϑ^{(2)}}(B_2) = Ψ̈(B_{N,M})` and `Ψ_{ϑ^{(2)}}(B_2) = Ψ(B_{N,M})`. -/
theorem psi_bClass_two (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ))
    (hℓ : 2 ≤ ℓ) :
    psiDot (thetaSeq m ℓ hm 2 le_rfl hℓ) (two_le_thetaSeq_len m ℓ hm 2 le_rfl hℓ)
        (bClass A g f N m ℓ hm 2 le_rfl hℓ) =
      psiDot WeightSeq.oneOne le_rfl (angularInputB A g f N (m 2)) ∧
    psiDdot (thetaSeq m ℓ hm 2 le_rfl hℓ) (two_le_thetaSeq_len m ℓ hm 2 le_rfl hℓ)
        (bClass A g f N m ℓ hm 2 le_rfl hℓ) =
      psiDdot WeightSeq.oneOne le_rfl (angularInputB A g f N (m 2)) ∧
    psiConv (thetaSeq m ℓ hm 2 le_rfl hℓ) (two_le_thetaSeq_len m ℓ hm 2 le_rfl hℓ)
        (bClass A g f N m ℓ hm 2 le_rfl hℓ) =
      psiConv WeightSeq.oneOne le_rfl (angularInputB A g f N (m 2)) := by
  exact psi_heq_oneOne (thetaSeq m ℓ hm 2 le_rfl hℓ) (thetaSeq_two m ℓ hm hℓ)
    (two_le_thetaSeq_len m ℓ hm 2 le_rfl hℓ) _ _ (bClass_two A g f N m ℓ hm hℓ)

/-- `Ψ_{ϑ^{(i)}}(B_i)` for `2 ≤ i ≤ ℓ`, and `0` for the other `i` (only used in sums over
`2 ≤ i ≤ ℓ`). -/
def psiB (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ) : KMuHatVar :=
  if h : 2 ≤ i ∧ i ≤ ℓ then
    psiConv (thetaSeq m ℓ hm i h.1 h.2) (two_le_thetaSeq_len m ℓ hm i h.1 h.2)
      (bClass A g f N m ℓ hm i h.1 h.2)
  else 0

end AllExponent.Section9
