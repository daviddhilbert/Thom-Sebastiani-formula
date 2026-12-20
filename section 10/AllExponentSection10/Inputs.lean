import AllExponentSection10.Admissible

/-! # Section 10: Remark 10.2 (the inputs of [FY, Theorem 5.37])

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ`, positive integers `M = m_2 < m_3 < … < m_ℓ`
and `N`, and `2 ≤ i ≤ ℓ`, the input of [FY, Theorem 5.37] at the vertex `i` is `g_i^N ⊕ f_i`, where
(at the opening of [FY, §5.5], in the notation of [FY, Notation 5.29]) `g_i^N = 𝒳^♯_{g^N, m_2/m_i}`
is the restriction of `g^N` to `{v(g^N) = m_2/m_i}` and `f_i = 𝒳^♯_{f, 1/m_i}` the restriction of `f`
to `{v(f) = 1/m_i}`. Proposition 10.1, applied with `b = b'_i = gcd(m_2, …, m_i)`, `γ = 1/m_i` and
`ϑ = ϑ^{(i)}`, concerns `g_i^N ⊕ f_i^{b'_i}`: `1/λ_i = b'_i/m_i` is the value of `f_i^{b'_i}`, so that
this map takes values in `ϑ^{(i)}_1^♯♯ × (1/λ_i)^♯♯`. Under the coprimality assumption of
[FY, Notation 5.29], `b'_i = 1` for `i > 2` and this is literally the input. At `i = 2` the input is
to be read as `g_2^N ⊕ f_2^{m_2}`, with `ϑ^{(2)} = (1, 1)`, and without the coprimality assumption
the same reading, with `f_i^{b'_i}`, applies at the other vertices (Remark 10.2). Only convolutions
are identified: Section 9's `B_i` is the angular class `∫^ac[S, rv ∘ h]` of Section 4 of the map
`g_i^N ⊕ f_i^{b'_i}`, not its angular integral `∫^ac_{ϑ^{(i)}}` of [FY, Remark 5.27].

* `fyDomain`, `fyInput`: the domain `𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}` and the input
  `g_i^N ⊕ f_i^{b'_i}`, a leading-term map with labels in `ϑ^{(i)}_1^♯ × (1/λ_i)^♯`;
  `fyDomainTwo`, `fyInputTwo`: at `i = 2`, the input `g_2^N ⊕ f_2^M` with labels in `1^♯ × 1^♯`.
* **Remark 10.2**:
  * `remark_10_2_a`: the angular class of Section 4,
    `∫^ac[𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}, rv ∘ (g^N, f^{b'_i})]`, is Section 9's `B_i` (the right
    side of Proposition 10.1 (b) in this application);
  * `remark_10_2_b`: at `i = 2`, the angular class of Section 4 of `g_2^N ⊕ f_2^{m_2}` is `B_{N,M}`;
  * `remark_10_2_c`: Proposition 10.1, applied with `b = b'_i`, `γ = 1/m_i` and `ϑ = ϑ^{(i)}`: if
    `q = N/m_2 ∉ W_ex`, then `g_i^N ⊕ f_i^{b'_i}` satisfies the two conditions of
    [FY, Definition 5.23], and the convolutions of `B_i` are those of
    `∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}]`;
  * `remark_10_2_d`: the same at `i = 2`: the convolutions of `B_{N,M}` are those of
    `∫^ac_{ϑ^{(2)}}[g_2^N ⊕ f_2^{m_2}]`;
  * `remark_10_2_coprime`: under the coprimality assumption of [FY, Notation 5.29], `b'_i = 1` and
    `λ_i = m_i` for `i > 2`, so the input is literally `g_i^N ⊕ f_i`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section10

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8 AllExponent.Section9

open DiamondIntegral.Section8.GammaCells in
private theorem inputs_ratVal_pow (q : ℚ) (k : ℕ) :
    ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem inputs_ne_zero_of_vfValueHom_eq_ratVal {x : VFU} {q : ℚ}
    (h : Values.vfValueHom x = (ratVal q).val) : x ≠ 0 := by
  intro hx
  rw [hx, map_zero, ← Values.infinity_eq_zero] at h
  exact (ratVal q).property h.symm

private theorem inputs_value_pow_iff (x : VFU) (k : ℕ) (hk : 0 < k) (q : ℚ) :
    Values.vfValueHom (x ^ k) = (ratVal ((k : ℚ) * q)).val ↔
      Values.vfValueHom x = (ratVal q).val := by
  have hiff (hx : x ≠ 0) :
      Values.vfValueHom (x ^ k) = (ratVal ((k : ℚ) * q)).val ↔
        Values.vfValueHom x = (ratVal q).val := by
    let γ : GammaU := ⟨Values.vfValueHom x, by
      change Values.vrv (CanonicalRV.encodedRv x) ≠ Values.infinity
      exact fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp h))⟩
    have hpow (j : ℕ) : Values.vfValueHom (x ^ j) = (γ ^ j).val := by
      induction j with
      | zero =>
        rw [pow_zero, pow_zero, map_one]
        exact (Values.gamma_val_one (M := 𝕌)).symm
      | succ j ih =>
        rw [pow_succ, pow_succ, map_mul, ih]
        exact (Values.gamma_val_mul (γ ^ j) γ).symm
    rw [hpow, ← inputs_ratVal_pow]
    constructor
    · intro h
      exact congrArg Subtype.val ((pow_left_strictMono (M := GammaU) hk.ne').injective (Subtype.ext h))
    · intro h
      exact congrArg (fun z : GammaU => (z ^ k).val) (show γ = ratVal q from Subtype.ext h)
  constructor
  · intro h
    have hxk : x ^ k ≠ 0 := inputs_ne_zero_of_vfValueHom_eq_ratVal h
    have hx : x ≠ 0 := fun hx0 => hxk (by rw [hx0, zero_pow hk.ne'])
    exact (hiff hx).mp h
  · intro h
    exact (hiff (inputs_ne_zero_of_vfValueHom_eq_ratVal h)).mpr h

private theorem inputs_oneOne_lam : (WeightSeq.oneOne.lam : ℕ) = 1 := by
  have hle : (WeightSeq.oneOne.lam : ℕ) ≤ 1 := Nat.find_min' WeightSeq.oneOne.exists_clearing_pos
    ⟨Nat.one_pos, fun _ => by change (1 : ℚ).den ∣ 1; simp⟩
  exact le_antisymm hle WeightSeq.oneOne.lam.pos

private theorem inputs_gammaGroundDefSet_ext {n : ℕ}
    {D D' : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D.carrier = D'.carrier) : D = D' := by
  cases D
  cases D'
  dsimp only at h
  subst h
  rfl

private theorem inputs_intAc_eq_of_domain_eq {n e : ℕ}
    {D D' : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    (hD : D = D') (L : LeadingTermMap D Λ) (L' : LeadingTermMap D' Λ)
    (hL : ∀ (x : D) (x' : D'), x.val = x'.val → (L.h x).val = (L'.h x').val) :
    intAc L = intAc L' := by
  subst hD
  have heq : L = L' := by
    cases L with
    | mk h1 mem1 =>
      cases L' with
      | mk h2 mem2 =>
        have hh : h1 = h2 := GammaGroundMap.ext fun x => Subtype.ext (hL x x rfl)
        subst hh
        rfl
  rw [heq]

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ## The inputs -/

/-- The domain `𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}` of `g_i^N ⊕ f_i` ([FY, §5.5]), over `𝕊₀`. -/
def fyDomain (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := (xSharp (setCToS0 A) (mapCToS0 (powMap g N)) ((m 2 : ℚ) / (m i : ℚ))).carrier ∩
    (xSharp (setCToS0 A) (mapCToS0 f) (1 / (m i : ℚ))).carrier
  definable :=
    (xSharp (setCToS0 A) (mapCToS0 (powMap g N)) ((m 2 : ℚ) / (m i : ℚ))).definable.inter
      (xSharp (setCToS0 A) (mapCToS0 f) (1 / (m i : ℚ))).definable

theorem fyDomain_subset (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    (fyDomain A g f N m i).carrier ⊆ (setCToS0 A).carrier := fun _ hx =>
  xSharp_subset _ _ _ hx.1

private theorem fyDomain_mem_iff (N : ℕ) (m : ℕ → ℕ+) (i : ℕ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (fyDomain A g f N m i).carrier ↔
      ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ N) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
        Values.vfValueHom ((f a).val 0) = (ratVal (1 / (m i : ℚ))).val := by
  constructor
  · rintro ⟨⟨a₁, ha₁, hg⟩, ⟨a₂, ha₂, hf⟩⟩
    have heq : (⟨a₂.val, a₂.property⟩ : A) = ⟨a₁.val, a₁.property⟩ := Subtype.ext (ha₂.trans ha₁.symm)
    refine ⟨⟨a₁.val, a₁.property⟩, ha₁, hg, ?_⟩
    exact heq ▸ hf
  · rintro ⟨a, rfl, hg, hf⟩
    exact ⟨⟨⟨a.val, a.property⟩, rfl, hg⟩, ⟨⟨a.val, a.property⟩, rfl, hf⟩⟩

/-- **Remark 10.2: the input of [FY, Theorem 5.37] at the vertex `i`**, read as `g_i^N ⊕ f_i^{b'_i}`
(the input is `g_i^N ⊕ f_i`; under the coprimality assumption of [FY, Notation 5.29], `b'_i = 1` for
`i > 2`, and at `i = 2` this is `g_2^N ⊕ f_2^{m_2}`): the map `(g^N, f^{b'_i})` on
`𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}`, whose leading terms lie in `ϑ^{(i)}_1^♯ × (1/λ_i)^♯`
(`v(g^N) = m_2/m_i = ϑ^{(i)}_1`, `v(f^{b'_i}) = b'_i/m_i = 1/λ_i`), for `2 ≤ i ≤ ℓ`. -/
def fyInput (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    LeadingTermMap (fyDomain A g f N m i) (labelSpace (thetaSeq m ℓ hm i hi hiℓ)) where
  h := pairMap ((mapCToS0 (powMap g N)).restrict (fyDomain_subset A g f N m i))
    ((mapCToS0 (powMap f (bPrime m i))).restrict (fyDomain_subset A g f N m i))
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
      (pairMap ((mapCToS0 (powMap g N)).restrict (fyDomain_subset A g f N m i))
        ((mapCToS0 (powMap f (bPrime m i))).restrict (fyDomain_subset A g f N m i)))
      k β hβ ?_ ?_ (thetaSeq m ℓ hm i hi hiℓ) ?_ hlam
    · intro x
      obtain ⟨a, ha, hga, _⟩ := (fyDomain_mem_iff A g f N m i x.val).mp x.property
      have heq : (⟨x.val, fyDomain_subset A g f N m i x.property⟩ : A) = a := Subtype.ext ha.symm
      change Values.vfValueHom
          ((g ⟨x.val, fyDomain_subset A g f N m i x.property⟩).val 0 ^ N) =
        (ratVal (((k : ℕ) : ℚ) * β)).val
      rw [heq, hkβ]
      exact hga
    · intro x
      obtain ⟨a, ha, _, hfa⟩ := (fyDomain_mem_iff A g f N m i x.val).mp x.property
      have heq : (⟨x.val, fyDomain_subset A g f N m i x.property⟩ : A) = a := Subtype.ext ha.symm
      change Values.vfValueHom
          ((f ⟨x.val, fyDomain_subset A g f N m i x.property⟩).val 0 ^ bPrime m i) =
        (ratVal β).val
      rw [heq]
      have hmul : (bPrime m i : ℚ) * (1 / (m i : ℚ)) = β := mul_one_div _ _
      rw [← hmul]
      exact (inputs_value_pow_iff ((f a).val 0) (bPrime m i) hb_pos (1 / (m i : ℚ))).mpr hfa
    · exact hkβ.symm

/-- The domain `𝒳^♯_{g^N, 1} ∩ 𝒳^♯_{f, 1/M}` of `g_2^N ⊕ f_2` for `m_2 = M` ([FY, §5.5]), over `𝕊₀`. -/
def fyDomainTwo (N M : ℕ) : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := (xSharp (setCToS0 A) (mapCToS0 (powMap g N)) 1).carrier ∩
    (xSharp (setCToS0 A) (mapCToS0 f) (1 / (M : ℚ))).carrier
  definable :=
    (xSharp (setCToS0 A) (mapCToS0 (powMap g N)) 1).definable.inter
      (xSharp (setCToS0 A) (mapCToS0 f) (1 / (M : ℚ))).definable

theorem fyDomainTwo_subset (N M : ℕ) :
    (fyDomainTwo A g f N M).carrier ⊆ (setCToS0 A).carrier := fun _ hx =>
  xSharp_subset _ _ _ hx.1

private theorem fyDomainTwo_mem_iff (N M : ℕ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (fyDomainTwo A g f N M).carrier ↔
      ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ N) = (ratVal 1).val ∧
        Values.vfValueHom ((f a).val 0) = (ratVal (1 / (M : ℚ))).val := by
  constructor
  · rintro ⟨⟨a₁, ha₁, hg⟩, ⟨a₂, ha₂, hf⟩⟩
    have heq : (⟨a₂.val, a₂.property⟩ : A) = ⟨a₁.val, a₁.property⟩ := Subtype.ext (ha₂.trans ha₁.symm)
    refine ⟨⟨a₁.val, a₁.property⟩, ha₁, hg, ?_⟩
    exact heq ▸ hf
  · rintro ⟨a, rfl, hg, hf⟩
    exact ⟨⟨⟨a.val, a.property⟩, rfl, hg⟩, ⟨⟨a.val, a.property⟩, rfl, hf⟩⟩

/-- **Remark 10.2: the input of [FY, Theorem 5.37] at `i = 2`**, read as `g_2^N ⊕ f_2^{m_2}` with
`m_2 = M`: the map `(g^N, f^M)` on `𝒳^♯_{g^N, 1} ∩ 𝒳^♯_{f, 1/M}`, whose leading terms lie in the label
space `1^♯ × 1^♯` of `ϑ^{(2)} = (1, 1)`. -/
def fyInputTwo (N M : ℕ+) :
    LeadingTermMap (fyDomainTwo A g f N M) (labelSpace WeightSeq.oneOne) where
  h := pairMap ((mapCToS0 (powMap g N)).restrict (fyDomainTwo_subset A g f N M))
    ((mapCToS0 (powMap f M)).restrict (fyDomainTwo_subset A g f N M))
  mem := by
    have ht : (ratVal 1).val = Values.vfValueHom tElem := by
      rw [ratVal_one]
      exact DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient
    refine pairMap_mem
      ((mapCToS0 (powMap g N)).restrict (fyDomainTwo_subset A g f N M))
      ((mapCToS0 (powMap f M)).restrict (fyDomainTwo_subset A g f N M)) ?_ ?_
    · intro x
      obtain ⟨a, ha, hga, _⟩ := (fyDomainTwo_mem_iff A g f N M x.val).mp x.property
      have heq : (⟨x.val, fyDomainTwo_subset A g f N M x.property⟩ : A) = a := Subtype.ext ha.symm
      change Values.vfValueHom
          ((g ⟨x.val, fyDomainTwo_subset A g f N M x.property⟩).val 0 ^ (N : ℕ)) =
        Values.vfValueHom tElem
      rw [heq, ← ht]
      exact hga
    · intro x
      obtain ⟨a, ha, _, hfa⟩ := (fyDomainTwo_mem_iff A g f N M x.val).mp x.property
      have heq : (⟨x.val, fyDomainTwo_subset A g f N M x.property⟩ : A) = a := Subtype.ext ha.symm
      change Values.vfValueHom
          ((f ⟨x.val, fyDomainTwo_subset A g f N M x.property⟩).val 0 ^ (M : ℕ)) =
        Values.vfValueHom tElem
      rw [heq, ← ht]
      have hmul : ((M : ℕ) : ℚ) * (1 / (M : ℚ)) = 1 :=
        mul_one_div_cancel (Nat.cast_ne_zero.mpr M.pos.ne')
      rw [← hmul]
      exact (inputs_value_pow_iff ((f a).val 0) M M.pos (1 / (M : ℚ))).mpr hfa

/-! ## Remark 10.2 -/

/-- **Remark 10.2**, the angular class of Section 4 of `g_i^N ⊕ f_i^{b'_i}` (the right side of
Proposition 10.1 (b) in Remark 10.2; not the angular integral of [FY, Remark 5.27]): for
`2 ≤ i ≤ ℓ`, `∫^ac[𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}, rv ∘ (g^N, f^{b'_i})] = B_i`. -/
theorem remark_10_2_a (N : ℕ) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    intAc (fyInput A g f N m ℓ hm i hi hiℓ) = bClass A g f N m ℓ hm i hi hiℓ := by
  have hb_pos : 0 < bPrime m i := Nat.pos_of_dvd_of_pos (bPrime_dvd m hi) (m i).pos
  have hmul : (bPrime m i : ℚ) * (1 / (m i : ℚ)) = (bPrime m i : ℚ) / (m i : ℚ) :=
    mul_one_div _ _
  have hD : fyDomain A g f N m i = sliceS A g f N m i := by
    apply inputs_gammaGroundDefSet_ext
    ext x
    rw [fyDomain_mem_iff]
    change (∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ N) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
        Values.vfValueHom ((f a).val 0) = (ratVal (1 / (m i : ℚ))).val) ↔
      (∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ N) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
        Values.vfValueHom ((f a).val 0 ^ bPrime m i) =
          (ratVal ((bPrime m i : ℚ) / (m i : ℚ))).val)
    refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← hmul]
    exact (inputs_value_pow_iff ((f a).val 0) (bPrime m i) hb_pos (1 / (m i : ℚ))).symm
  refine inputs_intAc_eq_of_domain_eq hD
    (fyInput A g f N m ℓ hm i hi hiℓ) (bLeadingTermMap A g f N m ℓ hm i hi hiℓ) ?_
  intro x x' hx
  have ha : (⟨x.val, fyDomain_subset A g f N m i x.property⟩ : A) =
      ⟨x'.val, sliceS_subset A g f N m i x'.property⟩ := Subtype.ext hx
  funext j
  fin_cases j
  · change (g ⟨x.val, fyDomain_subset A g f N m i x.property⟩).val 0 ^ N =
      (g ⟨x'.val, sliceS_subset A g f N m i x'.property⟩).val 0 ^ N
    rw [ha]
  · change (f ⟨x.val, fyDomain_subset A g f N m i x.property⟩).val 0 ^ bPrime m i =
      (f ⟨x'.val, sliceS_subset A g f N m i x'.property⟩).val 0 ^ bPrime m i
    rw [ha]

/-- **Remark 10.2** at `i = 2`, with `m_2 = M`: the angular class of Section 4 of `g_2^N ⊕ f_2^{m_2}`
(not the angular integral of [FY, Remark 5.27]) is `B_{N,M}`. -/
theorem remark_10_2_b (N M : ℕ+) : intAc (fyInputTwo A g f N M) = angularInputB A g f N M := by
  have ht : (ratVal 1).val = Values.vfValueHom tElem := by
    rw [ratVal_one]
    exact DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient
  have hmul : ((M : ℕ) : ℚ) * (1 / (M : ℚ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr M.pos.ne')
  have hD : fyDomainTwo A g f N M = equalSlice A g f N M := by
    apply inputs_gammaGroundDefSet_ext
    ext x
    rw [fyDomainTwo_mem_iff]
    change (∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = (ratVal 1).val ∧
        Values.vfValueHom ((f a).val 0) = (ratVal (1 / (M : ℚ))).val) ↔
      (∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
        Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem)
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [← ht]
    refine and_congr_right fun _ => ?_
    have hpow := (inputs_value_pow_iff ((f a).val 0) M M.pos (1 / (M : ℚ))).symm
    rwa [hmul] at hpow
  refine inputs_intAc_eq_of_domain_eq hD (fyInputTwo A g f N M)
    (pairLeadingTermMap (gPowSlice A g f N M) (fPowSlice A g f N M)
      (gPowSlice_value A g f N M) (fPowSlice_value A g f N M)) ?_
  intro x x' hx
  have ha : (⟨x.val, fyDomainTwo_subset A g f N M x.property⟩ : A) =
      ⟨x'.val, equalSlice_subset A g f N M x'.property⟩ := Subtype.ext hx
  funext j
  fin_cases j
  · change (g ⟨x.val, fyDomainTwo_subset A g f N M x.property⟩).val 0 ^ (N : ℕ) =
      (g ⟨x'.val, equalSlice_subset A g f N M x'.property⟩).val 0 ^ (N : ℕ)
    rw [ha]
  · change (f ⟨x.val, fyDomainTwo_subset A g f N M x.property⟩).val 0 ^ (M : ℕ) =
      (f ⟨x'.val, equalSlice_subset A g f N M x'.property⟩).val 0 ^ (M : ℕ)
    rw [ha]

/-- **Remark 10.2**, by Proposition 10.1 with `b = b'_i`, `γ = 1/m_i` and `ϑ = ϑ^{(i)}`: if
`q = N/m_2 ∉ W_ex` (`W_ex = pr₁ E` for a set `E` of Proposition 5.3), then for `2 ≤ i ≤ ℓ` the map
`g_i^N ⊕ f_i^{b'_i}` satisfies the two conditions of [FY, Definition 5.23], and the convolutions
`Ψ̇`, `Ψ̈`, `Ψ` of `B_i` are those of `∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}]`. -/
theorem remark_10_2_c {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ))
    (hq : (N : ℚ) / (m 2 : ℚ) ∉ wallsEx E) (i : ℕ) (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    FYConditions (fyInput A g f N m ℓ hm i hi hiℓ) ∧
      psiDot (thetaSeq m ℓ hm i hi hiℓ) (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
          (fyIntAc (fyInput A g f N m ℓ hm i hi hiℓ)) =
        psiDot (thetaSeq m ℓ hm i hi hiℓ) (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
          (bClass A g f N m ℓ hm i hi hiℓ) ∧
      psiDdot (thetaSeq m ℓ hm i hi hiℓ) (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
          (fyIntAc (fyInput A g f N m ℓ hm i hi hiℓ)) =
        psiDdot (thetaSeq m ℓ hm i hi hiℓ) (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
          (bClass A g f N m ℓ hm i hi hiℓ) ∧
      psiConv (thetaSeq m ℓ hm i hi hiℓ) (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
          (fyIntAc (fyInput A g f N m ℓ hm i hi hiℓ)) =
        psiConv (thetaSeq m ℓ hm i hi hiℓ) (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
          (bClass A g f N m ℓ hm i hi hiℓ) := by
  have hb_dvd_2 : bPrime m i ∣ (m 2 : ℕ) := Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)
  have hb_dvd_i : bPrime m i ∣ (m i : ℕ) := bPrime_dvd m hi
  have hb_pos : 0 < bPrime m i := Nat.pos_of_dvd_of_pos hb_dvd_i (m i).pos
  let b : ℕ+ := ⟨bPrime m i, hb_pos⟩
  let γ : ℚ := 1 / (m i : ℚ)
  have hγ : 0 < γ := div_pos one_pos (Nat.cast_pos.mpr (m i).pos)
  have hN_ne : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  have hmulN : ((N : ℕ) : ℚ) * ((m 2 : ℚ) * γ / (N : ℚ)) = (m 2 : ℚ) / (m i : ℚ) := by
    dsimp only [γ]
    rw [mul_div_cancel₀ _ hN_ne, mul_one_div]
  have hS : (fyDomain A g f N m i).carrier = {x | ∃ a : A, a.val = x ∧
      Values.vfValueHom ((g a).val 0) = (ratVal ((m 2 : ℚ) * γ / (N : ℚ))).val ∧
      Values.vfValueHom ((f a).val 0) = (ratVal γ).val} := by
    ext x
    rw [fyDomain_mem_iff]
    refine exists_congr fun a => and_congr_right fun _ => and_congr_left fun _ => ?_
    rw [← hmulN]
    exact inputs_value_pow_iff ((g a).val 0) N N.pos ((m 2 : ℚ) * γ / (N : ℚ))
  have hϑ₁ : (thetaSeq m ℓ hm i hi hiℓ).w1 = (m 2 : ℚ) * γ := by
    change (m 2 : ℚ) / (m i : ℚ) = (m 2 : ℚ) * (1 / (m i : ℚ))
    exact (mul_one_div _ _).symm
  have hϑlam : 1 / (((thetaSeq m ℓ hm i hi hiℓ).lam : ℕ) : ℚ) = (b : ℚ) * γ := by
    rw [lam_thetaSeq m ℓ hm i hi hiℓ,
      Nat.cast_div hb_dvd_i (Nat.cast_ne_zero.mpr hb_pos.ne'), one_div_div]
    exact (mul_one_div _ _).symm
  have hL : ∀ (x : fyDomain A g f N m i) (a : A), a.val = x.val →
      ((fyInput A g f N m ℓ hm i hi hiℓ).h x).val = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)] := by
    intro x a ha
    have heq : (⟨x.val, fyDomain_subset A g f N m i x.property⟩ : A) = a := Subtype.ext ha.symm
    funext j
    fin_cases j
    · change (g ⟨x.val, fyDomain_subset A g f N m i x.property⟩).val 0 ^ (N : ℕ) =
        (g a).val 0 ^ (N : ℕ)
      rw [heq]
    · change (f ⟨x.val, fyDomain_subset A g f N m i x.property⟩).val 0 ^ bPrime m i =
        (f a).val 0 ^ (b : ℕ)
      rw [heq]
      rfl
  have hcond := proposition_10_1_a A g f hE hEP N (m 2) hq b γ hb_dvd_2 hγ
    (fyDomain A g f N m i) hS (thetaSeq m ℓ hm i hi hiℓ) hϑ₁ hϑlam
    (fyInput A g f N m ℓ hm i hi hiℓ) hL
  have ⟨hdot, hddot⟩ := proposition_10_1_b A g f hE hEP N (m 2) hq b γ hb_dvd_2 hγ
    (fyDomain A g f N m i) hS (thetaSeq m ℓ hm i hi hiℓ) hϑ₁ hϑlam
    (fyInput A g f N m ℓ hm i hi hiℓ) hL (two_le_thetaSeq_len m ℓ hm i hi hiℓ)
  rw [remark_10_2_a A g f N m ℓ hm i hi hiℓ] at hdot hddot
  refine ⟨hcond, hdot, hddot, ?_⟩
  simp only [psiConv, AddMonoidHom.sub_apply, hddot, hdot]

/-- **Remark 10.2** at `i = 2`, with `m_2 = M`: if `q = N/M ∉ W_ex`, the input, read as
`g_2^N ⊕ f_2^{m_2}`, satisfies the two conditions of [FY, Definition 5.23], and the convolutions
`Ψ̇`, `Ψ̈`, `Ψ` of `B_{N,M}` are those of `∫^ac_{(1,1)}[g_2^N ⊕ f_2^{m_2}]`. -/
theorem remark_10_2_d {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N M : ℕ+) (hq : (N : ℚ) / (M : ℚ) ∉ wallsEx E) :
    FYConditions (fyInputTwo A g f N M) ∧
      psiDot WeightSeq.oneOne le_rfl (fyIntAc (fyInputTwo A g f N M)) =
        psiDot WeightSeq.oneOne le_rfl (angularInputB A g f N M) ∧
      psiDdot WeightSeq.oneOne le_rfl (fyIntAc (fyInputTwo A g f N M)) =
        psiDdot WeightSeq.oneOne le_rfl (angularInputB A g f N M) ∧
      psiConv WeightSeq.oneOne le_rfl (fyIntAc (fyInputTwo A g f N M)) =
        psiConv WeightSeq.oneOne le_rfl (angularInputB A g f N M) := by
  let γ : ℚ := 1 / (M : ℚ)
  have hγ : 0 < γ := div_pos one_pos (Nat.cast_pos.mpr M.pos)
  have hMγ : (M : ℚ) * γ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr M.pos.ne')
  have hN_ne : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  have hmulN : ((N : ℕ) : ℚ) * ((M : ℚ) * γ / (N : ℚ)) = 1 := by
    rw [mul_div_cancel₀ _ hN_ne, hMγ]
  have hS : (fyDomainTwo A g f N M).carrier = {x | ∃ a : A, a.val = x ∧
      Values.vfValueHom ((g a).val 0) = (ratVal ((M : ℚ) * γ / (N : ℚ))).val ∧
      Values.vfValueHom ((f a).val 0) = (ratVal γ).val} := by
    ext x
    rw [fyDomainTwo_mem_iff]
    refine exists_congr fun a => and_congr_right fun _ => and_congr_left fun _ => ?_
    rw [← hmulN]
    exact inputs_value_pow_iff ((g a).val 0) N N.pos ((M : ℚ) * γ / (N : ℚ))
  have hϑ₁ : WeightSeq.oneOne.w1 = (M : ℚ) * γ := hMγ.symm
  have hϑlam : 1 / ((WeightSeq.oneOne.lam : ℕ) : ℚ) = (M : ℚ) * γ := by
    rw [inputs_oneOne_lam, Nat.cast_one, div_one, hMγ]
  have hL : ∀ (x : fyDomainTwo A g f N M) (a : A), a.val = x.val →
      ((fyInputTwo A g f N M).h x).val = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (M : ℕ)] := by
    intro x a ha
    have heq : (⟨x.val, fyDomainTwo_subset A g f N M x.property⟩ : A) = a := Subtype.ext ha.symm
    funext j
    fin_cases j
    · change (g ⟨x.val, fyDomainTwo_subset A g f N M x.property⟩).val 0 ^ (N : ℕ) =
        (g a).val 0 ^ (N : ℕ)
      rw [heq]
    · change (f ⟨x.val, fyDomainTwo_subset A g f N M x.property⟩).val 0 ^ (M : ℕ) =
        (f a).val 0 ^ (M : ℕ)
      rw [heq]
  have hcond := proposition_10_1_a A g f hE hEP N M hq M γ (dvd_refl _) hγ
    (fyDomainTwo A g f N M) hS WeightSeq.oneOne hϑ₁ hϑlam
    (fyInputTwo A g f N M) hL
  have ⟨hdot, hddot⟩ := proposition_10_1_b A g f hE hEP N M hq M γ (dvd_refl _) hγ
    (fyDomainTwo A g f N M) hS WeightSeq.oneOne hϑ₁ hϑlam
    (fyInputTwo A g f N M) hL le_rfl
  rw [remark_10_2_b A g f N M] at hdot hddot
  refine ⟨hcond, hdot, hddot, ?_⟩
  simp only [psiConv, AddMonoidHom.sub_apply, hddot, hdot]

/-- **Remark 10.2**, under the coprimality assumption of [FY, Notation 5.29] (`gcd(m_j, m_k) = 1` for
`2 ≤ j < k ≤ ℓ`): for `2 < i ≤ ℓ`, `b'_i = 1` and `λ_i = m_i`, so that `g_i^N ⊕ f_i^{b'_i}` is
literally the input `g_i^N ⊕ f_i`, and the identification is literal. -/
theorem remark_10_2_coprime (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ))
    (hcop : ∀ j k : ℕ, 2 ≤ j → j < k → k ≤ ℓ → Nat.Coprime (m j) (m k))
    (i : ℕ) (hi : 3 ≤ i) (hiℓ : i ≤ ℓ) :
    bPrime m i = 1 ∧ ((thetaSeq m ℓ hm i (by omega) hiℓ).lam : ℕ) = (m i : ℕ) := by
  have h2 : bPrime m i ∣ (m 2 : ℕ) :=
    Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hi' : bPrime m i ∣ (m i : ℕ) := bPrime_dvd m (by omega)
  have hb : bPrime m i = 1 := by
    have hc : Nat.gcd (m 2 : ℕ) (m i : ℕ) = 1 := hcop 2 i le_rfl (by omega) hiℓ
    exact Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd h2 hi')
  refine ⟨hb, ?_⟩
  rw [lam_thetaSeq, hb, Nat.div_one]

end AllExponent.Section10
