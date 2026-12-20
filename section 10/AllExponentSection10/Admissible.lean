import AllExponentSection10.FYClass

/-! # Section 10: Proposition 10.1

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` (in the paper, the tube `𝒳` and the functions
`g`, `f`), positive integers `N`, `M` with `q = N/M ∉ W_ex`, `b ∈ ℤ⁺` with `b ∣ M` and `γ ∈ ℚ⁺`, let
`h = (g^N, f^b)` on the set `S = {x ∈ A : v(g) = Mγ/N, v(f) = γ}`, and let `ϑ` be a weight sequence
with `ϑ₁ = Mγ` and `1/λ = bγ`. Here `W_ex = pr₁ E` for a set `E` of Proposition 5.3 (hypotheses
`hE`, `hEP`), `S` is given by its carrier (`hS`), and `h` is the map of a leading-term map
`L : LeadingTermMap S (labelSpace ϑ)` (`hL`).

* **Proposition 10.1 (a)** (`proposition_10_1_a`): `h` satisfies the two conditions of
  [FY, Definition 5.23] for `ϑ`, with fiberwise integrals depending only on the leading terms.
* **Proposition 10.1 (b)** (`proposition_10_1_b`): with the angular integral `∫^ac_ϑ` of
  [FY, Remark 5.27], `Ψ̇_ϑ(∫^ac_ϑ[h]) = Ψ̇_ϑ(∫^ac[S, rv ∘ h])` and
  `Ψ̈_ϑ(∫^ac_ϑ[h]) = Ψ̈_ϑ(∫^ac[S, rv ∘ h])`.

Proof of (a) (the paper's). By Proposition 5.3 and the remark following it, `(g, f)` admits a uniform
exact presentation on `Ω_q`. Fix target values `a'`, `b'` with leading terms `s₁`, `s*`. For every
pair of leading terms `(u, w)` with `u^N = s₁` and `w^b = s*`, Hensel's lemma gives exactly one
`a ∈ u^♯` with `a^N = a'` and exactly one `b₀ ∈ w^♯` with `b₀^b = b'`. The fiber of `h` over
`(a', b')` is therefore the disjoint union of the exact fibers of `(g, f)` over the finitely many such
`(a, b₀)`, all of which have leading terms in `Ω_q`. Through the uniform exact presentation it is
presented, uniformly in `(a', b')`, by the disjoint union `U_s` of the objects `U_{u,w}` with the root
labels `(u, w)` retained, which only depends on `s = (s₁, s*)`. (b) follows from (a) and
`psi_fyIntAc`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section10

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8 AllExponent.Section9

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

private abbrev fyRV (ab : Fin 2 → VFU) : Fin 2 → RV0U := fun i => rvU (ab i)

private theorem fy_rv_pow (x : VFU) (k : ℕ) : rvU (x ^ k) = rvU x ^ k :=
  map_pow (RVOperations.rvHom (M := 𝕌)) x k

private abbrev fyValuation : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem fy_hensel_near_one {r : ℕ} (hr : r ≠ 0) {d : VFU}
    (hd : fyValuation (d - 1) < 1) :
    ∃! y : VFU, fyValuation (y - 1) < 1 ∧ y ^ r = d := by
  let v := fyValuation
  let R := v.valuationSubring
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing R := SpecialTransformations.Section7.valuationRing_henselian v
  have hle (x : VFU) (hx : v (x - 1) < 1) : x ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    calc
      v x = v ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (v (x - 1)) (v 1) := v.map_add _ _
      _ ≤ 1 := max_le hx.le (le_of_eq (map_one v))
  let dR : R := ⟨d, hle d hd⟩
  let pol : Polynomial R := Polynomial.X ^ r - Polynomial.C dR
  have hm : pol.Monic := Polynomial.monic_X_pow_sub_C dR hr
  have hev (y : R) : pol.eval y = y ^ r - dR := by simp [pol]
  have hc0 : pol.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff VFU v).mpr
    rw [hev, one_pow]
    change v (1 - d) < 1
    rw [show (1 - d) = -(d - 1) by ring, Valuation.map_neg]
    exact hd
  have hunit : IsUnit (pol.derivative.eval 1) := by
    simp only [pol, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
      one_pow, mul_one]
    let i : ℂ →+* R :=
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).codRestrict R
        complex_mem_valuationSubring
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr : (r : ℂ) ≠ 0)).map i
  obtain ⟨y, hy, hyclose⟩ := HenselianLocalRing.is_henselian pol hm (1 : R) hc0 hunit
  have hypow : y ^ r = dR := sub_eq_zero.mp ((hev y).symm.trans hy)
  refine ⟨y.val, ⟨(Valuation.mem_maximalIdeal_iff VFU v).mp hyclose, congrArg Subtype.val hypow⟩, ?_⟩
  intro z hz
  let zR : R := ⟨z, hle z hz.1⟩
  have hzroot : pol.eval zR = 0 := by
    rw [hev, sub_eq_zero]
    exact Subtype.val_injective hz.2
  have hzclose : zR - 1 ∈ IsLocalRing.maximalIdeal R :=
    (Valuation.mem_maximalIdeal_iff VFU v).mpr hz.1
  exact congrArg Subtype.val (DiamondIntegral.Section2.hensel_root_unique
    pol 1 zR y hzroot hy hzclose hyclose hunit)

private theorem fy_root_of_rv_pow {r : ℕ} (hr : r ≠ 0) {w : RV0U}
    (hw : w ≠ 0) {d : VFU} (hd : rvU d = w ^ r) :
    ∃! x : VFU, rvU x = w ∧ x ^ r = d := by
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ fyValuation (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers fyValuation Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one fyValuation x
  obtain ⟨x₀, hx₀⟩ := DiamondIntegral.Section2.rv_surjective w
  have hx₀' : ν x₀ = w := hx₀
  have hx₀nz : x₀ ≠ 0 := by
    intro hz
    apply hw
    rw [← hx₀', hz, map_zero]
  have hR : ν (d / x₀ ^ r) = ν 1 := by
    rw [map_div₀, map_pow, hx₀', show ν d = w ^ r from hd, map_one, div_self (pow_ne_zero _ hw)]
  obtain ⟨y, hy, hunique⟩ := fy_hensel_near_one hr ((hRV _).mp hR)
  have hyr : ν y = ν 1 := (hRV _).mpr hy.1
  refine ⟨x₀ * y, ⟨?_, ?_⟩, ?_⟩
  · change ν (x₀ * y) = w
    rw [map_mul, hx₀', hyr, map_one, mul_one]
  · rw [mul_pow, hy.2, mul_div_cancel₀ _ (pow_ne_zero _ hx₀nz)]
  · intro x hx
    have hxrv : ν (x / x₀) = ν 1 := by
      rw [map_div₀, (show ν x = w from hx.1), hx₀', map_one, div_self hw]
    have hxy := hunique (x / x₀) ⟨(hRV _).mp hxrv, by rw [div_pow, hx.2]⟩
    rw [← hxy, mul_div_cancel₀ _ hx₀nz]

private theorem fy_rv_pow_finite {r : ℕ} (hr : r ≠ 0) (v : RV0U) :
    {w : RV0U | w ^ r = v}.Finite := by
  obtain ⟨d, hd⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) v
  let roots : Finset VFU := Polynomial.nthRootsFinset r d
  refine ((roots.finite_toSet.image rvU).insert 0).subset ?_
  intro w hw
  by_cases hw0 : w = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hw0)
  · obtain ⟨x, ⟨hx, hpow⟩, _⟩ := fy_root_of_rv_pow hr hw0 (hd.trans hw.symm)
    exact Set.mem_insert_iff.mpr (Or.inr ⟨x, (Polynomial.mem_nthRootsFinset
      (Nat.pos_of_ne_zero hr) d).mpr hpow, hx⟩)

private abbrev fyVFPower (N b : ℕ+) (ab : Fin 2 → VFU) : Fin 2 → VFU :=
  ![ab 0 ^ (N : ℕ), ab 1 ^ (b : ℕ)]

/-- The two leading terms determine the unique exact parameters above a given pair of powers. -/
private theorem fyExactPower_restore (N b : ℕ+) (uw : Fin 2 → RV0U) (t : Fin 2 → VFU)
    (hn : ∀ i, uw i ≠ 0) (hg : uw 0 ^ (N : ℕ) = rvU (t 0))
    (hf : uw 1 ^ (b : ℕ) = rvU (t 1)) :
    ∃! ab : Fin 2 → VFU, fyRV ab = uw ∧ fyVFPower N b ab = t := by
  obtain ⟨a, ha, hua⟩ := fy_root_of_rv_pow N.ne_zero (hn 0) hg.symm
  obtain ⟨c, hc, huc⟩ := fy_root_of_rv_pow b.ne_zero (hn 1) hf.symm
  refine ⟨![a, c], ⟨?_, ?_⟩, ?_⟩
  · funext i
    fin_cases i
    · exact ha.1
    · exact hc.1
  · funext i
    fin_cases i
    · exact ha.2
    · exact hc.2
  · intro ab hab
    funext i
    fin_cases i
    · exact hua _ ⟨congrFun hab.1 0, congrFun hab.2 0⟩
    · exact huc _ ⟨congrFun hab.1 1, congrFun hab.2 1⟩

private theorem fyExact_saturated {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (N b : ℕ+)
    {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {ϑ : WeightSeq} (L : LeadingTermMap S (labelSpace ϑ))
    (hsub : S.carrier ⊆ A.carrier)
    (hL : ∀ (x : S) (a : A), a.val = x.val →
      (L.h x).val = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)])
    (hΩ : ∀ (x : S) (a : A), a.val = x.val → fyRV ![(g a).val 0, (f a).val 0] ∈ Ω.carrier)
    (hΩnz : ∀ (uw : Fin 2 → RV0U), uw ∈ Ω.carrier → ∀ i, uw i ≠ 0)
    (hS_of_pow : ∀ (a : A) (t : Fin 2 → VFU),
      t = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)] →
      fyRV t ∈ (labelSpace ϑ).carrier → a.val ∈ S.carrier) :
    FYSaturated L := by
  intro x t ht
  let a : A := ⟨x.val, hsub x.property⟩
  let p : Fin 2 → VFU := ![(g a).val 0, (f a).val 0]
  have hp : fyRV p ∈ Ω.carrier := hΩ x a rfl
  change fyRV t = fyRV (L.h x).val at ht
  have htarget := L.mem x
  change fyRV (L.h x).val ∈ (labelSpace ϑ).carrier at htarget
  have h₀ : (fyRV p 0) ^ (N : ℕ) = rvU (t 0) := by
    rw [← fy_rv_pow]
    exact ((congrFun ht 0).trans (congrArg (fun z : Fin 2 → VFU => rvU (z 0)) (hL x a rfl))).symm
  have h₁ : (fyRV p 1) ^ (b : ℕ) = rvU (t 1) := by
    rw [← fy_rv_pow]
    exact ((congrFun ht 1).trans (congrArg (fun z : Fin 2 → VFU => rvU (z 1)) (hL x a rfl))).symm
  obtain ⟨ab, hab, _⟩ := fyExactPower_restore N b (fyRV p) t (hΩnz _ hp) h₀ h₁
  obtain ⟨a', hg', hf'⟩ := (U.fibre_nonempty_iff p ab hab.1.symm hp).mp ⟨a, rfl, rfl⟩
  have hab' : ![(g a').val 0, (f a').val 0] = ab := by
    funext i
    fin_cases i
    · exact hg'
    · exact hf'
  have ht' : t = ![(g a').val 0 ^ (N : ℕ), (f a').val 0 ^ (b : ℕ)] :=
    hab.2.symm.trans (congrArg (fyVFPower N b) hab'.symm)
  let x' : S := ⟨a'.val, hS_of_pow a' t ht' (ht.symm ▸ htarget)⟩
  exact ⟨x', (hL x' a' rfl).trans ht'.symm⟩

open DiamondIntegral.Section8.GammaCells in
private theorem fy_ratVal_pow (q : ℚ) (k : ℕ) :
    ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem fy_nonzero_of_value {x : VFU} {q : ℚ}
    (h : Values.vfValueHom x = (ratVal q).val) : x ≠ 0 := by
  intro hx
  rw [hx, map_zero, ← Values.infinity_eq_zero] at h
  exact (ratVal q).property h.symm

private theorem fy_value_pow (x : VFU) (k : ℕ) (q : ℚ)
    (h : Values.vfValueHom x = (ratVal q).val) :
    Values.vfValueHom (x ^ k) = (ratVal ((k : ℚ) * q)).val := by
  rw [map_pow, h, ← fy_ratVal_pow]
  exact (map_pow Values.gammaValHom (ratVal q) k).symm

private theorem fy_value_of_pow (x : VFU) (k : ℕ) (hk : k ≠ 0) (q : ℚ)
    (h : Values.vfValueHom (x ^ k) = (ratVal ((k : ℚ) * q)).val) :
    Values.vfValueHom x = (ratVal q).val := by
  have hx : x ≠ 0 := by
    intro hx
    apply fy_nonzero_of_value h
    rw [hx, zero_pow hk]
  let v : GammaU := ⟨Values.vfValueHom x, by
    change Values.vrv (CanonicalRV.encodedRv x) ≠ Values.infinity
    exact fun hz => hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hz))⟩
  have hv : v ^ k = ratVal q ^ k := by
    apply Subtype.ext
    change Values.gammaValHom (v ^ k) = (ratVal q ^ k).val
    rw [map_pow, fy_ratVal_pow]
    change Values.vfValueHom x ^ k = _
    rw [← map_pow]
    exact h
  exact congrArg Subtype.val ((pow_left_strictMono (M := GammaU) hk).injective hv)

private theorem fy_slope_values (N M : ℕ+) (γ : ℚ) :
    ((((N : ℚ) / (M : ℚ)).den : ℕ) : ℚ) * γ =
      ((((N : ℚ) / (M : ℚ)).num.natAbs : ℕ) : ℚ) * ((M : ℚ) * γ / (N : ℚ)) := by
  have hN : (N : ℚ) ≠ 0 := by positivity
  have hd : (Nat.gcd N M : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left (M : ℕ) N.pos).ne'
  have hnum : (Nat.gcd N M : ℚ) * (((N : ℚ) / (M : ℚ)).num.natAbs : ℚ) = N := by
    exact_mod_cast slope_num N M
  have hden : (Nat.gcd N M : ℚ) * (((N : ℚ) / (M : ℚ)).den : ℚ) = M := by
    exact_mod_cast slope_den N M
  apply mul_left_cancel₀ hd
  rw [← mul_assoc, ← mul_assoc, hden, hnum]
  field_simp

private theorem fy_mem_omegaSlope (N M : ℕ+) {γ : ℚ} (hγ : 0 < γ) {x y : VFU}
    (hx : Values.vfValueHom x = (ratVal ((M : ℚ) * γ / (N : ℚ))).val)
    (hy : Values.vfValueHom y = (ratVal γ).val) :
    fyRV ![x, y] ∈ (omegaSlopeDef ((N : ℚ) / (M : ℚ))).carrier := by
  have hp {q : ℚ} (hq : 0 < q) : 1 < (ratVal q).val := by
    change (1 : GammaU).val < (ratVal q).val
    change (1 : GammaU) < ratVal q
    rw [← DiamondIntegral.Section8.Hm.qpow_zero' ambient]
    exact (DiamondIntegral.Section8.Hm.qpow_lt_iff ambient).mpr hq
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨(RVOperations.rv_ne_zero x).mpr (fy_nonzero_of_value hx),
        show 1 < Values.vfValueHom x from hx.symm ▸ hp (by positivity)⟩
    · exact ⟨(RVOperations.rv_ne_zero y).mpr (fy_nonzero_of_value hy),
        show 1 < Values.vfValueHom y from hy.symm ▸ hp hγ⟩
  · change Values.vrv (rvU y ^ ((N : ℚ) / (M : ℚ)).den) =
      Values.vrv (rvU x ^ ((N : ℚ) / (M : ℚ)).num.natAbs)
    rw [← fy_rv_pow, ← fy_rv_pow]
    change Values.vfValueHom (y ^ _) = Values.vfValueHom (x ^ _)
    rw [fy_value_pow _ _ _ hy, fy_value_pow _ _ _ hx, fy_slope_values]

private def fyExactMap {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {ϑ : WeightSeq} (L : LeadingTermMap S (labelSpace ϑ)) (hsub : S.carrier ⊆ A.carrier) :
    GammaGroundMap (fyFibres L)
      (GammaGroundDefSet.univ ambient.hc S0_base (paramMixedSpace 2 n 0)) := by
  let xMap : GammaGroundMap (fyFibres L) (setCToS0 A) :=
    GammaGroundMap.ofGlobal _ _ (universalProductSnd (rawVFSpace 2) (rawMixedSpace n 0) S0_base.real)
      (by
        intro z
        rcases z.property with ⟨x, hx, _⟩
        change z.val.2 ∈ A.carrier
        exact hx ▸ hsub x.property)
  let append := GammaGroundMap.ofGlobal
    ((GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)).prod
      (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap S0_base.real 1 1) (fun _ => Set.mem_univ _)
  let pair := append.comp ((mapCToS0 g).pair (mapCToS0 f))
  exact ((pair.comp xMap).pair xMap).toUniv

private theorem fyExactMap_apply
    {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {ϑ : WeightSeq} (L : LeadingTermMap S (labelSpace ϑ)) (hsub : S.carrier ⊆ A.carrier)
    (z : fyFibres L) (a : A) (ha : a.val = z.val.2) :
    (fyExactMap A g f L hsub z).val = (![(g a).val 0, (f a).val 0], z.val.2) := by
  have hx : z.val.2 ∈ A.carrier := ha ▸ a.property
  change (vfAppend (g ⟨z.val.2, hx⟩).val (f ⟨z.val.2, hx⟩).val, z.val.2) = _
  have he : (⟨z.val.2, hx⟩ : A) = a := Subtype.ext ha.symm
  rw [he]
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private abbrev fyGroundRealMap (Q R : Space LRV 𝕌) :=
  Map (DefSet.univ Q S0_base.real) (DefSet.univ R S0_base.real)

private def fyRepresentative (uw : Fin 2 → RV0U) : Fin 2 → VFU :=
  Classical.choose (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private theorem fyRepresentative_rv (uw : Fin 2 → RV0U) : fyRV (fyRepresentative uw) = uw :=
  Classical.choose_spec (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private def fyLeadingAppend (m : ℕ) : fyGroundRealMap (paramRVSpace 2 m) (rawRVSpace (2 + m)) :=
  let base := S0_base.real
  let lead := (universalTupleRVMap base 2).comp (universalProductFst (rawVFSpace 2) (rawRVSpace m) base)
  (rvAppendMap base 2 m).comp ((lead.pair (universalProductSnd (rawVFSpace 2) (rawRVSpace m) base)).toUniv)

private theorem fyLeadingAppend_iff {m : ℕ} (ab : Fin 2 → VFU) (ξ : Fin m → RV0U)
    (v : Fin (2 + m) → RV0U) :
    Fin.append (fyRV ab) ξ = v ↔ fyRV ab = v ∘ Fin.castAdd m ∧ ξ = v ∘ Fin.natAdd 2 := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => (Fin.append_left _ _ i).symm,
      funext fun i => (Fin.append_right _ _ i).symm⟩
  · rintro ⟨hab, hξ⟩
    rw [hab, hξ]
    exact Fin.append_castAdd_natAdd

private def fyExponent (N b : ℕ+) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![((N : ℕ) : ℤ), 0], ![0, ((b : ℕ) : ℤ)] ]

private def fyRVPowerPair (N b : ℕ+) : fyGroundRealMap (rawRVSpace 2) (rawRVSpace 2) :=
  rvMonomialSetMap S0_base.real (fyExponent N b) (DefSet.univ (rawRVSpace 2) S0_base.real)

private theorem fyRVPowerPair_value (N b : ℕ+) (u : Fin 2 → RV0U) :
    (fyRVPowerPair N b ⟨u, Set.mem_univ _⟩).val = ![u 0 ^ (N : ℕ), u 1 ^ (b : ℕ)] := by
  funext i
  change (∏ j, u j ^ (fyExponent N b i j)) = _
  fin_cases i <;> simp [fyExponent, Fin.prod_univ_two]

private def fyPowerParameter {m : ℕ} (Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace 2))
    (N b : ℕ+) (ϑ : WeightSeq) (a : Fin 2 → VFU) (v : Fin (2 + m) → RV0U) : Prop :=
  fyRV a ∈ (labelSpace ϑ).carrier ∧
    v ∘ Fin.castAdd m ∈ Ω.carrier ∧
    (v ∘ Fin.castAdd m) 0 ^ (N : ℕ) = rvU (a 0) ∧
    (v ∘ Fin.castAdd m) 1 ^ (b : ℕ) = rvU (a 1)

private theorem fyPowerParameter_definable (m : ℕ)
    (Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace 2)) (N b : ℕ+) (ϑ : WeightSeq) :
    GammaGroundDefinable ambient.hc S0_base (paramRVSpace 2 (2 + m))
      {z | fyPowerParameter Ω N b ϑ z.1 z.2} := by
  let R := rawRVSpace (M := 𝕌) 2
  let V := rawRVSpace (M := 𝕌) (2 + m)
  let base := S0_base.real
  let lead := (universalTupleRVMap base 2).comp (universalProductFst (rawVFSpace 2) V base)
  let roots := (rvSelectCoordinates (Fin.castAdd m) (DefSet.univ V base)).comp
    (universalProductSnd (rawVFSpace 2) V base)
  have he : GammaGroundDefinable ambient.hc S0_base (R.prod R) {z | z.1 = z.2} :=
    GammaGroundDefinable.of_real ((relationDefinable_iff_product Eq).mp (R.relation_eq_definable base))
  have hΩ := Ω.definable.monoBase C_base_real_subset_S0 C_base_gamma_subset_S0
  apply (((labelSpace ϑ).definable.preimage lead).inter
    ((hΩ.preimage roots).inter
      (he.preimage ((((fyRVPowerPair N b).comp roots).pair lead).toUniv)))).congr
  rintro ⟨a, v⟩
  change (fyRV a ∈ (labelSpace ϑ).carrier ∧ v ∘ Fin.castAdd m ∈ Ω.carrier ∧
    (fyRVPowerPair N b ⟨v ∘ Fin.castAdd m, Set.mem_univ _⟩).val = fyRV a) ↔ _
  rw [fyRVPowerPair_value]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁

section

variable {A g f}
  {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
  (U : UniformExactPresentation A g f Ω) (ν : Fin U.N) (N b : ℕ+) (ϑ : WeightSeq)

private def fyPowerDomain :
    GammaGroundDefSet ambient.hc S0_base (paramRVSpace 2 (2 + (U.P ν).family.arity)) := by
  let F := (U.P ν).family
  let m := F.arity
  refine ⟨{z | fyPowerParameter Ω N b ϑ z.1 z.2 ∧
    (fyRepresentative (z.2 ∘ Fin.castAdd m), z.2 ∘ Fin.natAdd 2) ∈ F.domain.carrier}, ?_⟩
  have hImage := (F.domain.definable.monoBase C_base_real_subset_S0 C_base_gamma_subset_S0).image
    (fyLeadingAppend m)
  apply ((fyPowerParameter_definable m Ω N b ϑ).inter
    (hImage.preimage (universalProductSnd (rawVFSpace 2) (rawRVSpace (2 + m)) S0_base.real))).congr
  rintro ⟨a, v⟩
  change (fyPowerParameter Ω N b ϑ a v ∧
    ∃ z ∈ F.domain.carrier, Fin.append (fyRV z.1) z.2 = v) ↔ _
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨⟨ab, ξ⟩, hξ, hav⟩
    obtain ⟨hab, rfl⟩ := (fyLeadingAppend_iff ab ξ v).mp hav
    exact (U.uniform_domain ν ab (fyRepresentative _) (hab.trans (fyRepresentative_rv _).symm)
      (by change fyRV ab ∈ Ω.carrier; rw [hab]; exact h.2.1) _).mp hξ
  · intro hξ
    exact ⟨(fyRepresentative _, _), hξ,
      (fyLeadingAppend_iff _ _ v).mpr ⟨fyRepresentative_rv _, rfl⟩⟩

private def fyPowerVolume
    (z : (Fin 2 → VFU) × (Fin (2 + (U.P ν).family.arity) → RV0U)) :
    Fin (U.P ν).family.k → RV0U :=
  (U.P ν).family.volume
    (fyRepresentative (z.2 ∘ Fin.castAdd (U.P ν).family.arity), z.2 ∘ Fin.natAdd 2)

private theorem fyPowerVolume_definable :
    GammaGroundDefinable ambient.hc S0_base
      ((paramRVSpace 2 (2 + (U.P ν).family.arity)).prod (rawRVSpace (U.P ν).family.k))
      {z | z.1 ∈ (fyPowerDomain U ν N b ϑ).carrier ∧ fyPowerVolume U ν z.1 = z.2} := by
  let F := (U.P ν).family
  let m := F.arity
  let base := S0_base.real
  let Q := paramRVSpace 2 m
  let R := rawRVSpace (M := 𝕌) F.k
  let P := paramRVSpace 2 (2 + m)
  let V := rawRVSpace (M := 𝕌) (2 + m)
  let pack : fyGroundRealMap (Q.prod R) (V.prod R) :=
    (((fyLeadingAppend m).comp (universalProductFst Q R base)).pair
      (universalProductSnd Q R base)).toUniv
  let drop : fyGroundRealMap (P.prod R) (V.prod R) :=
    ((((universalProductSnd (rawVFSpace 2) V base).comp (universalProductFst P R base))).pair
      (universalProductSnd P R base)).toUniv
  have hGraph := (F.volume_definable.monoBase C_base_real_subset_S0 C_base_gamma_subset_S0).image pack
  apply (((fyPowerParameter_definable m Ω N b ϑ).preimage (universalProductFst P R base)).inter
    (hGraph.preimage drop)).congr
  rintro ⟨⟨a, v⟩, c⟩
  change (fyPowerParameter Ω N b ϑ a v ∧ ∃ z : (Q.prod R).Carrier,
    (z.1 ∈ F.domain.carrier ∧ F.volume z.1 = z.2) ∧ (Fin.append (fyRV z.1.1) z.1.2, z.2) = (v, c))
    ↔ (fyPowerParameter Ω N b ϑ a v ∧
      (fyRepresentative (v ∘ Fin.castAdd m), v ∘ Fin.natAdd 2) ∈ F.domain.carrier) ∧
        F.volume (fyRepresentative (v ∘ Fin.castAdd m), v ∘ Fin.natAdd 2) = c
  constructor
  · rintro ⟨h, ⟨⟨⟨ab, ξ⟩, c'⟩, ⟨hξ, hvol⟩, he⟩⟩
    obtain ⟨hab, rfl⟩ := (fyLeadingAppend_iff ab ξ v).mp (congrArg Prod.fst he)
    have hRV := hab.trans (fyRepresentative_rv _).symm
    have hΩ : fyRV ab ∈ Ω.carrier := hab ▸ h.2.1
    exact ⟨⟨h, (U.uniform_domain ν ab (fyRepresentative _) hRV hΩ _).mp hξ⟩,
      (U.uniform_volume ν ab (fyRepresentative _) hRV hΩ _ hξ).symm.trans
        (hvol.trans (congrArg Prod.snd he))⟩
  · rintro ⟨⟨h, hξ⟩, hvol⟩
    exact ⟨h, ((fyRepresentative _, _), c), ⟨hξ, hvol⟩,
      Prod.ext ((fyLeadingAppend_iff _ _ v).mpr ⟨fyRepresentative_rv _, rfl⟩) rfl⟩

/-- Reindex the exact fibres by the powered parameters, retaining both leading terms as coordinates. -/
private def fyPowerFamily : RVFamily S0_base 2 0 where
  k := (U.P ν).family.k
  arity := 2 + (U.P ν).family.arity
  domain := fyPowerDomain U ν N b ϑ
  volume := fyPowerVolume U ν
  volume_definable := fyPowerVolume_definable U ν N b ϑ
  volume_ne_zero := fun _ hz => (U.P ν).family.volume_ne_zero _ hz.2
  volume_finite := by
    intro a c
    let F := (U.P ν).family
    let T := {u : RV0U | u ^ (N : ℕ) = rvU (a 0)} ×ˢ {w : RV0U | w ^ (b : ℕ) = rvU (a 1)}
    have hT : T.Finite :=
      (fy_rv_pow_finite (Nat.ne_of_gt N.pos) (rvU (a 0))).prod
        (fy_rv_pow_finite (Nat.ne_of_gt b.pos) (rvU (a 1)))
    let H (uw : RV0U × RV0U) :=
      Fin.append ![uw.1, uw.2] '' {ξ | (fyRepresentative ![uw.1, uw.2], ξ) ∈ F.domain.carrier ∧
        F.volume (fyRepresentative ![uw.1, uw.2], ξ) = c}
    have hfin : (⋃ uw ∈ T, H uw).Finite :=
      hT.biUnion (fun uw _ => (F.volume_finite (fyRepresentative ![uw.1, uw.2]) c).image _)
    apply hfin.subset
    intro v hv
    let uw := v ∘ Fin.castAdd F.arity
    let ξ := v ∘ Fin.natAdd 2
    have he : ![uw 0, uw 1] = uw := by
      funext i
      fin_cases i <;> rfl
    have hdom : fyPowerParameter Ω N b ϑ a v ∧ (fyRepresentative uw, ξ) ∈ F.domain.carrier :=
      hv.1
    have hvol : F.volume (fyRepresentative uw, ξ) = c := hv.2
    refine Set.mem_iUnion.mpr ⟨(uw 0, uw 1), Set.mem_iUnion.mpr ⟨hdom.1.2.2, ?_⟩⟩
    change v ∈ Fin.append ![uw 0, uw 1] '' _
    rw [he]
    exact ⟨ξ, ⟨hdom.2, hvol⟩, Fin.append_castAdd_natAdd⟩
  label := fun _ => Fin.elim0
  label_definable := by
    apply ((fyPowerDomain U ν N b ϑ).definable.preimage
      (universalProductFst _ _ S0_base.real)).congr
    intro z
    exact ⟨fun hz => ⟨hz, funext fun i => i.elim0⟩, And.left⟩

private theorem fyPowerFamily_mem (a : Fin 2 → VFU) (uw : Fin 2 → RV0U)
    (ξ : Fin (U.P ν).family.arity → RV0U) :
    (a, Fin.append uw ξ) ∈ (fyPowerFamily U ν N b ϑ).domain.carrier ↔
    fyRV a ∈ (labelSpace ϑ).carrier ∧ uw ∈ Ω.carrier ∧
      uw 0 ^ (N : ℕ) = rvU (a 0) ∧ uw 1 ^ (b : ℕ) = rvU (a 1) ∧
      ∃ ab, fyRV ab = uw ∧ (ab, ξ) ∈ (U.P ν).family.domain.carrier := by
  change (fyPowerParameter Ω N b ϑ a (Fin.append uw ξ) ∧
    (fyRepresentative (Fin.append uw ξ ∘ Fin.castAdd (U.P ν).family.arity),
      Fin.append uw ξ ∘ Fin.natAdd 2) ∈ (U.P ν).family.domain.carrier) ↔ _
  have hl : Fin.append uw ξ ∘ Fin.castAdd (U.P ν).family.arity = uw :=
    funext fun i => Fin.append_left _ _ i
  have hr : Fin.append uw ξ ∘ Fin.natAdd 2 = ξ := funext fun i => Fin.append_right _ _ i
  unfold fyPowerParameter
  rw [hl, hr]
  constructor
  · rintro ⟨⟨ha, hΩ, h₀, h₁⟩, hξ⟩
    exact ⟨ha, hΩ, h₀, h₁, fyRepresentative uw, fyRepresentative_rv uw, hξ⟩
  · rintro ⟨ha, hΩ, h₀, h₁, ab, hab, hξ⟩
    exact ⟨⟨ha, hΩ, h₀, h₁⟩,
      (U.uniform_domain ν ab (fyRepresentative uw) (hab.trans (fyRepresentative_rv uw).symm)
        (by change fyRV ab ∈ Ω.carrier; rw [hab]; exact hΩ) ξ).mp hξ⟩

private theorem fyPowerFamily_volume (a ab : Fin 2 → VFU) (uw : Fin 2 → RV0U)
    (ξ : Fin (U.P ν).family.arity → RV0U) (hab : fyRV ab = uw) (hΩ : uw ∈ Ω.carrier)
    (hξ : (ab, ξ) ∈ (U.P ν).family.domain.carrier) :
    (fyPowerFamily U ν N b ϑ).volume (a, Fin.append uw ξ) = (U.P ν).family.volume (ab, ξ) := by
  change (U.P ν).family.volume
    (fyRepresentative (Fin.append uw ξ ∘ Fin.castAdd (U.P ν).family.arity),
      Fin.append uw ξ ∘ Fin.natAdd 2) = _
  have hl : Fin.append uw ξ ∘ Fin.castAdd (U.P ν).family.arity = uw :=
    funext fun i => Fin.append_left _ _ i
  have hr : Fin.append uw ξ ∘ Fin.natAdd 2 = ξ := funext fun i => Fin.append_right _ _ i
  rw [hl, hr]
  exact (U.uniform_volume ν ab (fyRepresentative uw) (hab.trans (fyRepresentative_rv uw).symm)
    (by change fyRV ab ∈ Ω.carrier; rw [hab]; exact hΩ) ξ hξ).symm

private theorem fyPowerFamily_uniform_domain (a a' : Fin 2 → VFU) (h : fyRV a = fyRV a')
    (v : Fin (2 + (U.P ν).family.arity) → RV0U) :
    (a, v) ∈ (fyPowerFamily U ν N b ϑ).domain.carrier ↔
      (a', v) ∈ (fyPowerFamily U ν N b ϑ).domain.carrier := by
  change (fyPowerParameter Ω N b ϑ a v ∧ _) ↔ (fyPowerParameter Ω N b ϑ a' v ∧ _)
  unfold fyPowerParameter
  have h₀ : rvU (a 0) = rvU (a' 0) := congrFun h 0
  have h₁ : rvU (a 1) = rvU (a' 1) := congrFun h 1
  rw [h, h₀, h₁]

end

private def fyPieceSet {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {ϑ : WeightSeq} (L : LeadingTermMap S (labelSpace ϑ)) (hsub : S.carrier ⊆ A.carrier)
    (P : LabelledLiftPiece C_base (exactFibres A g f) (noLabels (exactFibres A g f))) :
    GammaGroundDefSet ambient.hc S0_base (paramMixedSpace 2 n 0) :=
  (fyExactMap A g f L hsub).preimage (setCToS0 P.piece)

private theorem fyPieceSet_mem
    {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {ϑ : WeightSeq} (L : LeadingTermMap S (labelSpace ϑ)) (hsub : S.carrier ⊆ A.carrier)
    (P : LabelledLiftPiece C_base (exactFibres A g f) (noLabels (exactFibres A g f)))
    (z : fyFibres L) :
    z.val ∈ (fyPieceSet A g f L hsub P).carrier ↔ (fyExactMap A g f L hsub z).val ∈ P.piece.carrier := by
  constructor
  · rintro ⟨w, hw, hm⟩
    have he : w = z := Subtype.ext hw
    subst w
    exact hm
  · exact fun hm => ⟨z, rfl, hm⟩

private def fyPieceGlobalMap {Q R : Space LRV 𝕌} (F : fyGroundRealMap Q R) :
    GammaGroundMap (GammaGroundDefSet.univ ambient.hc S0_base Q)
      (GammaGroundDefSet.univ ambient.hc S0_base R) :=
  GammaGroundMap.ofGlobal _ _ F (fun _ => Set.mem_univ _)

/-- A presentation piece for the power map, with the two root leading terms retained in its RV tuple. -/
private def fyPowerPiece
    {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N) (N b : ℕ+)
    {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {ϑ : WeightSeq} (L : LeadingTermMap S (labelSpace ϑ)) (hsub : S.carrier ⊆ A.carrier)
    (hL : ∀ (x : S) (a : A), a.val = x.val →
      (L.h x).val = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)])
    (hΩ : ∀ (x : S) (a : A), a.val = x.val →
      fyRV ![(g a).val 0, (f a).val 0] ∈ Ω.carrier)
    (hΩnz : ∀ uw ∈ Ω.carrier, ∀ i, uw i ≠ 0)
    (hS_of_pow : ∀ (a : A) (t : Fin 2 → VFU),
      t = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)] →
      fyRV t ∈ (labelSpace ϑ).carrier → a.val ∈ S.carrier) :
    LabelledLiftPiece S0_base (fyFibres L) (noLabelsS0 (fyFibres L)) := by
  let P := U.P ν
  let F := P.family
  let E := fyExactMap A g f L hsub
  let D := fyPieceSet A g f L hsub P
  have hD : D.carrier ⊆ (fyFibres L).carrier := E.preimage_subset (setCToS0 P.piece)
  let e : GammaGroundMap D (setCToS0 P.piece) :=
    (E.restrict hD).corestrict fun z => (fyPieceSet_mem A g f L hsub P ⟨z.val, hD z.property⟩).mp z.property
  let G : GammaGroundMap (setCToS0 P.piece)
      (GammaGroundDefSet.univ ambient.hc S0_base (paramMixedSpace 2 F.k F.arity)) := by
    refine ⟨fun z => ⟨P.map z.val, Set.mem_univ _⟩, ?_⟩
    apply (P.map_definable.monoBase C_base_real_subset_S0 C_base_gamma_subset_S0).congr
    intro z
    constructor
    · rintro ⟨hm, he⟩
      exact ⟨⟨z.1, hm⟩, rfl, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨hx ▸ x.property, hx ▸ he⟩
  let left := universalProductFst (rawVFSpace 2) (rawMixedSpace n 0) S0_base.real
  let t : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace 2)) :=
    GammaGroundMap.ofGlobal D _ left (fun _ => Set.mem_univ _)
  let ab := (fyPieceGlobalMap left).comp e.toUniv
  let uw := (fyPieceGlobalMap (universalTupleRVMap S0_base.real 2)).comp ab
  let yz := (fyPieceGlobalMap (universalProductSnd (rawVFSpace 2)
    (rawMixedSpace F.k F.arity) S0_base.real)).comp (G.comp e)
  let y := (fyPieceGlobalMap (universalProductFst (rawVFSpace F.k)
    (rawRVSpace F.arity) S0_base.real)).comp yz
  let ξ := (fyPieceGlobalMap (universalProductSnd (rawVFSpace F.k)
    (rawRVSpace F.arity) S0_base.real)).comp yz
  let v := (fyPieceGlobalMap (rvAppendMap S0_base.real 2 F.arity)).comp (uw.pair ξ).toUniv
  let out : GammaGroundMap D
      (GammaGroundDefSet.univ ambient.hc S0_base (paramMixedSpace 2 F.k (2 + F.arity))) :=
    (t.pair (y.pair v).toUniv).toUniv
  let lift (z : (paramMixedSpace 2 n 0).Carrier) :
      (paramMixedSpace 2 F.k (2 + F.arity)).Carrier :=
    if hz : z ∈ D.carrier then (out ⟨z, hz⟩).val else (z.1, (fun _ => 0, fun _ => 0))
  have hLift (z : D) :
      lift z.val = (z.val.1, ((P.map (e z).val).2.1,
        Fin.append (fyRV (e z).val.1) (P.map (e z).val).2.2)) := by
    have hz : lift z.val = (out z).val := by simp [lift, z.property]
    rw [hz]
    rfl
  have hExact (z : D) :
      ∃ x : S, ∃ a : A, a.val = x.val ∧ (L.h x).val = z.val.1 ∧
        (e z).val = (![(g a).val 0, (f a).val 0], z.val.2) := by
    have hz := hD z.property
    obtain ⟨x, hx, hh⟩ := hz
    let a : A := ⟨x.val, hsub x.property⟩
    exact ⟨x, a, rfl, hh, fyExactMap_apply A g f L hsub ⟨z.val, hD z.property⟩ a hx⟩
  have hLead (z : D) : fyRV z.val.1 ∈ (labelSpace ϑ).carrier := by
    obtain ⟨x, _, _, hx, _⟩ := hExact z
    rw [← hx]
    exact L.mem x
  have hPower (z : D) : fyVFPower N b (e z).val.1 = z.val.1 := by
    obtain ⟨x, a, ha, hx, he⟩ := hExact z
    rw [he]
    exact (hL x a ha).symm.trans hx
  have hSlope (z : D) : fyRV (e z).val.1 ∈ Ω.carrier := by
    obtain ⟨x, a, ha, _, he⟩ := hExact z
    rw [he]
    exact hΩ x a ha
  have hSecond (z : D) : (e z).val.2 = z.val.2 := by
    obtain ⟨_, _, _, _, he⟩ := hExact z
    have he₂ := congrArg (fun q : (paramMixedSpace 2 n 0).Carrier => q.2) he
    exact he₂
  have hRoot (z : D) (i : Fin 2) :
      (fyRV (e z).val.1 i) ^ (if i = 0 then (N : ℕ) else (b : ℕ)) = rvU (z.val.1 i) := by
    fin_cases i
    · change (rvU ((e z).val.1 0)) ^ (N : ℕ) = rvU (z.val.1 0)
      rw [← fy_rv_pow]
      exact congrArg rvU (congrFun (hPower z) 0)
    · change (rvU ((e z).val.1 1)) ^ (b : ℕ) = rvU (z.val.1 1)
      rw [← fy_rv_pow]
      exact congrArg rvU (congrFun (hPower z) 1)
  refine { family := fyPowerFamily U ν N b ϑ
           piece := D
           piece_subset := hD
           map := lift
           map_definable := ?_
           map_injOn := ?_
           map_image := ?_
           map_fst := fun z hz => congrArg Prod.fst (hLift ⟨z, hz⟩)
           map_label := fun _ _ => funext fun i => i.elim0 }
  · apply out.graph_definable.congr
    intro z
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨hx ▸ x.property, hx ▸ (show lift x.val = (out x).val by simp [lift, x.property]).trans he⟩
    · rintro ⟨hm, he⟩
      exact ⟨⟨z.1, hm⟩, rfl, by simpa [lift, hm] using he⟩
  · intro z hz z' hz' he
    let x : D := ⟨z, hz⟩
    let x' : D := ⟨z', hz'⟩
    change lift x.val = lift x'.val at he
    rw [hLift x, hLift x'] at he
    have ht := congrArg Prod.fst he
    have hu : fyRV (e x).val.1 = fyRV (e x').val.1 := by
      funext i
      have he₀ := congrArg (fun p => p.2.2 (Fin.castAdd F.arity i)) he
      exact ((Fin.append_left (fyRV (e x).val.1) (P.map (e x).val).2.2 i).symm.trans he₀).trans
        (Fin.append_left _ _ i)
    have hy := congrArg (fun p => p.2.1) he
    have hξ : (P.map (e x).val).2.2 = (P.map (e x').val).2.2 := by
      funext i
      have he₁ := congrArg (fun p => p.2.2 (Fin.natAdd 2 i)) he
      exact ((Fin.append_right (fyRV (e x).val.1) (P.map (e x).val).2.2 i).symm.trans he₁).trans
        (Fin.append_right _ _ i)
    obtain ⟨ab₀, _, hunique⟩ := fyExactPower_restore N b (fyRV (e x).val.1) x.val.1
      (hΩnz _ (hSlope x)) (hRoot x 0) (hRoot x 1)
    have hab : (e x).val.1 = (e x').val.1 :=
      (hunique _ ⟨rfl, hPower x⟩).trans (hunique _ ⟨hu.symm, (hPower x').trans ht.symm⟩).symm
    have hm : P.map (e x).val = P.map (e x').val :=
      Prod.ext ((P.map_fst _ (e x).property).trans (hab.trans (P.map_fst _ (e x').property).symm))
        (Prod.ext hy hξ)
    have he' := P.map_injOn (e x).property (e x').property hm
    exact Prod.ext ht ((hSecond x).symm.trans ((congrArg Prod.snd he').trans (hSecond x')))
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      let x : D := ⟨z, hz⟩
      change lift x.val ∈ _
      rw [hLift x]
      have hm : P.map (e x).val ∈ F.liftCarrier := by
        rw [← P.map_image]
        exact ⟨_, (e x).property, rfl⟩
      have hfst := P.map_fst _ (e x).property
      have hmD := hm.1
      have hmV := hm.2
      rw [hfst] at hmD hmV
      refine ⟨(fyPowerFamily_mem U ν N b ϑ _ _ _).mpr
        ⟨hLead x, hSlope x, hRoot x 0, hRoot x 1, (e x).val.1, rfl, hmD⟩, ?_⟩
      exact (fyPowerFamily_volume U ν N b ϑ _ _ _ _ rfl (hSlope x) hmD).trans hmV
    · rintro ⟨t, y, v⟩ ht
      let uw := v ∘ Fin.castAdd F.arity
      let ξ := v ∘ Fin.natAdd 2
      have hv : Fin.append uw ξ = v := Fin.append_castAdd_natAdd
      have ht' : (t, (y, Fin.append uw ξ)) ∈ (fyPowerFamily U ν N b ϑ).liftCarrier := by rwa [hv]
      obtain ⟨htlabel, hΩuw, hgp, hfp, ab₀, hab₀, hξ₀⟩ :=
        (fyPowerFamily_mem U ν N b ϑ t uw ξ).mp ht'.1
      obtain ⟨ab, hab, _⟩ := fyExactPower_restore N b uw t (hΩnz _ hΩuw) hgp hfp
      have hξ : (ab, ξ) ∈ F.domain.carrier :=
        (U.uniform_domain ν ab₀ ab (hab₀.trans hab.1.symm)
          (by change fyRV ab₀ ∈ Ω.carrier; rwa [hab₀]) ξ).mp hξ₀
      have hVol : F.volume (ab, ξ) = DiamondIntegral.Section2.tupleRV 𝕌 y :=
        (fyPowerFamily_volume U ν N b ϑ t ab uw ξ hab.1 hΩuw hξ).symm.trans ht'.2
      have hm : (ab, (y, ξ)) ∈ F.liftCarrier := ⟨hξ, hVol⟩
      rw [← P.map_image] at hm
      obtain ⟨z, hz, he⟩ := hm
      have hzab : z.1 = ab := (P.map_fst _ hz).symm.trans (congrArg Prod.fst he)
      obtain ⟨a, ha, hg, hf⟩ := P.piece_subset hz
      have hab_a : ![(g a).val 0, (f a).val 0] = z.1 := by
        funext i
        fin_cases i
        · exact hg
        · exact hf
      have hpow : t = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)] :=
        hab.2.symm.trans (congrArg (fyVFPower N b) (hab_a.trans hzab)).symm
      let x : S := ⟨a.val, hS_of_pow a t hpow htlabel⟩
      let s : fyFibres L := ⟨(t, z.2), ⟨x, ha, (hL x a rfl).trans hpow.symm⟩⟩
      have hs : (E s).val = z :=
        (fyExactMap_apply A g f L hsub s a ha).trans (Prod.ext hab_a rfl)
      have hsD : s.val ∈ D.carrier := (fyPieceSet_mem A g f L hsub P s).mpr (hs.symm ▸ hz)
      let u : D := ⟨s.val, hsD⟩
      have heu : (e u).val = z := hs
      refine ⟨u.val, u.property, ?_⟩
      change lift u.val = _
      rw [hLift u, heu, he, hzab, hab.1, hv]

/-- **Proposition 10.1 (a).** Let `E` be a set of Proposition 5.3 and `W_ex = pr₁ E`. Suppose that
(i) `q = N/M ∉ W_ex`; (ii) `b ∈ ℤ⁺` and `γ ∈ ℚ⁺`, with `b ∣ M`; (iii) `h = (g^N, f^b)` on the set
`S = {x ∈ A : v(g) = Mγ/N, v(f) = γ}`; (iv) `ϑ` is a weight sequence with `ϑ₁ = Mγ` and `1/λ = bγ`.
Then `h` satisfies the two conditions of [FY, Definition 5.23] for `ϑ`, with fiberwise integrals
depending only on the leading terms. -/
theorem proposition_10_1_a {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N M : ℕ+) (hq : (N : ℚ) / (M : ℚ) ∉ wallsEx E)
    (b : ℕ+) (γ : ℚ) (hb : (b : ℕ) ∣ (M : ℕ)) (hγ : 0 < γ)
    (S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (hS : S.carrier = {x | ∃ a : A, a.val = x ∧
      Values.vfValueHom ((g a).val 0) = (ratVal ((M : ℚ) * γ / (N : ℚ))).val ∧
      Values.vfValueHom ((f a).val 0) = (ratVal γ).val})
    (ϑ : WeightSeq) (hϑ₁ : ϑ.w1 = (M : ℚ) * γ) (hϑlam : 1 / ((ϑ.lam : ℕ) : ℚ) = (b : ℚ) * γ)
    (L : LeadingTermMap S (labelSpace ϑ))
    (hL : ∀ (x : S) (a : A), a.val = x.val →
      (L.h x).val = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)]) :
    FYConditions L := by
  let q : ℚ := (N : ℚ) / (M : ℚ)
  have hq0 : 0 < q := by dsimp [q]; positivity
  obtain ⟨U⟩ := admits_omegaSlope_of_not_mem A g f hE hEP hq0 hq
  have hsub : S.carrier ⊆ A.carrier := by
    rw [hS]
    rintro _ ⟨a, rfl, _⟩
    exact a.property
  have hΩ (x : S) (a : A) (ha : a.val = x.val) :
      fyRV ![(g a).val 0, (f a).val 0] ∈ (omegaSlopeDef q).carrier := by
    obtain ⟨a', ha', hg, hf⟩ := (Set.ext_iff.mp hS x.val).mp x.property
    have he : a' = a := Subtype.ext (ha'.trans ha.symm)
    subst a'
    exact fy_mem_omegaSlope N M hγ hg hf
  have hΩnz (uw : Fin 2 → RV0U) (hu : uw ∈ (omegaSlopeDef q).carrier) (i : Fin 2) :
      uw i ≠ 0 := (hu.1 i).1
  have hS_of_pow (a : A) (t : Fin 2 → VFU)
      (ht : t = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)])
      (hlabel : fyRV t ∈ (labelSpace ϑ).carrier) : a.val ∈ S.carrier := by
    have hN : (N : ℚ) ≠ 0 := by positivity
    have hscale : (N : ℚ) * ((M : ℚ) * γ / (N : ℚ)) = (M : ℚ) * γ := by field_simp
    obtain ⟨h₀, h₁⟩ := hlabel
    change Values.vfValueHom (t 0) = (ratVal ϑ.w1).val at h₀
    change Values.vfValueHom (t 1) = (ratVal (1 / ((ϑ.lam : ℕ) : ℚ))).val at h₁
    rw [ht, hϑ₁, ← hscale] at h₀
    rw [ht, hϑlam] at h₁
    rw [hS]
    exact ⟨a, rfl, fy_value_of_pow _ N N.ne_zero _ h₀,
      fy_value_of_pow _ b (Nat.pos_of_dvd_of_pos hb M.pos).ne' _ h₁⟩
  refine ⟨fyExact_saturated A g f U N b L hsub hL hΩ hΩnz hS_of_pow, ?_⟩
  let P := fun ν => fyPowerPiece A g f U ν N b L hsub hL hΩ hΩnz hS_of_pow
  refine ⟨⟨U.N, P, ?_, ?_, ?_, ?_⟩⟩
  · intro ν μ hνμ
    apply Set.disjoint_left.mpr
    intro z hzν hzμ
    let z' : fyFibres L := ⟨z, (P ν).piece_subset hzν⟩
    have hν := (fyPieceSet_mem A g f L hsub (U.P ν) z').mp hzν
    have hμ := (fyPieceSet_mem A g f L hsub (U.P μ) z').mp hzμ
    exact Set.disjoint_left.mp (U.disjoint ν μ hνμ) hν hμ
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hz⟩
      exact (P ν).piece_subset hz
    · intro hz
      let z' : fyFibres L := ⟨z, hz⟩
      obtain ⟨x, hx, _⟩ := z'.property
      let a : A := ⟨x.val, hsub x.property⟩
      have ha : a.val = z'.val.2 := hx
      have he := fyExactMap_apply A g f L hsub z' a ha
      have hpart : (fyExactMap A g f L hsub z').val ∈ ⋃ ν, (U.P ν).piece.carrier := by
        rw [U.cover]
        change (fyExactMap A g f L hsub z').val ∈ (exactFibres A g f).carrier ∧
          fyRV (fyExactMap A g f L hsub z').val.1 ∈ (omegaSlopeDef q).carrier
        rw [he]
        exact ⟨⟨a, ha, rfl, rfl⟩, hΩ x a rfl⟩
      obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hpart
      exact ⟨ν, (fyPieceSet_mem A g f L hsub (U.P ν) z').mpr hν⟩
  · intro ν t t' ht _ ξ
    exact fyPowerFamily_uniform_domain U ν N b ϑ t t' ht ξ
  · intro ν t t' ht hlabel ξ hξ
    rfl

/-- **Proposition 10.1 (b).** Under the hypotheses of (a), and for `ℓ ≥ 2`, with the angular
integral `∫^ac_ϑ` of [FY, Remark 5.27]:
`Ψ̇_ϑ(∫^ac_ϑ[h]) = Ψ̇_ϑ(∫^ac[S, rv ∘ h])` and `Ψ̈_ϑ(∫^ac_ϑ[h]) = Ψ̈_ϑ(∫^ac[S, rv ∘ h])`. -/
theorem proposition_10_1_b {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N M : ℕ+) (hq : (N : ℚ) / (M : ℚ) ∉ wallsEx E)
    (b : ℕ+) (γ : ℚ) (hb : (b : ℕ) ∣ (M : ℕ)) (hγ : 0 < γ)
    (S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (hS : S.carrier = {x | ∃ a : A, a.val = x ∧
      Values.vfValueHom ((g a).val 0) = (ratVal ((M : ℚ) * γ / (N : ℚ))).val ∧
      Values.vfValueHom ((f a).val 0) = (ratVal γ).val})
    (ϑ : WeightSeq) (hϑ₁ : ϑ.w1 = (M : ℚ) * γ) (hϑlam : 1 / ((ϑ.lam : ℕ) : ℚ) = (b : ℚ) * γ)
    (L : LeadingTermMap S (labelSpace ϑ))
    (hL : ∀ (x : S) (a : A), a.val = x.val →
      (L.h x).val = ![(g a).val 0 ^ (N : ℕ), (f a).val 0 ^ (b : ℕ)])
    (hϑ : 2 ≤ ϑ.len) :
    psiDot ϑ hϑ (fyIntAc L) = psiDot ϑ hϑ (intAc L) ∧
      psiDdot ϑ hϑ (fyIntAc L) = psiDdot ϑ hϑ (intAc L) :=
  psi_fyIntAc L
    (proposition_10_1_a A g f hE hEP N M hq b γ hb hγ S hS ϑ hϑ₁ hϑlam L hL) hϑ

end AllExponent.Section10
