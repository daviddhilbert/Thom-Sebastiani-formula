import AllExponentSection8.MainFormula

/-! # Section 8: the Main Theorem of the introduction, on the tube

The paper's setting: `X` a complex variety, `o ∈ X(ℂ)`, and regular functions `g`, `f` on `X` that
vanish at `o`. Here `X = V(F) ⊆ 𝔸^n` is the affine variety of a family of complex polynomials
`F = (F_1, …, F_k)` (for `k = 0`, the affine space `𝔸^n`), `o` is the origin, and `g`, `f` are
complex polynomials. Only `g(0) = 0` is used (it gives `v(g) > 0` on the tube); the formula does not
need `f(0) = 0`.

* `tubeC F`: the tube `𝒳 = X(𝔪) = {x ∈ 𝔪^n : F(x) = 0}` (Section 2's `varietyTube`), regarded over
  `ℂ`; `polyMapC A h`: a complex polynomial `h` as a map `A → VF` definable over `ℂ`.
* `polyMapC_value_pos`: if `h(0) = 0`, then `v(h) > 0` on `𝒳`; this discharges the hypothesis
  `v(g) > 0` of Theorem 8.1.
* `milnorOpC_tubeC`, `milnorSumPow_tubeC`: the terms `𝒮_h`, `𝒮_{g^N + f^M}` of the Main Theorem
  are Section 2's `𝒮_h([𝒳])` (`milnorOp` of `polyMapOn`) for the polynomials `h` and `g^N + f^M`;
  by Section 2 (`milnorOp_variety_eq_exact_fiber`, `milnorOp_smooth_hasLimit`,
  `milnorOp_affine_eq_milnorClass`) this is the motivic Milnor fiber.
* **The Main Theorem** (a)–(d) (`main_theorem_a`, `main_theorem_b`, `main_theorem_c`,
  `main_theorem_d`), as closed statements on `𝒳`. The sums over `w > q` and `w ≥ q` are finite sums
  (`finsum`) over all rationals, which make sense by (b). In (c) and (d), `W = W_sl ∪ W_ex` is the
  set of (5.6), for data `W_sl`, `E` of Propositions 5.1 and 5.3 that the statements provide
  (`isSliceWallSet_wallsAll`: it is again a set of walls). In (d), the corrections vanish and (1.1)
  becomes `𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M})`; its identification with the
  local Thom–Sebastiani formula of Fichou–Yin, Theorem 5.37 (for `ℓ = 2`), is the subject of
  Section 10.
* `milnorOp_tubeC_eq_zero_of_vanishing`, `milnorSumPow_tubeC_eq_zero_of_vanishing` (the paragraph
  after Theorem 8.1): if `h` (for instance `g^N + f^M`) vanishes identically near `o`, then
  `𝒮_h = 0`; "vanishes identically near `o`" is: `(P h)^e` lies in the ideal of `X` for a
  polynomial `P` with `P(0) ≠ 0` (`polyMapC_tubeC_eq_zero_of_vanishing`: then `h = 0` on `𝒳`). -/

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

variable {n : ℕ}

/-! ## The tube and polynomial functions over `ℂ` -/

/-- The tube `𝒳 = X(𝔪) = {x ∈ 𝔪^n : F_1(x) = … = F_k(x) = 0}` of the origin of the affine variety
`X = V(F) ⊆ 𝔸^n` (Section 2's `varietyTube`), regarded as a set definable over `ℂ`. -/
abbrev tubeC {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) :
    GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) :=
  varietyTube C_base le_rfl F

/-- The graph of `x ↦ h(x)` is definable over `ℂ`, for a complex polynomial `h`. -/
theorem polyMapC_graph_definable (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : MvPolynomial (Fin n) ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧
        (fun _ : Fin 1 => MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient h)) =
          z.2} := by
  let pMap : GammaGroundMap A
      (GammaGroundDefSet.univ ambient.hc C_base (rawMixedSpace (M := 𝕌) 1 0)) :=
    DiamondIntegral.Section5.nativeVFPolynomialMap A
      (fun _ : Fin 1 => DiamondIntegral.Section8.Milnor.fN ambient h)
      (fun _ c => DiamondIntegral.Section8.Remark815.CC_coeff ambient h c)
  let fstMap : GammaGroundMap
      (GammaGroundDefSet.univ ambient.hc C_base (rawMixedSpace (M := 𝕌) 1 0))
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
    GammaGroundMap.ofGlobal _ _
      (universalProductFst (rawVFSpace (M := 𝕌) 1) (rawRVSpace (M := 𝕌) 0) C_base.real)
      (fun _ => Set.mem_univ _)
  exact (fstMap.comp pMap).graph_definable

/-- A complex polynomial `h ∈ ℂ[x_1, …, x_n]` as a map `A → VF` definable over `ℂ` (Section 2's
`polyMapOn`, over `ℂ`). -/
def polyMapC (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : MvPolynomial (Fin n) ℂ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient h),
    Set.mem_univ _⟩
  graph_definable := polyMapC_graph_definable A h

/-- A complex polynomial that vanishes at the origin has positive valuation on the tube:
`v(h(x)) > 0` for `x ∈ 𝒳`. -/
theorem polyMapC_value_pos {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (h : MvPolynomial (Fin n) ℂ) (hh : MvPolynomial.constantCoeff h = 0) (x : tubeC F) :
    1 < Values.vfValueHom ((polyMapC (tubeC F) h x).val 0) := by
  exact DiamondIntegral.Section8.Milnor.poly_maximal ambient h hh x.property.1

/-- `h^m` is the polynomial map of `h^m`. -/
theorem powMap_polyMapC (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : MvPolynomial (Fin n) ℂ) (m : ℕ) : powMap (polyMapC A h) m = polyMapC A (h ^ m) := by
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  funext _
  change MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient h) ^ m =
    MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient (h ^ m))
  dsimp only [DiamondIntegral.Section8.Milnor.fN]
  rw [RingHom.map_pow, RingHom.map_pow]

/-- `𝒮_{g^N + f^M}` for the maps of the polynomials `g`, `f` is `𝒮_h` for the polynomial
`h = g^N + f^M`. -/
theorem milnorSumPow_polyMapC (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : MvPolynomial (Fin n) ℂ) (N M : ℕ) :
    milnorSumPow A (polyMapC A g) (polyMapC A f) N M = milnorOpC A (polyMapC A (g ^ N + f ^ M)) := by
  unfold milnorSumPow milnorOpC
  congr 1
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  funext _
  change MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient g) ^ N +
      MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient f) ^ M =
    MvPolynomial.eval a.val.1 (DiamondIntegral.Section8.Milnor.fN ambient (g ^ N + f ^ M))
  dsimp only [DiamondIntegral.Section8.Milnor.fN]
  rw [RingHom.map_add, RingHom.map_pow, RingHom.map_pow,
    RingHom.map_add, RingHom.map_pow, RingHom.map_pow]

/-- On the tube, `𝒮_h = 𝒮_h([𝒳])` is Section 2's `milnorOp` of the polynomial `h` on `𝒳` regarded over
`𝕊 = ℂ((t))`. -/
theorem milnorOpC_tubeC {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (h : MvPolynomial (Fin n) ℂ) :
    milnorOpC (tubeC F) (polyMapC (tubeC F) h) =
      milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
        (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F) h) := by
  unfold milnorOpC milnorOp VolObj Vol vfClass
  congr 2

/-- On the tube, `𝒮_{g^N + f^M}` is Section 2's `milnorOp` of the polynomial `g^N + f^M` on `𝒳`, the
motivic Milnor fiber of `g^N + f^M` at the origin. -/
theorem milnorSumPow_tubeC {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (g f : MvPolynomial (Fin n) ℂ) (N M : ℕ) :
    milnorSumPow (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M =
      milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
        (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
          (g ^ N + f ^ M)) := by
  rw [milnorSumPow_polyMapC, milnorOpC_tubeC]

/-! ## The Main Theorem -/

private theorem constantOffWalls_mono {X : Type*} {W W' : Finset ℚ} (hsub : W ⊆ W')
    {F : ℚ → X} (hF : ConstantOffWalls W F) : ConstantOffWalls W' F :=
  fun s s' hs hs' hsW' hs'W' hside =>
    hF s s' hs hs' (fun h => hsW' (hsub h)) (fun h => hs'W' (hsub h))
      (fun w hw => hside w (hsub hw))

/-- The set `W = W_sl ∪ W_ex` of (5.6), for a set `W_sl` of Proposition 5.1 and a set `E` of pairs
in `ℚ⁺ × ℂ^×`, is again a set of walls of Proposition 5.1: it consists of positive rationals, and
`A_g`, `A_f` are constant off it. -/
theorem isSliceWallSet_wallsAll
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    {Wsl : Finset ℚ} {E : Finset (ℚ × ℂ)}
    (hWsl : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) Wsl)
    (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) :
    IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) (wallsAll Wsl E) := by
  refine ⟨?_, constantOffWalls_mono Finset.subset_union_left hWsl.2.1,
    constantOffWalls_mono Finset.subset_union_left hWsl.2.2⟩
  intro w hw
  rcases Finset.mem_union.mp hw with hwsl | hwex
  · exact hWsl.1 w hwsl
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hwex
    exact (hE e he).1

/-- **Main Theorem (a)**, equation (1.1). For complex polynomials `g`, `f` on `X = V(F)` with
`g(0) = 0`, positive integers `N`, `M`, `q = N/M` and `d = gcd(N, M)`, on the tube `𝒳`:
`𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M}) + ∑_{w > q} R_N J_g(w)
  − ∑_{w ≥ q} R_M J_f(w) + K_q(d)`. -/
theorem main_theorem_a {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ)
    (hg : MvPolynomial.constantCoeff g = 0) (N M : ℕ+) :
    milnorSumPow (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M =
      milnorOpZero (tubeC F) (powMap (polyMapC (tubeC F) g) N) (polyMapC (tubeC F) f) +
            milnorOpC (tubeC F) (powMap (polyMapC (tubeC F) f) M) -
            psiConv WeightSeq.oneOne le_rfl
              (angularInputB (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M) +
          ∑ᶠ (w : ℚ) (_ : (N : ℚ) / M < w),
            Rm N (jumpG (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
              (mapCToS0 (polyMapC (tubeC F) f)) w) -
        ∑ᶠ (w : ℚ) (_ : (N : ℚ) / M ≤ w),
          Rm M (jumpF (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
            (mapCToS0 (polyMapC (tubeC F) f)) w) +
        contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) ((N : ℚ) / M)
          (Nat.gcd N M) := by
  let gX := polyMapC (tubeC F) g
  let fX := polyMapC (tubeC F) f
  obtain ⟨W, hW⟩ := proposition_5_1_a (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX)
  have hq0 : (0 : ℚ) < (N : ℚ) / M := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hG : (∑ᶠ (w : ℚ) (_ : (N : ℚ) / M < w),
        Rm N (jumpG (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX) w)) =
      ∑ w ∈ W.filter (fun w => (N : ℚ) / M < w),
        Rm N (jumpG (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX) w) := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro w hne
    rw [Finset.mem_filter]
    refine ⟨fun hlt => ⟨?_, hlt⟩, fun h => h.2⟩
    by_contra hwW
    apply hne
    rw [jumpG_eq_zero_of_not_mem (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX) hW
      (hq0.trans hlt) hwW, map_zero]
  have hF : (∑ᶠ (w : ℚ) (_ : (N : ℚ) / M ≤ w),
        Rm M (jumpF (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX) w)) =
      ∑ w ∈ W.filter (fun w => (N : ℚ) / M ≤ w),
        Rm M (jumpF (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX) w) := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro w hne
    rw [Finset.mem_filter]
    refine ⟨fun hle => ⟨?_, hle⟩, fun h => h.2⟩
    by_contra hwW
    apply hne
    rw [jumpF_eq_zero_of_not_mem (setCToS0 (tubeC F)) (mapCToS0 gX) (mapCToS0 fX) hW
      (lt_of_lt_of_le hq0 hle) hwW, map_zero]
  change milnorSumPow (tubeC F) gX fX N M = _
  rw [hG, hF]
  exact theorem_8_1_a (tubeC F) gX fX (polyMapC_value_pos F g hg) N M hW

/-- **Main Theorem (b).** The jumps `J_g(w)`, `J_f(w)` vanish for all but finitely many `w ∈ ℚ⁺`. -/
theorem main_theorem_b {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ) :
    {w : ℚ | 0 < w ∧ jumpG (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) w ≠ 0}.Finite ∧
      {w : ℚ | 0 < w ∧ jumpF (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) w ≠ 0}.Finite := by
  obtain ⟨W, hW⟩ := proposition_5_1_a (setCToS0 (tubeC F))
    (mapCToS0 (polyMapC (tubeC F) g)) (mapCToS0 (polyMapC (tubeC F) f))
  obtain ⟨hG, hF⟩ := theorem_8_1_b (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) hW
  exact ⟨W.finite_toSet.subset hG, W.finite_toSet.subset hF⟩

/-- **Main Theorem (c).** Let `W_sl` be a set of walls of Proposition 5.1 and `E = E(g, f)` a set of
Proposition 5.3: a finite set of pairs in `ℚ⁺ × ℂ^×` off whose sets `Ω_{q,c}` the pair `(g, f)` admits
a uniform exact presentation. Such data exist, and for the finite set
`W = W_sl ∪ W_ex ⊆ ℚ⁺`, `W_ex = pr₁ E`, of (5.6): `W` contains the walls of `A_g` and `A_f` (it is
again a set of walls of Proposition 5.1), and `K_q(d) = 0` for all `d` whenever `q ∉ W`. -/
theorem main_theorem_c {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ)
    (hg : MvPolynomial.constantCoeff g = 0) :
    ∃ (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)),
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) Wsl ∧
      (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      AdmitsUniformExactPresentation (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
        (omegaOffEDef E) ∧
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) (wallsAll Wsl E) ∧
      ∀ q : ℚ, 0 < q → q ∉ wallsAll Wsl E → ∀ d : ℕ+,
        contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) q d = 0 := by
  obtain ⟨Wsl, E, hWsl, hE, hEP⟩ :=
    wallData_exists (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
  refine ⟨Wsl, E, hWsl, hE, hEP, isSliceWallSet_wallsAll _ _ _ hWsl hE, ?_⟩
  intro q hq hqW d
  have hqEx : q ∉ wallsEx E := fun h => hqW (Finset.mem_union_right _ h)
  exact corollary_7_7_c (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
    hE hEP (polyMapC_value_pos F g hg) q hq hqEx d

/-- **Main Theorem (d).** For data `W_sl`, `E` and `W = W_sl ∪ W_ex` of (5.6) as in (c): if
`q = N/M` is larger than every element of `W`, then all corrections vanish, and (1.1) reads
`𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M})`. (That this is the local Thom–Sebastiani
formula of Fichou–Yin, Theorem 5.37, for `ℓ = 2`, is shown in Section 10.) -/
theorem main_theorem_d {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ)
    (hg : MvPolynomial.constantCoeff g = 0) :
    ∃ (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)),
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) Wsl ∧
      (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      AdmitsUniformExactPresentation (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f)
        (omegaOffEDef E) ∧
      IsSliceWallSet (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
        (mapCToS0 (polyMapC (tubeC F) f)) (wallsAll Wsl E) ∧
      (∀ q : ℚ, 0 < q → q ∉ wallsAll Wsl E → ∀ d : ℕ+,
        contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) q d = 0) ∧
      ∀ N M : ℕ+, (∀ w ∈ wallsAll Wsl E, w < (N : ℚ) / M) →
        (∑ᶠ (w : ℚ) (_ : (N : ℚ) / M < w),
              Rm N (jumpG (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
                (mapCToS0 (polyMapC (tubeC F) f)) w) = 0 ∧
          ∑ᶠ (w : ℚ) (_ : (N : ℚ) / M ≤ w),
              Rm M (jumpF (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
                (mapCToS0 (polyMapC (tubeC F) f)) w) = 0 ∧
          contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) ((N : ℚ) / M)
            (Nat.gcd N M) = 0) ∧
        milnorSumPow (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M =
          milnorOpZero (tubeC F) (powMap (polyMapC (tubeC F) g) N) (polyMapC (tubeC F) f) +
              milnorOpC (tubeC F) (powMap (polyMapC (tubeC F) f) M) -
            psiConv WeightSeq.oneOne le_rfl
              (angularInputB (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M) := by
  obtain ⟨Wsl, E, hWsl, hE, hEP, hW, hK⟩ := main_theorem_c F g f hg
  refine ⟨Wsl, E, hWsl, hE, hEP, hW, hK, fun N M hgt => ?_⟩
  have hq0 : (0 : ℚ) < (N : ℚ) / M := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hG : (∑ᶠ (w : ℚ) (_ : (N : ℚ) / M < w),
        Rm N (jumpG (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
          (mapCToS0 (polyMapC (tubeC F) f)) w)) = 0 := by
    rw [finsum_cond_eq_sum_of_cond_iff (t := ∅)]
    · exact Finset.sum_empty
    · intro w hne
      refine ⟨fun hlt => ?_, fun h => (Finset.notMem_empty w h).elim⟩
      have hwW : w ∉ wallsAll Wsl E := fun hmem => lt_irrefl w ((hgt w hmem).trans hlt)
      exact (hne (by
        rw [jumpG_eq_zero_of_not_mem (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
          (mapCToS0 (polyMapC (tubeC F) f)) hW (hq0.trans hlt) hwW, map_zero])).elim
  have hF : (∑ᶠ (w : ℚ) (_ : (N : ℚ) / M ≤ w),
        Rm M (jumpF (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
          (mapCToS0 (polyMapC (tubeC F) f)) w)) = 0 := by
    rw [finsum_cond_eq_sum_of_cond_iff (t := ∅)]
    · exact Finset.sum_empty
    · intro w hne
      refine ⟨fun hle => ?_, fun h => (Finset.notMem_empty w h).elim⟩
      have hwW : w ∉ wallsAll Wsl E := fun hmem => not_le_of_gt (hgt w hmem) hle
      exact (hne (by
        rw [jumpF_eq_zero_of_not_mem (setCToS0 (tubeC F)) (mapCToS0 (polyMapC (tubeC F) g))
          (mapCToS0 (polyMapC (tubeC F) f)) hW (lt_of_lt_of_le hq0 hle) hwW, map_zero])).elim
  have hqW : (N : ℚ) / M ∉ wallsAll Wsl E := fun hmem => lt_irrefl _ (hgt _ hmem)
  let d : ℕ+ := ⟨Nat.gcd N M, Nat.gcd_pos_of_pos_left _ N.pos⟩
  have hK0 : contactTerm (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) ((N : ℚ) / M)
      (Nat.gcd N M) = 0 := hK ((N : ℚ) / M) hq0 hqW d
  refine ⟨⟨hG, hF, hK0⟩, ?_⟩
  have ha := main_theorem_a F g f hg N M
  simp only [hG, hF, hK0, add_zero, sub_zero] at ha
  exact ha

/-! ## When `h` vanishes identically near `o` -/

/-- If `h(x) = 0` for every `x ∈ A`, then `𝒮_h = 0`: the Milnor fiber `{x ∈ A : rv(h(x)) = rv(t)}`
is empty. -/
theorem milnorOpC_eq_zero_of_forall_eq_zero
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (hh : ∀ x : A, (h x).val 0 = 0) :
    milnorOpC A h = 0 := by
  unfold milnorOpC milnorOp VolObj
  have hempty : (milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h))).carrier = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, rfl, hrv⟩
    have hval := milnorSlice_value (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h)) a ⟨a, rfl, hrv⟩
    have h0 : (vfMapToS (mapCToS0 h) a).val 0 = 0 := hh ⟨a.val, a.property⟩
    rw [h0, map_zero, ← Values.infinity_eq_zero,
      DiamondIntegral.Section8.Milnor.value_tN ambient] at hval
    exact tVal.property hval.symm
  have hcls :
      vfClass (vfSetObject (milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h)))) = 0 :=
    DiamondIntegral.Section5.nativeVFClass_of_empty (G := S_context)
      (vfSetObject (milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h)))) hempty
  rw [hcls, map_zero]

/-- Let `h` be a complex polynomial that vanishes identically near the origin of `X = V(F)`: there
are a polynomial `P` with `P(0) ≠ 0` and `e ∈ ℕ` such that `(P h)^e` lies in the ideal generated by
`F_1, …, F_k` (equivalently, `h` vanishes on the neighborhood `X ∩ {P ≠ 0}` of `o`, or `h` is
nilpotent in the local ring of `X` at `o`). Then `h = 0` on the tube `𝒳`: there `P(x)` is a unit,
since `P(x) − P(0)` has positive valuation and `P(0) ∈ ℂ^×`. -/
theorem polyMapC_tubeC_eq_zero_of_vanishing {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (h : MvPolynomial (Fin n) ℂ)
    (hvan : ∃ (P : MvPolynomial (Fin n) ℂ) (e : ℕ), MvPolynomial.constantCoeff P ≠ 0 ∧
      (P * h) ^ e ∈ Ideal.span (Set.range F))
    (x : tubeC F) : (polyMapC (tubeC F) h x).val 0 = 0 := by
  obtain ⟨P, e, hP0, hmem⟩ := hvan
  let φ : MvPolynomial (Fin n) ℂ →+* VFU :=
    (MvPolynomial.eval x.val.1).comp
      (MvPolynomial.map (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e))
  have hle : Ideal.span (Set.range F) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact x.property.2 j
  have hpow : (φ P * φ h) ^ e = 0 := by
    simpa [φ, map_pow, map_mul] using hle hmem
  have hPne : φ P ≠ 0 := by
    intro hP
    let c : ℂ := MvPolynomial.constantCoeff P
    let Q : MvPolynomial (Fin n) ℂ := P - MvPolynomial.C c
    have hQ0 : MvPolynomial.constantCoeff Q = 0 := by
      simp [Q, c]
    have hQpos : 1 < Values.vfValueHom (φ Q) :=
      DiamondIntegral.Section8.Milnor.poly_maximal ambient Q hQ0 x.property.1
    have hQeq :
        φ Q = -DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c := by
      change φ (P - MvPolynomial.C c) = _
      rw [map_sub, hP, zero_sub]
      simp [φ, MvPolynomial.map_C, MvPolynomial.eval_C]
    rw [hQeq, SpecialTransformations.Section9.vfValue_neg,
      DiamondIntegral.Section8.Milnor.complex_value ambient c hP0] at hQpos
    exact lt_irrefl _ hQpos
  rcases mul_eq_zero.mp (eq_zero_of_pow_eq_zero hpow) with hP | hh
  · exact (hPne hP).elim
  · exact hh

/-- **If `h` vanishes identically near `o`, then `𝒮_h = 0`** (the paragraph after Theorem 8.1). For a
complex polynomial `h` that vanishes identically near the origin of `X = V(F)` (in the sense of
`polyMapC_tubeC_eq_zero_of_vanishing`), `𝒮_h([𝒳]) = 0`, both as `milnorOpC` over `ℂ` and as
Section 2's `milnorOp` of the polynomial `h` on `𝒳`. -/
theorem milnorOp_tubeC_eq_zero_of_vanishing {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (h : MvPolynomial (Fin n) ℂ)
    (hvan : ∃ (P : MvPolynomial (Fin n) ℂ) (e : ℕ), MvPolynomial.constantCoeff P ≠ 0 ∧
      (P * h) ^ e ∈ Ideal.span (Set.range F)) :
    milnorOpC (tubeC F) (polyMapC (tubeC F) h) = 0 ∧
      milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
        (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) F)
          h) = 0 := by
  have h1 : milnorOpC (tubeC F) (polyMapC (tubeC F) h) = 0 :=
    milnorOpC_eq_zero_of_forall_eq_zero (tubeC F) (polyMapC (tubeC F) h)
      (polyMapC_tubeC_eq_zero_of_vanishing F h hvan)
  exact ⟨h1, (milnorOpC_tubeC F h).symm.trans h1⟩

/-- In particular, if `h = g^N + f^M` vanishes identically near `o`, then the left side
`𝒮_{g^N + f^M}` of (1.1) is `0`. -/
theorem milnorSumPow_tubeC_eq_zero_of_vanishing {k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ)
    (g f : MvPolynomial (Fin n) ℂ) (N M : ℕ)
    (hvan : ∃ (P : MvPolynomial (Fin n) ℂ) (e : ℕ), MvPolynomial.constantCoeff P ≠ 0 ∧
      (P * (g ^ N + f ^ M)) ^ e ∈ Ideal.span (Set.range F)) :
    milnorSumPow (tubeC F) (polyMapC (tubeC F) g) (polyMapC (tubeC F) f) N M = 0 := by
  rw [milnorSumPow_polyMapC]
  exact (milnorOp_tubeC_eq_zero_of_vanishing F (g ^ N + f ^ M) hvan).1

end AllExponent.Section8
