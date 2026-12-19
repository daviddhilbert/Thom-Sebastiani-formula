import AllExponentSection2.Ground

/-! # Section 2.3: motivic Milnor fibers

For a definable set `D ⊆ VF^n` over `𝕊 = ℂ((t))` (in the paper, `D ⊆ 𝒳`) and a definable function
`h : D → VF`, the paper puts

  `𝒮_h([D]) = Vol({x ∈ D : rv(h(x)) = rv(t)}) ∈ K^μ̂ Var_ℂ`

(`milnorSlice`, `milnorOp`), and `Z_h = {x ∈ D : h(x) = 0}` (`zeroLocus`). For a complex polynomial
`f`, `polyMapOn D f` is `f` as a definable function on `D`.

* `milnorOp_affine_eq_milnorClass`: on the tube of `𝔸^d`, `𝒮_f` is diamond-integral's
  `milnorClass`, whose image in `K^μ̂ Var_ℂ[[𝔸]⁻¹]` is the motivic Milnor fiber of Denef and Loeser
  (Forey–Yin, Theorem 8.11 and Remark 8.14, `Closed.theorem_8_11`).
* `milnorOp_affine_eq_exact_fiber`, `milnorOp_variety_eq_exact_fiber`: `𝒮_f` is the motivic volume
  of the fiber `{x ∈ 𝒳 : f(x) = t}` (Forey–Yin, Remark 8.15).
* `milnorOp_affine_denefLoeser`: on `𝔸^d`, the zeta function with coefficients `[𝒳_m] [𝔸]^{-md}`
  has the limit `−𝒮_f`, so `𝒮_f` is the motivic Milnor fiber of Denef and Loeser.
* `milnorOp_smooth_hasLimit`: for a smooth affine `X` with an étale chart at the origin, the image
  of `𝒮_f` is `−lim_{T → ∞} Z_f(T)`, for the zeta function `Σ η h_m ∫[𝒳_f] T^m` of Forey–Yin, §8
  (diamond-integral identifies its coefficients with jet classes only under a stronger étale
  hypothesis, `Truncation.EtaleCoords`).
* `milnorSlice_value`: on the Milnor slice, `v(h(x)) = 1`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Hm DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.RationalSeries
open DiamondIntegral.Section8.Truncation (jetClass Linv z_coeff_change vfValue_eq_of_rv_eq)
open DiamondIntegral.Section8.Closed (ambient ValueGroup compatible base_nontrivial_value)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem vfValues_preimage_definable {m : ℕ} {S : Set 𝕌}
    (R : Set (Fin m → 𝕌)) (hR : S.Definable LRV R) :
    (rawVFSpace (M := 𝕌) m).Definable S {p | vfValues p ∈ R} := by
  let P := rawVFSpace (M := 𝕌) m
  change S.Definable LRV (P.preimage {p | vfValues p ∈ R})
  convert (P.definable_domain S).inter hR using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R at hzR
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z := Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact ⟨hz, hcode ▸ hzR⟩
  · rintro ⟨hz, hzR⟩
    refine ⟨hz, ?_⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z := Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact hcode.symm ▸ hzR

/-- The nonarchimedean Milnor fiber slice `{x ∈ D : rv(h(x)) = rv(t)}` for any `𝕊`-definable set
`D ⊆ VF^n` (typically `D ⊆ 𝒳`) and `𝕊`-definable function `h : D → VF`. -/
def milnorSlice {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : D, a.val = x ∧ Section2.rv 𝕌 ((h a).val 0) = Section2.rv 𝕌 tElem}
  definable := by
    have hc : S_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => iRv tElem.val) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
        (show S_base.real.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => ![tElem.val]) from by
          intro k
          fin_cases k
          exact LRV.definableFun_const _ (Milnor.tN_mem ambient))
    have hR : S_base.real.Definable LRV {z : Fin 1 → 𝕌 | iRv (z 0) = iRv tElem.val} := by
      convert (Remark815.rv_coord_definableFun ambient S_base.real (0 : Fin 1)).ofPred_eq hc using 1
    have hT : GammaGroundDefinable ambient.hc S_base (rawVFSpace (M := 𝕌) 1)
        {y : Fin 1 → VFType (M := 𝕌) | Section2.rv 𝕌 (y 0) = Section2.rv 𝕌 tElem} := by
      refine GammaGroundDefinable.of_real ?_
      convert vfValues_preimage_definable _ hR using 1
      ext y
      exact Subtype.ext_iff
    exact h.definable_preimage hT

/-- **The motivic Milnor fiber operator** `𝒮_h([D]) = Vol({x ∈ D : rv(h(x)) = rv(t)}) ∈ K^{μ̂} Var_ℂ`. -/
def milnorOp {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))) :
    KMuHatVar :=
  VolObj (vfSetObject (milnorSlice D h))

/-- On the Milnor slice, `rv(h(x)) = rv(t)` forces `v(h(x)) = v(t) = 1`. -/
theorem milnorSlice_value {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (a : D) (ha : a.val ∈ (milnorSlice D h).carrier) :
    Values.vfValueHom ((h a).val 0) = Values.vfValueHom tElem := by
  obtain ⟨a', h1, h2⟩ := ha
  have he : a' = a := Subtype.ext h1
  subst he
  exact vfValue_eq_of_rv_eq ambient h2

/-- The zero locus `Z_h = {x ∈ D : h(x) = 0}` inside `D`. -/
def zeroLocus {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : D, a.val = x ∧ (h a).val 0 = 0}
  definable := by
    have hR : S_base.real.Definable LRV {z : Fin 1 → 𝕌 | z 0 = (0 : VFType (M := 𝕌)).val} := by
      convert (Set.DefinableFun.proj LRV (A := S_base.real) (i := (0 : Fin 1))).ofPred_eq
        (LRV.definableFun_const (A := S_base.real) _ (Milnor.zero_mem ambient)) using 1
    have hT : GammaGroundDefinable ambient.hc S_base (rawVFSpace (M := 𝕌) 1)
        {y : Fin 1 → VFType (M := 𝕌) | y 0 = 0} := by
      refine GammaGroundDefinable.of_real ?_
      convert vfValues_preimage_definable _ hR using 1
      ext y
      exact Subtype.ext_iff
    exact h.definable_preimage hT

/-- Evaluation of a complex polynomial `f ∈ ℂ[x₁, …, x_n]` as an `𝕊`-definable map `D → VF`. -/
def polyMapOn {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (f : MvPolynomial (Fin n) ℂ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => MvPolynomial.eval a.val.1 (Milnor.fN ambient f), Set.mem_univ _⟩
  graph_definable := by
    let pMap : GammaGroundMap D
        (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0)) :=
      nativeVFPolynomialMap D (fun _ : Fin 1 => Milnor.fN ambient f)
        (fun _ c => Remark815.CC_sub_real ambient (Remark815.CC_coeff ambient f c))
    let fstMap : GammaGroundMap
        (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0))
        (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)) :=
      GammaGroundMap.ofGlobal _ _
        (universalProductFst (rawVFSpace (M := 𝕌) 1) (rawRVSpace (M := 𝕌) 0) S_base.real)
        (fun _ => Set.mem_univ _)
    exact (fstMap.comp pMap).graph_definable

/-- Compatibility with `milnorClass` and Remark 8.14 on `𝔸^d`: for any `f ∈ ℂ[x₁, …, x_d]`,
`𝒮_f([𝔪^d])` equals Forey–Yin's `milnorClass` (whose image in `K^{μ̂} Var_ℂ[[𝔸]⁻¹]` is the
Denef–Loeser motivic Milnor fiber by `Closed.theorem_8_11`). -/
theorem milnorOp_affine_eq_milnorClass {d : ℕ} (f : MvPolynomial (Fin d) ℂ) :
    milnorOp (affineTube S_base d) (polyMapOn (affineTube S_base d) f) =
      milnorClass ambient ValueGroup compatible base_nontrivial_value f := by
  rw [Closed.remark_8_14 f]
  unfold milnorOp VolObj Vol vfClass
  congr 2
  apply nativePositiveVFClass_bijection
  apply GammaGroundBijection.ofCarrierEq
  ext p
  change (∃ a : affineTube S_base d, a.val = p ∧
    Section2.rv 𝕌 (MvPolynomial.eval a.val.1 (Milnor.fN ambient f)) = Section2.rv 𝕌 tElem) ↔
    p ∈ Milnor.milnorSet ambient f
  constructor
  · rintro ⟨a, rfl, hrv⟩
    exact ⟨a.property, hrv⟩
  · rintro ⟨hm, hrv⟩
    exact ⟨⟨p, hm⟩, rfl, hrv⟩

/-- Compatibility with Remark 8.15 on `𝔸^d`: `𝒮_f([𝔪^d]) = Vol({x ∈ 𝔪^d : f(x) = t})`. -/
theorem milnorOp_affine_eq_exact_fiber {d : ℕ} (f : MvPolynomial (Fin d) ℂ) :
    milnorOp (affineTube S_base d) (polyMapOn (affineTube S_base d) f) =
      VolObj (Remark815.XtObj ambient Remark815.g0 f) :=
  (milnorOp_affine_eq_milnorClass f).trans (Closed.remark_8_15 f)

/-- **The motivic Milnor fiber of Denef and Loeser** on `𝔸^d`, `d ≥ 1` (Forey–Yin, Theorem 8.11
and Lemma 8.6): the coefficients of the motivic zeta function are `[𝒳_m] [𝔸]^{-md}`, with `𝒳_m` the
jet variety and its `μ_m`-action, and the zeta function has the limit `−𝒮_f` as `T → ∞`. -/
theorem milnorOp_affine_denefLoeser {k : ℕ} (f : MvPolynomial (Fin (k + 1)) ℂ) :
    (∀ m : ℕ+, PowerSeries.coeff (m : ℕ)
        (milnorZeta ambient ValueGroup compatible base_nontrivial_value f) =
        algebraMap _ Rloc (jetClass f m) * Linv ((m : ℕ) * (k + 1))) ∧
      HasLimit Lunit (milnorZeta ambient ValueGroup compatible base_nontrivial_value f)
        (-(algebraMap EquivariantVariety.ModifiedRing Rloc
          (milnorOp (affineTube S_base (k + 1)) (polyMapOn (affineTube S_base (k + 1)) f)))) := by
  refine ⟨fun m => z_coeff_change ambient ValueGroup compatible base_nontrivial_value f m, ?_⟩
  rw [milnorOp_affine_eq_milnorClass]
  exact Closed.theorem_8_11 f

/-- Compatibility with Remark 8.15 on any affine variety `X = V(F) ⊆ 𝔸^n` (`𝒳 = X(𝔪)`):
`𝒮_f([𝒳]) = Vol({x ∈ X(𝔪) : f(x) = t})`. -/
theorem milnorOp_variety_eq_exact_fiber {n k : ℕ}
    (F : Fin k → MvPolynomial (Fin n) ℂ) (f : MvPolynomial (Fin n) ℂ) :
    milnorOp (varietyTube S_base (Remark815.CC_sub_real ambient) F)
        (polyMapOn (varietyTube S_base (Remark815.CC_sub_real ambient) F) f) =
      VolObj (Remark815.XtObj ambient F f) := by
  have hbij : gammaGroundVFSemiringClass
      (vfSetObject (milnorSlice (varietyTube S_base (Remark815.CC_sub_real ambient) F)
        (polyMapOn (varietyTube S_base (Remark815.CC_sub_real ambient) F) f))) =
      gammaGroundVFSemiringClass (Remark815.XfObj ambient F f) := by
    apply nativePositiveVFClass_bijection
    apply GammaGroundBijection.ofCarrierEq
    ext p
    change (∃ a : varietyTube S_base (Remark815.CC_sub_real ambient) F, a.val = p ∧
      Section2.rv 𝕌 (MvPolynomial.eval a.val.1 (Milnor.fN ambient f)) = Section2.rv 𝕌 tElem) ↔
      p ∈ Milnor.sourceSet ambient F f
    constructor
    · rintro ⟨a, rfl, hrv⟩
      exact ⟨a.property, hrv⟩
    · rintro ⟨hF, hrv⟩
      exact ⟨⟨p, hF⟩, rfl, hrv⟩
  unfold milnorOp VolObj Vol vfClass
  rw [hbij]
  exact Remark815.remark_8_15 ambient F f

/-- Compatibility with Denef–Loeser's motivic Milnor fiber for a smooth affine variety `X = V(F)`
at `o = 0` equipped with an étale chart `q : X → 𝔸^{e+1}` (`Milnor.EtaleChart`): the image of
`𝒮_f([𝒳])` in `K^{μ̂} Var_ℂ[[𝔸]⁻¹]` is `−lim_{T → ∞} Z_f(T)`. -/
theorem milnorOp_smooth_hasLimit {n k e : ℕ}
    (F : Fin k → MvPolynomial (Fin n) ℂ) (f : MvPolynomial (Fin n) ℂ)
    (q : Fin (e + 1) → MvPolynomial (Fin n) ℂ) (hq : Milnor.EtaleChart ambient F q) :
    RationalSeries.HasLimit Lunit
      (zetaQ ambient (milnorIntegralX ambient f ValueGroup compatible base_nontrivial_value hq))
      (-(algebraMap KMuHatVar Rloc
        (milnorOp (varietyTube S_base (Remark815.CC_sub_real ambient) F)
          (polyMapOn (varietyTube S_base (Remark815.CC_sub_real ambient) F) f)))) := by
  rw [milnorOp_variety_eq_exact_fiber F f]
  exact Remark815.remark_8_15_milnor_smooth ambient F f
    ValueGroup compatible base_nontrivial_value hq

end AllExponent.Section2
