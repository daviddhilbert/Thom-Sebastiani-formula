import AllExponentSection2
import AllExponentSection3

/-! # Section 4: common definitions

* `cVF c`: a complex number `c` as an element of `VF(𝕌)`; `rvScalarT c = rv(c t) = c rv(t)`.
* `toS`: a set or map definable over `𝕊₀ = ℂ ∪ ℚ`, regarded over `𝕊 = ℂ((t))`
  (`mixedToS`, `vfMapToS`).
* `scalarSlice D h c = {x ∈ D : rv(h(x)) = c rv(t)}`; for `c = 1` this is the Milnor slice of
  Section 2.3 (`scalarSlice_one`).
* `chiOf B I`: the bounded Euler characteristic `χ_b(I)` of a set `I ⊆ Γ^ℓ` definable over a small
  base `B` (and `0` for other sets); over `𝕊` it is `chi_b` (`chiOf_S`). The fibers of a set over
  `Γ`-parameters `s` are definable over the base with `s` adjoined (`fibreSet`, `withGamma`), so
  `s ↦ χ_b(φ⁻¹(s))` is `s ↦ chiOf (withGamma 𝕊 {s}) (fibreSet D φ s)`.
* `intChi B f`: the integral `∫_{Γ^m} f dχ_b` of a constructible function `f : Γ^m → ℤ` (a function
  with finitely many values and definable level sets over `B`).
* `ratHalfspace`, `IsRationalPolyhedralSet`: rational polyhedral sets, the Boolean combinations of
  rational closed half-spaces `{s : a · s ≤ q}` (`a ∈ ℤ^n`, `q ∈ ℚ`).
* `IsPiecewiseRationalAffine D φ`: `φ` is piecewise rational affine on `D` with finitely many
  rational polyhedral pieces. -/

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
open DiamondIntegral DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2
open AllExponent.Section3 (monomial RVU vrv residueTorus sharp C_base)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ## Complex scalars and `rv(t)` -/

/-- A complex number as an element of `VF(𝕌)`. -/
abbrev cVF (c : ℂ) : VFU := ambientComplexFieldHom ambient.e c

/-- `c rv(t) = rv(c t) ∈ RV`, for a complex number `c`. -/
abbrev rvScalarT (c : ℂ) : RV0U := Section2.rv 𝕌 (cVF c * tElem)

/-! ## From `𝕊₀` to `𝕊` -/

/-- A set definable over `𝕊₀`, regarded over `𝕊` (same carrier). -/
abbrev mixedToS {n r : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n r)) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n r) :=
  sortedTransferMixedDomain definable_S_of_S0 A

/-- The graph of a map definable over `𝕊₀` into `VF^e` is definable over `𝕊`. -/
theorem vfMapToS_graph_definable {n r e : ℕ}
    {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n r)}
    (H : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e))) :
    GammaGroundDefinable ambient.hc S_base
      ((rawMixedSpace (M := 𝕌) n r).prod (rawVFSpace (M := 𝕌) e))
      {z | ∃ a : mixedToS A, a.val = z.1 ∧ (H ⟨a.val, a.property⟩).val = z.2} := by
  let P := (rawMixedSpace (M := 𝕌) n r).prod (rawVFSpace (M := 𝕌) e)
  let G : Set P.Carrier := {z | ∃ a : A, a.val = z.1 ∧ (H a).val = z.2}
  change GammaGroundDefinable ambient.hc S_base P G
  let coords : ((Fin n ⊕ Fin r) ⊕ Fin e) ≃ Fin ((n + r) + e) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin e))).trans finSumFinEquiv
  let sorts : ((Fin n ⊕ Fin r) ⊕ Fin e) → SortTag :=
    Sum.elim (Sum.elim (fun _ => .vf) (fun _ => .rv)) (fun _ => .vf)
  let codes : Set (Fin ((n + r) + e) → 𝕌) := {w | w ∘ coords ∈ P.preimage G}
  have hcodes (B : Base (M := 𝕌)) := gammaGroundRawDefinable_iff_sortedBase (hc := ambient.hc)
    (ground := B) (A := codes) (sn := sorts ∘ coords.symm) (by
      rintro w ⟨⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩, _⟩ i
      obtain ⟨j, rfl⟩ := coords.surjective i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases j with (j | j) | j
      · change iVF ((((w ∘ coords) ∘ Sum.inl) ∘ Sum.inl) j)
        rw [← congrFun hx j]
        exact (x j).property
      · change iRV ((((w ∘ coords) ∘ Sum.inl) ∘ Sum.inr) j)
        rw [← congrFun hy j]
        exact (y j).property
      · change iVF (((w ∘ coords) ∘ Sum.inr) j)
        rw [← congrFun hz j]
        exact (z j).property)
  have hS0 : GammaGroundRawDefinable ambient.hc S0_base codes :=
    H.graph_definable.on_real_codes.preimage_comp coords
  have hS : GammaGroundRawDefinable ambient.hc S_base codes :=
    (hcodes S_base).mpr (definable_S_of_S0 _ _ ((hcodes S0_base).mp hS0))
  apply GammaGroundDefinable.of_real_codes
  apply (hS.preimage_comp coords.symm).congr
  intro w
  change (w ∘ coords.symm) ∘ coords ∈ P.preimage G ↔ w ∈ P.preimage G
  rw [show (w ∘ coords.symm) ∘ coords = w from
    funext fun i => congrArg w (coords.symm_apply_apply i)]

/-- A map `A → VF^e` definable over `𝕊₀`, regarded over `𝕊`. -/
def vfMapToS {n r e : ℕ} {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n r)}
    (H : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e))) :
    GammaGroundMap (mixedToS A) (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) e)) where
  toFun a := ⟨(H ⟨a.val, a.property⟩).val, Set.mem_univ _⟩
  graph_definable := vfMapToS_graph_definable H

/-! ## Scalar Milnor slices -/

/-- The set `{x ∈ D : rv(h(x)) = c rv(t)}` is definable over `𝕊`. -/
theorem scalarSlice_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) :
    GammaGroundDefinable ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ Section2.rv 𝕌 ((h a).val 0) = rvScalarT c} := by
  have hc : (cVF c).val ∈ S_base.real :=
    Remark815.CC_sub_real ambient (Remark815.CC_complex ambient c)
  have hct : (cVF c * tElem).val ∈ S_base.real :=
    ambient.G.real.fun_mem Fn.vfMul ![(cVF c).val, tElem.val] (by
      intro i
      fin_cases i
      · exact hc
      · exact Milnor.tN_mem ambient)
  have hrv : (rvScalarT c).val ∈ S_base.real :=
    ambient.G.real.fun_mem Fn.rvMap ![(cVF c * tElem).val] (by
      intro i
      fin_cases i
      exact hct)
  have hconst : S_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (rvScalarT c).val) :=
    LRV.definableFun_const _ hrv
  have hR := (Remark815.rv_coord_definableFun ambient S_base.real (0 : Fin 1)).ofPred_eq hconst
  refine h.definable_preimage (T := {y : Fin 1 → VFU | Section2.rv 𝕌 (y 0) = rvScalarT c}) ?_
  apply GammaGroundDefinable.of_real
  let P := rawVFSpace (M := 𝕌) 1
  change S_base.real.Definable LRV (P.preimage {y | Section2.rv 𝕌 (y 0) = rvScalarT c})
  convert (P.definable_domain S_base.real).inter hR using 1
  ext z
  have hdecode (hz : z ∈ P.domain) :
      Section2.rv 𝕌 (P.decode ⟨z, hz⟩ 0) = rvScalarT c ↔
        iRv (z (0 : Fin 1)) = (rvScalarT c).val := by
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z := Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    rw [Subtype.ext_iff]
    change iRv (vfValues (P.decode ⟨z, hz⟩) 0) = (rvScalarT c).val ↔ _
    rw [hcode]
  exact ⟨fun ⟨hz, he⟩ => ⟨hz, (hdecode hz).mp he⟩,
    fun ⟨hz, he⟩ => ⟨hz, (hdecode hz).mpr he⟩⟩

/-- `{x ∈ D : rv(h(x)) = c rv(t)}`, for a complex number `c`. -/
def scalarSlice {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : D, a.val = x ∧ Section2.rv 𝕌 ((h a).val 0) = rvScalarT c}
  definable := scalarSlice_definable D h c

/-- For `c = 1`, the scalar slice is the Milnor slice `{x ∈ D : rv(h(x)) = rv(t)}`. -/
theorem scalarSlice_one {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))) :
    (scalarSlice D h 1).carrier = (milnorSlice D h).carrier := by
  have hc : cVF 1 = 1 := (ambientComplexFieldHom ambient.e).map_one
  simp only [scalarSlice, milnorSlice, rvScalarT, hc, one_mul]

/-! ## The bounded Euler characteristic over small bases, fibers, constructible functions -/

/-- `χ_b(I)` for a set `I ⊆ Γ^ℓ` definable over a small base `B` (the cardinal bound is that of
the saturation of `𝕌`), and `0` for other sets. -/
def chiOf (B : Base (M := 𝕌)) {ℓ : ℕ} (I : Set (Fin ℓ → GammaU)) : ℤ :=
  if h : GammaOrderLogic.GammaDefinable B I ∧ Cardinal.mk B.real < ambient.G.κ ∧
      Cardinal.mk B.gamma < ambient.G.κ then
    GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le
      ambient.G.saturated B h.2.1 h.2.2 EulerKind.bounded ℓ (GammaIndicators.indicatorFamily B I h.1)
  else 0

/-- Over `𝕊`, `chiOf` is `chi_b`. -/
theorem chiOf_S {ℓ : ℕ} (I : Set (Fin ℓ → GammaU))
    (hI : GammaOrderLogic.GammaDefinable S_base I) :
    chiOf S_base I = chi_b S_context I hI := by
  unfold chiOf chi_b
  rw [dite_eq_left ⟨hI, ambient.G.small_real, ambient.G.small_gamma⟩]

/-- The fiber `φ⁻¹(s) = {x ∈ D : φ(x) = s}`. -/
def fibreSet {n m : ℕ} (D : Set (Fin n → GammaU)) (φ : (Fin n → GammaU) → (Fin m → GammaU))
    (s : Fin m → GammaU) : Set (Fin n → GammaU) :=
  {x | x ∈ D ∧ φ x = s}

/-- The integral `∫_{Γ^m} f dχ_b` of a constructible function `f : Γ^m → ℤ` over `B` (a function
with finitely many values whose level sets are definable over `B`), and `0` for other functions. -/
def intChi (B : Base (M := 𝕌)) {m : ℕ} (f : (Fin m → GammaU) → ℤ) : ℤ :=
  if h : GammaFamilyIntegration.IntegerFamilyDefinable B f ∧ Cardinal.mk B.real < ambient.G.κ ∧
      Cardinal.mk B.gamma < ambient.G.κ then
    GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le
      ambient.G.saturated B h.2.1 h.2.2 EulerKind.bounded m ⟨f, h.1⟩
  else 0

/-! ## Rational polyhedral sets and piecewise rational affine maps -/

/-- The rational closed half-space `{s ∈ Γ^n : a · s ≤ q}`, for `a ∈ ℤ^n` and `q ∈ ℚ` (in the
multiplicative notation of `Γ`, `a · s` is the monomial `∏ s_i^{a_i}`). -/
def ratHalfspace {n : ℕ} (a : Fin n → ℤ) (q : ℚ) : Set (Fin n → GammaU) :=
  {s | monomial s a ≤ ratVal q}

/-- A rational polyhedral set: a Boolean combination of finitely many rational closed
half-spaces. -/
def IsRationalPolyhedralSet {n : ℕ} (D : Set (Fin n → GammaU)) : Prop :=
  ∃ (N : ℕ) (a : Fin N → Fin n → ℤ) (q : Fin N → ℚ) (β : (Fin N → Bool) → Bool),
    D = {s | β (fun i => decide (s ∈ ratHalfspace (a i) (q i))) = true}

/-- `φ : D → Γ^m` is piecewise rational affine with finitely many pieces: `D` is covered by
finitely many rational polyhedral sets `P_j`, and on `D ∩ P_j`, `φ(s) = A_j s + c_j` with a
rational matrix `A_j` and a rational vector `c_j` (written through the embedding `ι` of `Γ` into
its divisible hull). -/
def IsPiecewiseRationalAffine {n m : ℕ} (D : Set (Fin n → GammaU))
    (φ : (Fin n → GammaU) → (Fin m → GammaU)) : Prop :=
  ∃ (N : ℕ) (P : Fin N → Set (Fin n → GammaU)) (A : Fin N → Matrix (Fin m) (Fin n) ℚ)
    (c : Fin N → Fin m → ℚ),
    (∀ j, IsRationalPolyhedralSet (P j)) ∧ D ⊆ ⋃ j, P j ∧
    ∀ j, ∀ s ∈ D ∩ P j, ∀ i, ι (φ s i) = ∑ l : Fin n, A j i l • ι (s l) + ι (ratVal (c j i))

end AllExponent.Section4
