import AllExponentSection9

/-! # Section 10: the objects of Fichou and Yin used in the comparison

Section 10 compares the formulas of Sections 8 and 9 with Theorem 5.37 of Fichou and Yin [FY]. It
uses, without restating them, the notation `𝒳^♯_{h,γ}` of [FY, Notation 5.29], the two conditions
of [FY, Definition 5.23] and the angular integral `∫^ac_ϑ` of [FY, Remark 5.27]. They are stated
here over the base `𝕊₀ = ℂ ∪ ℚ` of [FY, §5], in the language of Section 2 (`labelSpace ϑ`,
`LabelledRVObject`, `KLabelledRVModP`), without a cross-section of the valuation.

* `xSharp D h γ`: the scalar case of **[FY, Notation 5.29]** (one function `h : D → VF` and
  `γ ∈ ℚ`), `𝒳^♯_{h,γ} = h⁻¹(γ^♯♯) = {x ∈ D : v(h(x)) = γ}`.
* A definable map `h = h₁ ⊕ h* : S → ϑ₁^♯♯ × (1/λ)^♯♯` is a leading-term map
  `L : LeadingTermMap S (labelSpace ϑ)` of Section 4: `h` is definable over `𝕊₀` and its leading
  terms lie in `ϑ₁^♯ × (1/λ)^♯`. Here `S ⊆ VF^n`. `fyFibres L` is the family of the fibers `h⁻¹(a)`,
  `a ∈ VF²`, as its total space `{(a, x) : x ∈ S, h(x) = a}`.
* **[FY, Definition 5.23]**, for such an `h` and a weight sequence `ϑ`:
  * `FYSaturated L`, the first condition: for `r ∈ ϑ₁^♯ × (1/λ)^♯`, if `h(S)` meets `r^♯`, then
    `r^♯ ⊆ h(S)`;
  * `FYFibrePresentation L`, a sufficient strengthening of the second condition (its uniform form,
    not its literal form). The second condition says that the integral of the fiber `h⁻¹(a)` is the
    class of an object `U_r` of `RV[*]` that only depends on `r = rv(a)`. As in the proof of
    Proposition 10.1 and in [FY, Remark 5.27], which forms the union `⋃_r U_r × r`, the objects are
    taken uniformly in `a`: finitely many families `U_{ν,a}` of objects of `RV[*]` and families of
    bijections `h⁻¹(a) → ⨆_ν 𝕃 U_{ν,a}`, all definable over `𝕊₀` with the parameter `a`, such that
    `U_{ν,a}` only depends on `rv(a)` (compare Definition 5.2). The integral of `h⁻¹(a)` is then the
    class of `⨆_ν U_{ν,a}`;
  * `FYConditions L`: both conditions.
* **[FY, Remark 5.27]**: for such a presentation, `FYFibrePresentation.obj` is the object
  `U_ν = ⋃_r U_{ν,r} × r` of `RV^ac_ϑ[*]`, with the designated map of `U_{ν,r}` (the factor `r` is a
  bookkeeping device of degree `0`) and with the coordinate projection to `r` as its labels
  `ac₁ ⊕ ac*`; `FYFibrePresentation.fyClass` is `∑_ν [U_ν] ∈ K RV^ac_ϑ[*] / (P − 1)`, and
  `fyIntAc L = ∫^ac_ϑ[h]` is this class for one chosen uniform presentation (and `0` if the
  conditions fail). [FY, Remark 5.27] asserts that the class does not depend on the choice; here
  independence of the choice is proved for the convolutions `Ψ̇_ϑ`, `Ψ̈_ϑ` only (`psi_fyClass`). -/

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

/-! ## [FY, Notation 5.29] -/

/-- **[FY, Notation 5.29]**, the scalar case: `𝒳^♯_{h,γ} = h⁻¹(γ^♯♯) = {x ∈ D : v(h(x)) = γ}`, for
`D ⊆ VF^n`, one function `h : D → VF` definable over `𝕊₀` and one rational value `γ`. -/
def xSharp {n : ℕ} (D : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (γ : ℚ) : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : D, a.val = x ∧ Values.vfValueHom ((h a).val 0) = (ratVal γ).val}
  definable := by
    apply (valueRestrict_definable D h (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ)).congr
    intro x
    constructor
    · rintro ⟨a, rfl, s, hs, he⟩
      have hs0 : s 0 = ratVal γ := hs
      refine ⟨a, rfl, ?_⟩
      rw [← he, hs0]
    · rintro ⟨a, rfl, he⟩
      exact ⟨a, rfl, fun _ => ratVal γ, rfl, he.symm⟩

theorem xSharp_subset {n : ℕ} (D : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (γ : ℚ) : (xSharp D h γ).carrier ⊆ D.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-! ## The fibers of a map `h : S → ϑ₁^♯♯ × (1/λ)^♯♯` -/

/-- The empty tuple of labels `X → RV₀^0`, over `𝕊₀`. -/
def noLabelsS0 {Q : SpecialTransformations.DefinableGeometry.Space LRV 𝕌}
    (X : GammaGroundDefSet ambient.hc S0_base Q) :
    GammaGroundMap X (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) 0)) where
  toFun _ := ⟨Fin.elim0, Set.mem_univ _⟩
  graph_definable := by
    let R := GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) 0)
    apply (X.prod R).definable.congr
    intro z
    constructor
    · intro hz
      refine ⟨⟨z.1, hz.1⟩, rfl, ?_⟩
      exact funext fun i => i.elim0
    · rintro ⟨x, hx, _⟩
      exact ⟨hx ▸ x.property, Set.mem_univ _⟩

variable {n : ℕ} {S : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
  {ϑ : WeightSeq}

/-- The family of the fibers `h⁻¹(a)`, `a ∈ VF²`, of the map `h : S → VF²` of a leading-term map
with labels in `ϑ₁^♯ × (1/λ)^♯`, as its total space `{(a, x) ∈ VF² × S : h(x) = a}`. -/
def fyFibres (L : LeadingTermMap S (labelSpace ϑ)) :
    GammaGroundDefSet ambient.hc S0_base (paramMixedSpace 2 n 0) where
  carrier := {z | ∃ x : S, x.val = z.2 ∧ (L.h x).val = z.1}
  definable := by
    let Aspace := rawMixedSpace (M := 𝕌) n 0
    let Vspace := rawVFSpace (M := 𝕌) 2
    let swap : SpecialTransformations.DefinableGeometry.Map
        (SpecialTransformations.DefinableGeometry.DefSet.univ (Vspace.prod Aspace) S0_base.real)
        (SpecialTransformations.DefinableGeometry.DefSet.univ (Aspace.prod Vspace) S0_base.real) :=
      ((universalProductSnd Vspace Aspace S0_base.real).pair
        (universalProductFst Vspace Aspace S0_base.real)).corestrict (fun _ => Set.mem_univ _)
    exact (L.h.graph_definable.preimage swap).congr fun _ => Iff.rfl

/-! ## [FY, Definition 5.23] -/

/-- **[FY, Definition 5.23], first condition**, for `h : S → ϑ₁^♯♯ × (1/λ)^♯♯`: for every
`r ∈ ϑ₁^♯ × (1/λ)^♯`, if `h(S) ∩ r^♯ ≠ ∅` then `r^♯ ⊆ h(S)`. -/
def FYSaturated (L : LeadingTermMap S (labelSpace ϑ)) : Prop :=
  ∀ (x : S) (a : Fin 2 → VFU), (fun i => rvU (a i)) = (fun i => rvU ((L.h x).val i)) →
    ∃ x' : S, (L.h x').val = a

/-- **[FY, Definition 5.23], second condition**, in a sufficient strengthening, for
`h : S → ϑ₁^♯♯ × (1/λ)^♯♯`: the fiberwise integrals `∫[h⁻¹(a)] = [U_r] / (P − 1)` only depend on
`r = rv(a) ∈ ϑ₁^♯ × (1/λ)^♯`, with the objects `U_r` taken uniformly, as in [FY, Remark 5.27],
rather than fiber by fiber as in the literal form. The data, definable over `𝕊₀`:

* finitely many families `U_{ν,a}` of objects of `RV[*]` with the parameter `a ∈ VF²` (the families
  `(P ν).family`), whose fibers only depend on `rv(a)` when `rv(a) ∈ ϑ₁^♯ × (1/λ)^♯`
  (`uniform_domain`, `uniform_volume`), so that `U_{ν,r}` is well defined;
* families of bijections `h⁻¹(a) → ⨆_ν 𝕃 U_{ν,a}` (the parts `(P ν).piece` of the fibers, which
  partition them, and the fiberwise bijections `(P ν).map` onto the lifts). -/
structure FYFibrePresentation (L : LeadingTermMap S (labelSpace ϑ)) where
  /-- The number of families. -/
  N : ℕ
  /-- The families of objects and of bijections. -/
  P : Fin N → LabelledLiftPiece S0_base (fyFibres L) (noLabelsS0 (fyFibres L))
  disjoint : ∀ ν μ, ν ≠ μ → Disjoint (P ν).piece.carrier (P μ).piece.carrier
  /-- The parts partition the fibers `h⁻¹(a)`. -/
  cover : (⋃ ν, (P ν).piece.carrier) = (fyFibres L).carrier
  /-- The underlying sets `U_{ν,a}` only depend on `rv(a) ∈ ϑ₁^♯ × (1/λ)^♯`. -/
  uniform_domain : ∀ ν (a a' : Fin 2 → VFU), (fun i => rvU (a i)) = (fun i => rvU (a' i)) →
    (fun i => rvU (a i)) ∈ (labelSpace ϑ).carrier →
    ∀ ξ, (a, ξ) ∈ (P ν).family.domain.carrier ↔ (a', ξ) ∈ (P ν).family.domain.carrier
  /-- The designated maps of `U_{ν,a}` only depend on `rv(a) ∈ ϑ₁^♯ × (1/λ)^♯`. -/
  uniform_volume : ∀ ν (a a' : Fin 2 → VFU), (fun i => rvU (a i)) = (fun i => rvU (a' i)) →
    (fun i => rvU (a i)) ∈ (labelSpace ϑ).carrier →
    ∀ ξ, (a, ξ) ∈ (P ν).family.domain.carrier →
      (P ν).family.volume (a, ξ) = (P ν).family.volume (a', ξ)

/-- **[FY, Definition 5.23]**: `h : S → ϑ₁^♯♯ × (1/λ)^♯♯` is an object of `VF^ac_ϑ`, that is, it
satisfies the two conditions (`FYSaturated`, `FYFibrePresentation`). -/
def FYConditions (L : LeadingTermMap S (labelSpace ϑ)) : Prop :=
  FYSaturated L ∧ Nonempty (FYFibrePresentation L)

/-! ## [FY, Remark 5.27] -/

namespace FYFibrePresentation

variable {L : LeadingTermMap S (labelSpace ϑ)} (P : FYFibrePresentation L) (ν : Fin P.N)

/-- The underlying set `⋃_{r ∈ ϑ₁^♯ × (1/λ)^♯} U_{ν,r} × r ⊆ RV₀^{m+2}` of `U_ν`: the points `(ξ, r)`
with `r ∈ ϑ₁^♯ × (1/λ)^♯` and `ξ ∈ U_{ν,a}` for some (equivalently, every) `a ∈ r^♯`. The first `m`
coordinates are `ξ`, the last two are `r`. -/
def objDomain :
    GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) ((P.P ν).family.arity + 2)) where
  carrier := {u | (fun i : Fin 2 => u (Fin.natAdd (P.P ν).family.arity i)) ∈ (labelSpace ϑ).carrier ∧
    ∃ a : Fin 2 → VFU, (fun i => rvU (a i)) = (fun i : Fin 2 => u (Fin.natAdd (P.P ν).family.arity i)) ∧
      (a, fun j : Fin (P.P ν).family.arity => u (Fin.castAdd 2 j)) ∈ (P.P ν).family.domain.carrier}
  definable := by
    let m := (P.P ν).family.arity
    let Uspace := rawRVSpace (M := 𝕌) (m + 2)
    let V2 := rawVFSpace (M := 𝕌) 2
    let RV2 := rawRVSpace (M := 𝕌) 2
    let Wspace := V2.prod Uspace
    let projR := rvSelectCoordinates (Fin.natAdd m)
      (SpecialTransformations.DefinableGeometry.DefSet.univ Uspace S0_base.real)
    let projXi := rvSelectCoordinates (Fin.castAdd 2)
      (SpecialTransformations.DefinableGeometry.DefSet.univ Uspace S0_base.real)
    have hLabel : GammaGroundDefinable ambient.hc S0_base Uspace
        {u | (fun i : Fin 2 => u (Fin.natAdd m i)) ∈ (labelSpace ϑ).carrier} :=
      ((labelSpace ϑ).definable.preimage projR).congr fun _ => Iff.rfl
    let fstW := universalProductFst V2 Uspace S0_base.real
    let sndW := universalProductSnd V2 Uspace S0_base.real
    let toParamRV := (fstW.pair (projXi.comp sndW)).toUniv
    have hDom := (P.P ν).family.domain.definable.preimage toParamRV
    let toRV2Pair := (((universalTupleRVMap S0_base.real 2).comp fstW).pair
      (projR.comp sndW)).toUniv
    have hEqRV2 : GammaGroundDefinable ambient.hc S0_base (RV2.prod RV2) {p | p.1 = p.2} :=
      GammaGroundDefinable.of_real ((relationDefinable_iff_product Eq).mp
        (RV2.relation_eq_definable S0_base.real))
    have hRV := hEqRV2.preimage toRV2Pair
    have hEx := (hRV.inter hDom).image sndW
    apply (hLabel.inter hEx).congr
    intro u
    constructor
    · rintro ⟨hu, ⟨w, ⟨hrv, hdom⟩, rfl⟩⟩
      exact ⟨hu, w.1, hrv, hdom⟩
    · rintro ⟨hu, a, hrv, hdom⟩
      exact ⟨hu, ⟨(a, u), ⟨hrv, hdom⟩, rfl⟩⟩

/-- A point `a ∈ r^♯` with `ξ ∈ U_{ν,a}`, for `(ξ, r)` in `objDomain` (a choice; the designated map
`p_{ν,a}` does not depend on it, by `uniform_volume`). -/
def objLift (u : Fin ((P.P ν).family.arity + 2) → RV0U) : Fin 2 → VFU :=
  Classical.epsilon fun a : Fin 2 → VFU =>
    (fun i => rvU (a i)) = (fun i : Fin 2 => u (Fin.natAdd (P.P ν).family.arity i)) ∧
      (a, fun j : Fin (P.P ν).family.arity => u (Fin.castAdd 2 j)) ∈ (P.P ν).family.domain.carrier

private theorem objLift_spec (u : P.objDomain ν) :
    (fun i => rvU (P.objLift ν u.val i)) =
      (fun i : Fin 2 => u.val (Fin.natAdd (P.P ν).family.arity i)) ∧
    (P.objLift ν u.val, fun j : Fin (P.P ν).family.arity => u.val (Fin.castAdd 2 j)) ∈
      (P.P ν).family.domain.carrier :=
  Classical.epsilon_spec u.property.2

/-- **[FY, Remark 5.27]**: the object `U_ν = ⋃_r U_{ν,r} × r` of `RV^ac_ϑ[k]`, with the designated
map `(ξ, r) ↦ p_{ν,r}(ξ)` of `U_{ν,r}` and the labels `ac₁ ⊕ ac* = (ξ, r) ↦ r`. -/
def obj : LabelledRVObject (labelSpace ϑ) (P.P ν).family.k where
  arity := (P.P ν).family.arity + 2
  domain := P.objDomain ν
  p :=
    { toFun := fun u => ⟨(P.P ν).family.volume
        (P.objLift ν u.val, fun j : Fin (P.P ν).family.arity => u.val (Fin.castAdd 2 j)),
        Set.mem_univ _⟩
      graph_definable := by
        let m := (P.P ν).family.arity
        let k := (P.P ν).family.k
        let Uspace := rawRVSpace (M := 𝕌) (m + 2)
        let V2 := rawVFSpace (M := 𝕌) 2
        let RV2 := rawRVSpace (M := 𝕌) 2
        let RVk := rawRVSpace (M := 𝕌) k
        let Zspace := Uspace.prod RVk
        let Wspace := V2.prod Zspace
        let projR := rvSelectCoordinates (Fin.natAdd m)
          (SpecialTransformations.DefinableGeometry.DefSet.univ Uspace S0_base.real)
        let projXi := rvSelectCoordinates (Fin.castAdd 2)
          (SpecialTransformations.DefinableGeometry.DefSet.univ Uspace S0_base.real)
        let fstZ := universalProductFst Uspace RVk S0_base.real
        let sndZ := universalProductSnd Uspace RVk S0_base.real
        let fstW := universalProductFst V2 Zspace S0_base.real
        let sndW := universalProductSnd V2 Zspace S0_base.real
        let uMap := fstZ.comp sndW
        let yMap := sndZ.comp sndW
        let toRV2Pair := (((universalTupleRVMap S0_base.real 2).comp fstW).pair
          (projR.comp uMap)).toUniv
        have hEqRV2 : GammaGroundDefinable ambient.hc S0_base (RV2.prod RV2) {p | p.1 = p.2} :=
          GammaGroundDefinable.of_real ((relationDefinable_iff_product Eq).mp
            (RV2.relation_eq_definable S0_base.real))
        have hRV := hEqRV2.preimage toRV2Pair
        let toParamRV := (fstW.pair (projXi.comp uMap)).toUniv
        let toVolGraph := (toParamRV.pair yMap).toUniv
        have hVol := (P.P ν).family.volume_definable.preimage toVolGraph
        have hDomZ := (P.objDomain ν).definable.preimage fstZ
        have hEx := (hRV.inter hVol).image sndW
        apply (hDomZ.inter hEx).congr
        rintro ⟨z1, z2⟩
        constructor
        · rintro ⟨hz1, ⟨⟨a, u', y'⟩, ⟨hrv, hdom, hvol⟩, hw⟩⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
          let u : P.objDomain ν := ⟨u', hz1⟩
          have hlift := P.objLift_spec ν u
          have hrv_eq : (fun i => rvU (P.objLift ν u.val i)) = (fun i => rvU (a i)) :=
            hlift.1.trans hrv.symm
          have hrv_mem : (fun i => rvU (P.objLift ν u.val i)) ∈ (labelSpace ϑ).carrier :=
            hlift.1 ▸ u.property.1
          have hveq := P.uniform_volume ν (P.objLift ν u.val) a hrv_eq hrv_mem
            (fun j : Fin m => u.val (Fin.castAdd 2 j)) hlift.2
          exact ⟨u, rfl, hveq.trans hvol⟩
        · rintro ⟨u, rfl, hvol⟩
          have hlift := P.objLift_spec ν u
          exact ⟨u.property, (P.objLift ν u.val, (u.val, z2)), ⟨hlift.1, hlift.2, hvol⟩, rfl⟩ }
  label :=
    { toFun := fun u => ⟨fun i : Fin 2 => u.val (Fin.natAdd (P.P ν).family.arity i), u.property.1⟩
      graph_definable :=
        (GammaGroundMap.ofGlobal (P.objDomain ν) (labelSpace ϑ)
          (rvSelectCoordinates (Fin.natAdd (P.P ν).family.arity)
            (SpecialTransformations.DefinableGeometry.DefSet.univ
              (rawRVSpace (M := 𝕌) ((P.P ν).family.arity + 2)) S0_base.real))
          (fun u => u.property.1)).graph_definable }
  nonzero := fun u i => (P.P ν).family.volume_ne_zero _ (P.objLift_spec ν u).2 i
  fibre_finite := by
    intro r y
    let m := (P.P ν).family.arity
    let S_fib : Set (P.objDomain ν) :=
      {u | (⟨fun i : Fin 2 => u.val (Fin.natAdd m i), u.property.1⟩ : labelSpace ϑ) = r ∧
        (P.P ν).family.volume (P.objLift ν u.val, fun j : Fin m => u.val (Fin.castAdd 2 j)) = y}
    change S_fib.Finite
    rcases S_fib.eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
    · rw [hemp]
      exact Set.finite_empty
    · let a₀ := P.objLift ν u₀.val
      let φ : P.objDomain ν → (Fin m → RV0U) := fun u j => u.val (Fin.castAdd 2 j)
      have ha₀_rv : (fun i => rvU (a₀ i)) = r.val :=
        (P.objLift_spec ν u₀).1.trans (congrArg Subtype.val hu₀.1)
      have hsub : φ '' S_fib ⊆
          {ξ : Fin m → RV0U | (a₀, ξ) ∈ (P.P ν).family.domain.carrier ∧
            (P.P ν).family.volume (a₀, ξ) = y} := by
        rintro _ ⟨u, hu, rfl⟩
        have hlift := P.objLift_spec ν u
        have ha_rv : (fun i => rvU (P.objLift ν u.val i)) = (fun i => rvU (a₀ i)) :=
          hlift.1.trans ((congrArg Subtype.val hu.1).trans ha₀_rv.symm)
        have ha_mem : (fun i => rvU (P.objLift ν u.val i)) ∈ (labelSpace ϑ).carrier :=
          hlift.1 ▸ u.property.1
        refine ⟨(P.uniform_domain ν (P.objLift ν u.val) a₀ ha_rv ha_mem (φ u)).mp hlift.2, ?_⟩
        exact (P.uniform_volume ν (P.objLift ν u.val) a₀ ha_rv ha_mem (φ u) hlift.2).symm.trans hu.2
      have hinj : Set.InjOn φ S_fib := by
        intro u₁ hu₁ u₂ hu₂ hφ
        apply Subtype.ext
        funext idx
        refine Fin.addCases (fun j => congrFun hφ j) (fun i => ?_) idx
        have h1 := congrFun (congrArg Subtype.val hu₁.1) i
        have h2 := congrFun (congrArg Subtype.val hu₂.1) i
        exact h1.trans h2.symm
      exact Set.Finite.of_finite_image (((P.P ν).family.volume_finite a₀ y).subset hsub) hinj

/-- **[FY, Remark 5.27]**: the class `[(⋃_r U_r × r, ac₁ ⊕ ac*)] = ∑_ν [U_ν] ∈ K RV^ac_ϑ[*] / (P − 1)`
of a presentation as in the second condition of [FY, Definition 5.23]. -/
def fyClass : KLabelledRVModP (labelSpace ϑ) :=
  ∑ ν, labelledClass (P.obj ν)

end FYFibrePresentation

/-- **The angular integral `∫^ac_ϑ[h]` of [FY, Remark 5.27]**, for `h : S → ϑ₁^♯♯ × (1/λ)^♯♯`
satisfying the two conditions of [FY, Definition 5.23]: the class of `⋃_r U_r × r` for one chosen
uniform presentation of the fibers (`0` if the conditions fail). Independence of the choice is
proved for its convolutions only (`psi_fyClass`). -/
def fyIntAc (L : LeadingTermMap S (labelSpace ϑ)) : KLabelledRVModP (labelSpace ϑ) :=
  if h : FYConditions L then (Classical.choice h.2).fyClass else 0

end AllExponent.Section10
