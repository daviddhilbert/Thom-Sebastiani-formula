import AllExponentSection4.Basic
import «section 3».GammaGroundZeroRVLift

/-! # Section 4.4: angular classes of definable sets (definitions, Lemma 4.6)

* `LeadingTermMap A Λ`: a leading-term map `ρ = rv ∘ h` on a set `A ⊆ VF^n` definable over `𝕊₀`,
  with `h : A → VF^e` definable over `𝕊₀` and values of `ρ` in the label space `Λ ⊆ RV^e`. The two
  cases of the paper are the label spaces `Λ = 1^♯` (case (i): `e = 1` and `v(h) = 1`,
  `leadingTermMap_case_i_iff`) and `Λ = ϑ₁^♯ × (1/λ)^♯` of a weight sequence `ϑ` (case (ii):
  `e = 2`, `v(h₁) = kβ`, `v(h₂) = β` with `β = 1/λ`, `k = λ ϑ₁`; `leadingTermMap_case_ii`).
* `labelledLift X`: the lift `𝕃 U = {(y, u) : u ∈ U, rv(y) = p(u)}` of an object `(U, p, ac)`.
* `Presentation ρ`: a presentation (4.1) of `(A, ρ)`: finitely many objects `(U_ν, p_ν, ρ_ν)` of
  `RV^ac_ϑ[*]` over `𝕊₀`, a partition of `A` into parts `A_ν`, and bijections `A_ν → 𝕃 U_ν`
  definable over `𝕊₀` that transform `ρ` into `ρ_ν ∘ pr_{U_ν}`. `presentation_exists`: every
  `(A, ρ)` has one (by Lemma 3.2). `Presentation.cls`: `∑_ν [(U_ν, p_ν, ρ_ν)]`.
* `intAc ρ`: the class `∫^ac[A, ρ] ∈ K RV^ac_ϑ[*] / (P − 1)`, defined from one chosen
  presentation.
* **Lemma 4.6** (`lemma_4_6_i`, `lemma_4_6_ii`, in `AllExponentSection4.Independence`): the class
  does not depend on the presentation. -/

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
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2

/-! ## Leading-term maps -/

/-- A leading-term map `ρ = rv ∘ h` on `A ⊆ VF^n` with labels in `Λ ⊆ RV^e`: `h : A → VF^e` is
definable over `𝕊₀` and `rv(h(x)) ∈ Λ` for every `x ∈ A`. -/
structure LeadingTermMap {n e : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)) where
  /-- The map `h : A → VF^e`. -/
  h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e))
  /-- `ρ(x) = rv(h(x))` lies in `Λ`. -/
  mem : ∀ x : A, (fun i => Section2.rv 𝕌 ((h x).val i)) ∈ Λ.carrier

namespace LeadingTermMap

variable {n e : ℕ} {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
  {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}

/-- `ρ(x) = rv(h(x)) ∈ Λ`. -/
def ρ (L : LeadingTermMap A Λ) (x : A) : Λ :=
  ⟨fun i => Section2.rv 𝕌 ((L.h x).val i), L.mem x⟩

end LeadingTermMap

/-- **Case (i)**: for `h : A → VF`, `rv ∘ h` takes values in `1^♯` if and only if `v(h) = 1` on
`A`. -/
theorem leadingTermMap_case_i_iff {n : ℕ}
    {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    (∀ x : A, (fun i => Section2.rv 𝕌 ((h x).val i)) ∈ oneSharp.carrier) ↔
      ∀ x : A, Values.vfValueHom ((h x).val 0) = Values.vfValueHom tElem := by
  change (∀ x : A, Values.vfValueHom ((h x).val 0) = (ratVal 1).val) ↔ _
  rw [ratVal_one]
  rfl

/-- **Case (ii)**: if `h = (h₁, h₂) : A → VF²` satisfies `v(h₁) = kβ` and `v(h₂) = β` on `A`, with
`β ∈ ℚ⁺` and `k ∈ ℤ⁺`, then for every weight sequence `ϑ` with `ϑ₁ = kβ` and `1/λ = β`, `rv ∘ h`
takes values in the label space `ϑ₁^♯ × (1/λ)^♯` of `RV^ac_ϑ[*]`. -/
theorem leadingTermMap_case_ii {n : ℕ}
    {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 2)))
    (k : ℕ+) (β : ℚ) (_hβ : 0 < β)
    (h₁ : ∀ x : A, Values.vfValueHom ((h x).val 0) = (ratVal ((k : ℕ) * β)).val)
    (h₂ : ∀ x : A, Values.vfValueHom ((h x).val 1) = (ratVal β).val)
    (ϑ : WeightSeq) (hϑ₁ : ϑ.w1 = (k : ℕ) * β) (hlam : 1 / ((ϑ.lam : ℕ) : ℚ) = β) :
    ∀ x : A, (fun i => Section2.rv 𝕌 ((h x).val i)) ∈ (labelSpace ϑ).carrier := by
  intro x
  change Values.vfValueHom ((h x).val 0) = (ratVal ϑ.w1).val ∧
    Values.vfValueHom ((h x).val 1) = (ratVal (1 / ((ϑ.lam : ℕ) : ℚ))).val
  rw [hϑ₁, hlam]
  exact ⟨h₁ x, h₂ x⟩

/-! ## Lifts of labelled objects and presentations (4.1) -/

/-- The lift `𝕃 U = {(y, u) : u ∈ U, rv(y) = p(u)} ⊆ VF^k × RV₀^m` of `(U, p, ac)` is definable
over `𝕊₀`. -/
theorem labelledLift_definable {e : ℕ} {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {k : ℕ} (X : LabelledRVObject Λ k) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) k X.arity)
      {q | ∃ hq : q.2 ∈ X.domain.carrier, DiamondIntegral.Section2.tupleRV 𝕌 q.1 = (X.p ⟨q.2, hq⟩).val} := by
  apply (X.p.graph_definable.preimage (universalLiftGraphMap S0_base.real k X.arity)).congr
  intro q
  change (∃ u : X.domain, u.val = q.2 ∧ (X.p u).val = DiamondIntegral.Section2.tupleRV 𝕌 q.1) ↔ _
  constructor
  · rintro ⟨⟨u, hu⟩, rfl, heq⟩
    exact ⟨hu, heq.symm⟩
  · rintro ⟨hu, heq⟩
    exact ⟨⟨q.2, hu⟩, rfl, heq.symm⟩

/-- The lift `𝕃 U = {(y, u) : u ∈ U, rv(y) = p(u)}` of `(U, p, ac)`. -/
def labelledLift {e : ℕ} {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {k : ℕ} (X : LabelledRVObject Λ k) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) k X.arity) where
  carrier := {q | ∃ hq : q.2 ∈ X.domain.carrier, DiamondIntegral.Section2.tupleRV 𝕌 q.1 = (X.p ⟨q.2, hq⟩).val}
  definable := labelledLift_definable X

/-- A presentation (4.1) of `(A, ρ)`: `A ≃ ⨆_ν 𝕃 U_ν` with `ρ = ρ_ν ∘ pr_{U_ν}` on `𝕃 U_ν`, by objects
`U_ν = (U_ν, p_ν)` of `RV[*]` (`p_ν` finite-to-one, `p_finite`) with maps `ρ_ν`, all defined over
`𝕊₀`; each `(U_ν, p_ν, ρ_ν)` is then an object of `RV^ac_ϑ[*]`. The bijection onto the disjoint
union is given by a partition of `A` into parts `A_ν` and bijections `A_ν → 𝕃 U_ν`. -/
structure Presentation {n e : ℕ} {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)} (L : LeadingTermMap A Λ) where
  /-- The number of objects. -/
  N : ℕ
  /-- The degrees of the objects. -/
  deg : Fin N → ℕ
  /-- The objects `(U_ν, p_ν, ρ_ν)` of `RV^ac_ϑ[deg ν]` over `𝕊₀`. -/
  obj : ∀ ν, LabelledRVObject Λ (deg ν)
  /-- The designated maps `p_ν` are finite-to-one on all of `U_ν`, so that `(U_ν, p_ν)` is an object
  of `RV[*]`. -/
  p_finite : ∀ ν (y : Fin (deg ν) → RV0U), {u : (obj ν).domain | ((obj ν).p u).val = y}.Finite
  /-- The parts `A_ν` of `A`. -/
  part : Fin N → GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
  part_subset : ∀ ν, (part ν).carrier ⊆ A.carrier
  disjoint : ∀ ν μ, ν ≠ μ → Disjoint (part ν).carrier (part μ).carrier
  cover : (⋃ ν, (part ν).carrier) = A.carrier
  /-- The bijections `A_ν → 𝕃 U_ν`, definable over `𝕊₀`. -/
  bij : ∀ ν, GammaGroundBijection (part ν) (labelledLift (obj ν))
  /-- They transform `ρ` into `ρ_ν ∘ pr_{U_ν}`. -/
  label : ∀ ν (x : part ν), ∃ hu : ((bij ν).map x).val.2 ∈ (obj ν).domain.carrier,
    (obj ν).label ⟨((bij ν).map x).val.2, hu⟩ = L.ρ ⟨x.val, part_subset ν x.property⟩

namespace Presentation

variable {n e : ℕ} {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
  {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)} {L : LeadingTermMap A Λ}

/-- The class `∑_ν [(U_ν, p_ν, ρ_ν)] ∈ K RV^ac_ϑ[*] / (P − 1)` of a presentation. -/
def cls (P : Presentation L) : KLabelledRVModP Λ :=
  ∑ ν, labelledClass (P.obj ν)

end Presentation

private def prependEmptyVF (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q S0_base.real)
      (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) S0_base.real) :=
  ((universalEmptyVFMap Q S0_base.real).pair (Map.id (DefSet.univ Q S0_base.real))).toUniv

private theorem emptyVF_prod_eta {T : Type} (q : (Fin 0 → VFU) × T) :
    (Fin.elim0, q.2) = q :=
  Prod.ext (Subsingleton.elim _ _) rfl

private def emptyVFSlice {Q : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc S0_base ((rawVFSpace (M := 𝕌) 0).prod Q)) :
    GammaGroundDefSet ambient.hc S0_base Q :=
  ⟨{q | (Fin.elim0, q) ∈ D.carrier}, D.definable.preimage (prependEmptyVF Q)⟩

private def emptyVFSliceMap {Q R : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc S0_base ((rawVFSpace (M := 𝕌) 0).prod Q))
    (f : ((rawVFSpace (M := 𝕌) 0).prod Q).Carrier → R.Carrier)
    (hf : GammaGroundDefinable ambient.hc S0_base (((rawVFSpace (M := 𝕌) 0).prod Q).prod R)
      {z | z.1 ∈ D.carrier ∧ f z.1 = z.2}) :
    GammaGroundMap (emptyVFSlice D) (GammaGroundDefSet.univ ambient.hc S0_base R) where
  toFun u := ⟨f (Fin.elim0, u.val), Set.mem_univ _⟩
  graph_definable := by
    apply (hf.preimage (Map.prodUnivMap (prependEmptyVF Q) (Map.id (DefSet.univ R S0_base.real)))).congr
    intro z
    change ((Fin.elim0, z.1) ∈ D.carrier ∧ f (Fin.elim0, z.1) = z.2) ↔ _
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨hu ▸ u.property, hu ▸ he⟩

/-- **Every `(A, ρ)` admits a presentation (4.1)**, by Lemma 3.2. -/
theorem presentation_exists {n e : ℕ}
    {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)} (L : LeadingTermMap A Λ) :
    Nonempty (Presentation L) := by
  -- Use the unique point of `VF^0` as the parameter in Lemma 3.2.
  let sourceProj := universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawMixedSpace n 0) S0_base.real
  let paramA : GammaGroundDefSet ambient.hc S0_base (AllExponent.Section3.paramMixedSpace 0 n 0) :=
    ⟨{x | x.2 ∈ A.carrier}, A.definable.preimage sourceProj⟩
  let forgetParam : GammaGroundMap paramA A :=
    GammaGroundMap.ofGlobal paramA A sourceProj (fun x => x.property)
  let rvMap := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) e))
    (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) e))
    (universalTupleRVMap S0_base.real e) (fun _ => Set.mem_univ _)
  let ρ := (rvMap.comp L.h).comp forgetParam
  obtain ⟨N, pieces, hdisjoint, hcover⟩ := AllExponent.Section3.lemma_3_2 paramA ρ
  let U (ν : Fin N) := (pieces ν).family
  let part (ν : Fin N) := emptyVFSlice (pieces ν).piece
  have hpart (ν : Fin N) : (part ν).carrier ⊆ A.carrier :=
    fun _ hx => (pieces ν).piece_subset hx
  let volume (ν : Fin N) :=
    emptyVFSliceMap (R := rawRVSpace (U ν).k) (U ν).domain (U ν).volume (U ν).volume_definable
  have hfinite (ν : Fin N) (y : Fin (U ν).k → RV0U) :
      {u : emptyVFSlice (U ν).domain | (volume ν u).val = y}.Finite := by
    apply (((U ν).volume_finite Fin.elim0 y).preimage Subtype.val_injective.injOn).subset
    intro u hu
    exact ⟨u.property, hu⟩
  have hlabel (ν : Fin N) (u : emptyVFSlice (U ν).domain) :
      (U ν).label (Fin.elim0, u.val) ∈ Λ.carrier := by
    -- Lift `u` and compare its label with the label of a source point.
    obtain ⟨y, hy⟩ :=
      DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) ((U ν).volume (Fin.elim0, u.val))
    have hlift : (Fin.elim0, (y, u.val)) ∈ (U ν).liftCarrier := ⟨u.property, hy.symm⟩
    have himage : (Fin.elim0, (y, u.val)) ∈ (pieces ν).map '' (pieces ν).piece.carrier :=
      (pieces ν).map_image.symm ▸ hlift
    obtain ⟨x, hx, hmap⟩ := himage
    have he := (pieces ν).map_label x hx
    rw [hmap] at he
    exact he ▸ L.mem (forgetParam ⟨x, (pieces ν).piece_subset hx⟩)
  let obj (ν : Fin N) : LabelledRVObject Λ (U ν).k :=
    { arity := (U ν).arity
      domain := emptyVFSlice (U ν).domain
      p := volume ν
      label := (emptyVFSliceMap (R := rawRVSpace e) (U ν).domain (U ν).label
        (U ν).label_definable).corestrict (hlabel ν)
      nonzero := fun u i => (U ν).volume_ne_zero _ u.property i
      fibre_finite := fun _ y => (hfinite ν y).subset (fun _ hu => hu.2) }
  have hlift (ν : Fin N) (q : (rawMixedSpace (M := 𝕌) (U ν).k (U ν).arity).Carrier) :
      q ∈ (labelledLift (obj ν)).carrier ↔ (Fin.elim0, q) ∈ (U ν).liftCarrier := by
    constructor
    · rintro ⟨hu, he⟩
      exact ⟨hu, he.symm⟩
    · rintro ⟨hu, he⟩
      exact ⟨hu, he.symm⟩
  let liftMap (ν : Fin N) : GammaGroundMap (part ν) (labelledLift (obj ν)) := by
    let Q := rawMixedSpace (M := 𝕌) (U ν).k (U ν).arity
    let R := (rawVFSpace (M := 𝕌) 0).prod Q
    let f := emptyVFSliceMap (R := R) (pieces ν).piece (pieces ν).map (pieces ν).map_definable
    let proj := GammaGroundMap.ofGlobal (GammaGroundDefSet.univ ambient.hc S0_base R)
      (GammaGroundDefSet.univ ambient.hc S0_base Q)
      (universalProductSnd (rawVFSpace (M := 𝕌) 0) Q S0_base.real) (fun _ => Set.mem_univ _)
    refine (proj.comp f).corestrict ?_
    intro x
    apply (hlift ν _).mpr
    change (Fin.elim0, ((pieces ν).map (Fin.elim0, x.val)).2) ∈ (U ν).liftCarrier
    rw [emptyVF_prod_eta, ← (pieces ν).map_image]
    exact ⟨(Fin.elim0, x.val), x.property, rfl⟩
  have liftMap_val (ν : Fin N) (x : part ν) :
      (liftMap ν x).val = ((pieces ν).map (Fin.elim0, x.val)).2 := rfl
  let bij (ν : Fin N) : GammaGroundBijection (part ν) (labelledLift (obj ν)) :=
    { map := liftMap ν
      bijective := by
        constructor
        · intro x x' hx
          have hs := congrArg Subtype.val hx
          rw [liftMap_val, liftMap_val] at hs
          have hmap := Prod.ext (Subsingleton.elim _ _) hs
          exact Subtype.ext (congrArg Prod.snd ((pieces ν).map_injOn x.property x'.property hmap))
        · intro q
          have hq := (hlift ν q.val).mp q.property
          rw [← (pieces ν).map_image] at hq
          obtain ⟨x, hx, hmap⟩ := hq
          have hx' : (Fin.elim0, x.2) ∈ (pieces ν).piece.carrier := by
            rwa [emptyVF_prod_eta]
          refine ⟨⟨x.2, hx'⟩, Subtype.ext ?_⟩
          rw [liftMap_val]
          change ((pieces ν).map (Fin.elim0, x.2)).2 = q.val
          rw [emptyVF_prod_eta, hmap] }
  refine ⟨{ N := N
            deg := fun ν => (U ν).k
            obj := obj
            p_finite := hfinite
            part := part
            part_subset := hpart
            disjoint := ?_
            cover := ?_
            bij := bij
            label := ?_ }⟩
  · intro ν μ hne
    rw [Set.disjoint_left]
    intro x hxν hxμ
    exact (Set.disjoint_left.mp (hdisjoint ν μ hne)) hxν hxμ
  · ext x
    simp only [Set.mem_iUnion]
    change (∃ ν, (Fin.elim0, x) ∈ (pieces ν).piece.carrier) ↔ x ∈ A.carrier
    rw [← Set.mem_iUnion, hcover]
    rfl
  · intro ν x
    have hq := (hlift ν _).mp (liftMap ν x).property
    refine ⟨hq.1, Subtype.ext ?_⟩
    have he := ((pieces ν).map_label (Fin.elim0, x.val) x.property).symm
    have hparam := emptyVF_prod_eta ((pieces ν).map (Fin.elim0, x.val))
    change (U ν).label (Fin.elim0, (liftMap ν x).val.2) = _
    rw [liftMap_val]
    exact (congrArg (fun q => (U ν).label (q.1, q.2.2)) hparam).trans he

/-- **The class `∫^ac[A, ρ]`** `= ∑_ν [(U_ν, p_ν, ρ_ν)] ∈ K RV^ac_ϑ[*] / (P − 1)`, for one chosen
presentation (4.1). By Lemma 4.6 it does not depend on the choice (`intAc_eq_i`, `intAc_eq_ii` in `Independence`). -/
def intAc {n e : ℕ} {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)} (L : LeadingTermMap A Λ) :
    KLabelledRVModP Λ :=
  (Classical.choice (presentation_exists L)).cls

end AllExponent.Section4
