import AllExponentSection4.AngularGerms
import AllExponentSection4.AngularSpreading
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProductMorphisms
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProductScissors
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVGradingConsequences
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVCoproducts
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVGenerators
import FubiniTheorems.Prerequisites.Euler.Section3RVRingEquivalences
import FubiniTheorems.Prerequisites.Euler.RVOrdinaryPNormalization
import FubiniTheorems.Fubini.NativePrincipalChartBridge
import FubiniTheorems.Fubini.NativeVFIntegral

/-! # Section 4.4, proof of Lemma 4.6: the additive spreading invariant

This file implements Section 9 of the proof of Lemma 4.6: constructing the additive spreading
invariant from the ordinary Grothendieck ring `K RV[*]` over `Vr r a` into the germ module
`Germ r` of `KLabelledRVModP Λ` at a label `r ∈ Λ`, and showing that it kills the principal
relation `(P − 1) · x` and vanishes on the kernel of `toModP`.

* `spread r U`: the germ at `r` of a labelled object whose fiber at `r` is in definable bijection
  with `U : RVObjectOver (Br r.val) k`, satisfying `spread_spec`, `spread_iso_invariant`,
  `spread_empty`, `spread_scissor`, and `spread_scale`.
* `spreadStar r a h`: the additive homomorphism `KRVStar (Vr r.val a) →+ Germ r` extending
  `U ↦ spread r (rebaseRV h U)` across all degrees, satisfying `spreadStar_class` and
  `spreadStar_row`.
* `rvStar_addHom_ext`: additive extensionality for homomorphisms out of `KRVStar B`.
* `spreadStar_principal`: `spreadStar r a h ((P − 1) * x) = 0` for every `x : KRVStar (Vr r.val a)`.
* `spreadStar_zero_of_modP`: `toModP (Vr r.val a) x = 0 → spreadStar r a h x = 0`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section4

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section2 DiamondIntegral.Section3
open DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2

/-! ## Section 9.1: choice, specification, and scissors -/

section ChoiceAndScissors

variable {e : ℕ} {Λ : Labels e}

private theorem germ_eq_of_row_bij (r : Λ) {k : ℕ} (X Y : LabelledRVObject Λ k)
    (f : GammaGroundBijection (row r X).domain (row r Y).domain) :
    germ r (labelledClass X) = germ r (labelledClass Y) := by
  obtain ⟨D, hrD, ⟨F⟩⟩ := spread_iso r X Y f
  rw [← germ_cut r D hrD (labelledClass X), ← germ_cut r D hrD (labelledClass Y),
    cut_class, cut_class]
  exact congrArg (germ r) (labelledClass_iso rfl F)

/-- The germ at `r` of a labelled object whose fiber at `r` is in definable bijection with `U`,
chosen via `spread_object`. -/
def spread (r : Λ) {k : ℕ} (U : RVObjectOver (Br r.val) k) : Germ r :=
  germ r (labelledClass (Classical.choose (spread_object r U)))

/-- Any labelled object whose fiber at `r` is in definable bijection with `U` computes
`spread r U`. -/
theorem spread_spec (r : Λ) {k : ℕ} (U : RVObjectOver (Br r.val) k)
    (X : LabelledRVObject Λ k)
    (f : GammaGroundBijection (row r X).domain U.domain) :
    spread r U = germ r (labelledClass X) := by
  obtain ⟨g⟩ := Classical.choose_spec (spread_object r U)
  exact germ_eq_of_row_bij r _ X (f.symm.comp g)

/-- `spread r` is invariant under definable bijections of `RV`-objects of the same degree. -/
theorem spread_iso_invariant (r : Λ) {k : ℕ} (U V : RVObjectOver (Br r.val) k)
    (f : GammaGroundBijection U.domain V.domain) :
    spread r U = spread r V := by
  obtain ⟨X, ⟨g⟩⟩ := spread_object r U
  rw [spread_spec r U X g, spread_spec r V X (f.comp g)]

/-- The empty `RV`-object of any degree maps to `0` under `spread r`. -/
theorem spread_empty (r : Λ) (k : ℕ) :
    spread r (GammaGroundRVObject.empty ambient.hc (Br r.val) k) = 0 := by
  let X := LabelledRVObject.empty Λ k
  have hX : (row r X).domain.carrier = ∅ := by
    ext x
    change (∃ u : X.domain, u.val = x ∧ X.label u = r) ↔ False
    exact ⟨fun ⟨u, _, _⟩ => u.property, False.elim⟩
  have hE : (GammaGroundRVObject.empty ambient.hc (Br r.val) k).domain.carrier = ∅ := rfl
  rw [spread_spec r _ X (GammaGroundBijection.ofEmpty hX hE),
    labelledClass_eq_zero_of_empty X rfl, map_zero]

/-- `spread r` satisfies the scissor relation on `RV`-objects over `Br r.val`. -/
theorem spread_scissor (r : Λ) {k : ℕ} (U : RVObjectOver (Br r.val) k)
    (T : GammaGroundDefSet ambient.hc (Br r.val) (rawRVSpace (M := 𝕌) U.arity))
    (h : T.carrier ⊆ U.domain.carrier) :
    spread r (U.restrict T h) +
      spread r (U.restrict (U.domain.sdiff T) (fun _ hx => hx.1)) =
      spread r U := by
  obtain ⟨X, ⟨f⟩⟩ := spread_object r U
  let S := f.inverseImage T
  have hS : S.carrier ⊆ (row r X).domain.carrier := f.inverseImage_subset T
  obtain ⟨Y, hY, hrowY⟩ := spread_cut r X S hS
  have hrowYc :
      (row r (X.restrict (X.domain.sdiff Y) (fun _ hx => hx.1))).domain.carrier =
        (f.inverseImage (U.domain.sdiff T)).carrier := by
    ext x
    constructor
    · rintro ⟨v, rfl, hv⟩
      have hx_row : v.val ∈ (row r X).domain.carrier :=
        ⟨⟨v.val, v.property.1⟩, rfl, hv⟩
      refine ⟨⟨v.val, hx_row⟩, rfl, (f.map ⟨v.val, hx_row⟩).property, ?_⟩
      intro hT
      have hxS : v.val ∈ S.carrier := ⟨⟨v.val, hx_row⟩, rfl, hT⟩
      rw [← hrowY] at hxS
      obtain ⟨w, hw, _⟩ := hxS
      exact v.property.2 (hw ▸ w.property)
    · rintro ⟨a, rfl, _, hnotT⟩
      obtain ⟨u, hu, hlu⟩ := a.property
      have hnotY : a.val ∉ Y.carrier := by
        intro haY
        have haS : a.val ∈ S.carrier := by
          rw [← hrowY]
          exact ⟨⟨a.val, haY⟩, rfl, by
            have heq : (⟨a.val, hY haY⟩ : X.domain) = u := Subtype.ext hu.symm
            change X.label ⟨a.val, hY haY⟩ = r
            rw [heq]
            exact hlu⟩
        obtain ⟨a', ha', ha'T⟩ := haS
        have heq : a' = a := Subtype.ext ha'
        exact hnotT (heq ▸ ha'T)
      exact ⟨⟨a.val, hu ▸ u.property, hnotY⟩, rfl, by
        have heq : (⟨a.val, hu ▸ u.property⟩ : X.domain) = u := Subtype.ext hu.symm
        change X.label ⟨a.val, hu ▸ u.property⟩ = r
        rw [heq]
        exact hlu⟩
  let f₁ : GammaGroundBijection (row r (X.restrict Y hY)).domain (U.restrict T h).domain :=
    (f.restrictTarget T h).comp (GammaGroundBijection.ofCarrierEq hrowY)
  let f₂ : GammaGroundBijection
      (row r (X.restrict (X.domain.sdiff Y) (fun _ hx => hx.1))).domain
      (U.restrict (U.domain.sdiff T) (fun _ hx => hx.1)).domain :=
    (f.restrictTarget (U.domain.sdiff T) (fun _ hx => hx.1)).comp
      (GammaGroundBijection.ofCarrierEq hrowYc)
  rw [spread_spec r (U.restrict T h) (X.restrict Y hY) f₁,
    spread_spec r (U.restrict (U.domain.sdiff T) (fun _ hx => hx.1))
      (X.restrict (X.domain.sdiff Y) (fun _ hx => hx.1)) f₂,
    spread_spec r U X f, ← map_add, labelledClass_scissor X Y hY]

end ChoiceAndScissors

/-! ## Section 9.2: scalar compatibility -/

section ScalarCompatibility

variable {e : ℕ} {Λ : Labels e}

/-- `spread r` is compatible with the `K RV[*]`-action by objects over `𝕊₀`. -/
theorem spread_scale (r : Λ) {l k : ℕ}
    (V : RVObjectOver S0_base l)
    (U : RVObjectOver (Br r.val) k) :
    spread r ((extendRV r V).product U) = rvClass V • spread r U := by
  obtain ⟨X, ⟨f⟩⟩ := spread_object r U
  let g : GammaGroundBijection (row r (X.scale V)).domain ((extendRV r V).product U).domain :=
    (gammaGroundRVProductBijection (GammaGroundBijection.id (extendRV r V).domain) f).comp
      (row_scale r X V)
  rw [spread_spec r ((extendRV r V).product U) (X.scale V) g, spread_spec r U X f, ← map_smul]
  congr 1
  change labelledClass (X.scale V) =
    rvClass V • Submodule.Quotient.mk (labelledClass₀ X)
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (moduleHom_class Λ V X).symm

end ScalarCompatibility

/-! ## Section 9.3: additive extension to `K RV[*]` and extensionality -/

section AdditiveExtension

variable {e : ℕ} {Λ : Labels e}

private def spreadInvariant (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) (k : ℕ) :
    PositiveAdditiveGrothendieck.Invariant
      (gammaGroundRVPresentation ambient.hc (Vr r.val a) k) (A := Germ r) where
  toFun U := spread r (rebaseRV h U)
  iso := by
    rintro U V ⟨iso⟩
    exact spread_iso_invariant r (rebaseRV h U) (rebaseRV h V) (rebaseBij h iso.hom)
  empty := by
    have hbij : GammaGroundBijection
        (rebaseRV h (GammaGroundRVObject.empty ambient.hc (Vr r.val a) k)).domain
        (GammaGroundRVObject.empty ambient.hc (Br r.val) k).domain :=
      GammaGroundBijection.ofCarrierEq rfl
    exact (spread_iso_invariant r _ _ hbij).trans (spread_empty r k)
  scissor := by
    rintro _ _ U _ ⟨_, X, hX, rfl, rfl, rfl, rfl⟩
    let T : GammaGroundDefSet ambient.hc (Br r.val) (rawRVSpace (M := 𝕌) (rebaseRV h U).arity) :=
      rebaseSet h X
    have hT : T.carrier ⊆ (rebaseRV h U).domain.carrier := hX
    have h1 : spread r (rebaseRV h (U.restrict X hX)) =
        spread r ((rebaseRV h U).restrict T hT) :=
      spread_iso_invariant r _ _ (GammaGroundBijection.ofCarrierEq rfl)
    have h2 : spread r (rebaseRV h (U.restrict (U.domain.sdiff X) (fun _ hx => hx.1))) =
        spread r ((rebaseRV h U).restrict ((rebaseRV h U).domain.sdiff T) (fun _ hx => hx.1)) :=
      spread_iso_invariant r _ _ (GammaGroundBijection.ofCarrierEq rfl)
    have he : spread r (rebaseRV h (GammaGroundRVObject.empty ambient.hc (Vr r.val a) k)) = 0 :=
      (spread_iso_invariant r _ _ (GammaGroundBijection.ofCarrierEq rfl)).trans (spread_empty r k)
    rw [h1, h2, he, add_zero]
    exact spread_scissor r (rebaseRV h U) T hT

private def spreadKPlus (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) (k : ℕ) :
    GammaGroundRVKPlus ambient.hc (Vr r.val a) k →+ Germ r :=
  PositiveAdditiveGrothendieck.lift _ (spreadInvariant r a h k)

private def spreadDeg (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) (k : ℕ) :
    Algebra.GrothendieckAddGroup (GammaGroundRVKPlus ambient.hc (Vr r.val a) k) →+ Germ r :=
  Algebra.GrothendieckAddGroup.lift (spreadKPlus r a h k)

/-- The additive spreading homomorphism `K RV[*]_{Vr r a} →+ Germ r`, extending
`[U] ↦ spread r (rebaseRV h U)` across all degrees. -/
def spreadStar (r : Λ) (a : Fin e → VFU) (h : RVTransfer (Vr r.val a) (Br r.val)) :
    KRVStar (Vr r.val a) →+ Germ r :=
  (DirectSum.toAddMonoid (spreadDeg r a h)).comp
    (gammaGroundRVGroupDirectSumEquiv (hc := ambient.hc) (ground := Vr r.val a)).toAddMonoidHom

/-- Value of `spreadStar` on a generator `rvClass U`. -/
theorem spreadStar_class (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) {k : ℕ}
    (U : RVObjectOver (Vr r.val a) k) :
    spreadStar r a h (rvClass U) = spread r (rebaseRV h U) := by
  unfold spreadStar AllExponent.Section2.rvClass
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    gammaGroundRVGroupDirectSumEquiv_class, DirectSum.toAddMonoid_of]
  unfold spreadDeg spreadKPlus
  rw [Algebra.GrothendieckAddGroup.lift_apply_of]
  exact PositiveAdditiveGrothendieck.lift_of _ _ U

/-- On the fiber `rowV r a X` of any labelled object `X`, `spreadStar` recovers the germ of
`labelledClass X`. -/
theorem spreadStar_row (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) {k : ℕ}
    (X : LabelledRVObject Λ k) :
    spreadStar r a h (rvClass (rowV r a X)) = germ r (labelledClass X) := by
  rw [spreadStar_class]
  obtain ⟨f⟩ := rowV_descend (r := r) (a := a) h X
  exact spread_spec r (rebaseRV h (rowV r a X)) X f.symm

/-- Additive extensionality for homomorphisms out of `KRVStar B`: two additive homomorphisms
agree iff they agree on all generators `rvClass U`. -/
theorem rvStar_addHom_ext {B : Base (M := 𝕌)} {G : Type*} [AddCommGroup G]
    {f g : KRVStar B →+ G}
    (h : ∀ (k : ℕ) (U : RVObjectOver B k), f (rvClass U) = g (rvClass U)) :
    f = g := by
  let eqv := gammaGroundRVGroupDirectSumEquiv (hc := ambient.hc) (ground := B)
  have he : f.comp eqv.symm.toAddMonoidHom = g.comp eqv.symm.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro k x
    change (f.comp (eqv.symm.toAddMonoidHom.comp (DirectSum.of _ k))) x =
      (g.comp (eqv.symm.toAddMonoidHom.comp (DirectSum.of _ k))) x
    congr 1
    apply Algebra.GrothendieckAddGroup.addHom_ext
    intro a
    obtain ⟨U, rfl⟩ := gammaGroundRVClass_surjective a
    have hU :
        eqv.symm (DirectSum.of _ k (Algebra.GrothendieckAddGroup.of (gammaGroundRVClass U))) =
          rvClass U := by
      apply eqv.injective
      rw [eqv.apply_symm_apply]
      exact (gammaGroundRVGroupDirectSumEquiv_class U).symm
    change f (eqv.symm (DirectSum.of _ k (Algebra.GrothendieckAddGroup.of (gammaGroundRVClass U)))) =
      g (eqv.symm (DirectSum.of _ k (Algebra.GrothendieckAddGroup.of (gammaGroundRVClass U))))
    rw [hU]
    exact h k U
  ext x
  have hx := DFunLike.congr_fun he (eqv x)
  simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    using hx

end AdditiveExtension

/-! ## Section 9.4: vanishing on all multiples of the principal element -/

section PrincipalRelation

variable {e : ℕ} {Λ : Labels e}

private theorem rvOneDomain_carrier (S : Set 𝕌) :
    (rvOneDomain S).carrier = {fun _ : Fin 1 => (1 : RV0U)} := by
  ext t
  constructor
  · rintro ⟨u, hu⟩
    funext i
    fin_cases i
    have h0 : (t 0).val = iRVOne := by
      have := congrFun hu 0
      rw [← this]
      rfl
    exact Subtype.ext (h0.trans RVOperations.one_val.symm)
  · intro ht
    refine ⟨⟨Fin.elim0, Set.mem_univ _⟩, ?_⟩
    funext i
    fin_cases i
    change (⟨iRVOne, _⟩ : RV0U) = t 0
    rw [Set.mem_singleton_iff.mp ht]
    exact Subtype.ext RVOperations.one_val.symm

private theorem rvClass_mul {B : Base (M := 𝕌)} {l k : ℕ}
    (V : RVObjectOver B l) (U : RVObjectOver B k) :
    rvClass V * rvClass U = rvClass (V.product U) := by
  unfold AllExponent.Section2.rvClass
  rw [Algebra.GrothendieckAddGroup.of_mul_of, gammaGroundRVSemiringClass_product]

private theorem principal_smul_germ_eq_zero (r : Λ) (z : Germ r) :
    (gammaGroundRVPrincipalElement ambient.hc S0_base - 1) • z = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (vanishing r) z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (pSubmodule Λ) y
  change (gammaGroundRVPrincipalElement ambient.hc S0_base - 1) •
    germ r (Submodule.Quotient.mk w) = 0
  rw [← map_smul, ← Submodule.Quotient.mk_smul]
  have hmem : (gammaGroundRVPrincipalElement ambient.hc S0_base - 1) • w ∈ pSubmodule Λ :=
    Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  rw [(Submodule.Quotient.mk_eq_zero (pSubmodule Λ)).mpr hmem, map_zero]

/-- `spreadStar` kills every multiple of `P − 1` in `K RV[*]_{Vr r a}`. -/
theorem spreadStar_principal (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) (x : KRVStar (Vr r.val a)) :
    spreadStar r a h ((gammaGroundRVPrincipalElement ambient.hc (Vr r.val a) - 1) * x) = 0 := by
  let B := Vr r.val a
  let f : KRVStar B →+ Germ r :=
    { toFun := fun y => spreadStar r a h ((gammaGroundRVPrincipalElement ambient.hc B - 1) * y)
      map_zero' := by rw [mul_zero, map_zero]
      map_add' := fun y₁ y₂ => by rw [mul_add, map_add] }
  suffices hf : f = 0 from DFunLike.congr_fun hf x
  apply rvStar_addHom_ext
  intro k U
  change spreadStar r a h ((gammaGroundRVPrincipalElement ambient.hc B - 1) * rvClass U) = 0
  let oneB : RVObjectOver B 1 :=
    GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := B) (rvOneObject B.real)
  let posB : RVObjectOver B 1 :=
    GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := B)
      (rvPositiveObject ambient.hc B.real)
  let oneS0 : RVObjectOver S0_base 1 :=
    GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := S0_base) (rvOneObject S0_base.real)
  let posS0 : RVObjectOver S0_base 1 :=
    GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := S0_base)
      (rvPositiveObject ambient.hc S0_base.real)
  have hP : gammaGroundRVPrincipalElement ambient.hc B = rvClass oneB - rvClass posB := rfl
  have hPS0 : gammaGroundRVPrincipalElement ambient.hc S0_base =
      rvClass oneS0 - rvClass posS0 := rfl
  rw [hP, sub_mul, sub_mul, one_mul, rvClass_mul, rvClass_mul, map_sub, map_sub,
    spreadStar_class, spreadStar_class, spreadStar_class]
  have hOneEq :
      (rebaseRV h (oneB.product U)).domain.carrier =
        ((extendRV r oneS0).product (rebaseRV h U)).domain.carrier := by
    ext t
    change t ∈ (gammaGroundRVProductDomain oneB.domain U.domain).carrier ↔
      t ∈ (gammaGroundRVProductDomain (extendRV r oneS0).domain (rebaseRV h U).domain).carrier
    rw [mem_gammaGroundRVProductDomain, mem_gammaGroundRVProductDomain]
    have hdom : oneB.domain.carrier = (extendRV r oneS0).domain.carrier := by
      change (rvOneDomain B.real).carrier = (rvOneDomain S0_base.real).carrier
      rw [rvOneDomain_carrier, rvOneDomain_carrier]
    simp only [hdom]
    rfl
  have hPosEq :
      (rebaseRV h (posB.product U)).domain.carrier =
        ((extendRV r posS0).product (rebaseRV h U)).domain.carrier := by
    ext t
    change t ∈ (gammaGroundRVProductDomain posB.domain U.domain).carrier ↔
      t ∈ (gammaGroundRVProductDomain (extendRV r posS0).domain (rebaseRV h U).domain).carrier
    rw [mem_gammaGroundRVProductDomain, mem_gammaGroundRVProductDomain]
    rfl
  have hOne : spread r (rebaseRV h (oneB.product U)) = rvClass oneS0 • spread r (rebaseRV h U) :=
    (spread_iso_invariant r _ _ (GammaGroundBijection.ofCarrierEq hOneEq)).trans
      (spread_scale r oneS0 (rebaseRV h U))
  have hPos : spread r (rebaseRV h (posB.product U)) = rvClass posS0 • spread r (rebaseRV h U) :=
    (spread_iso_invariant r _ _ (GammaGroundBijection.ofCarrierEq hPosEq)).trans
      (spread_scale r posS0 (rebaseRV h U))
  rw [hOne, hPos]
  have hcomb :
      rvClass oneS0 • spread r (rebaseRV h U) - rvClass posS0 • spread r (rebaseRV h U) -
          spread r (rebaseRV h U) =
        (gammaGroundRVPrincipalElement ambient.hc S0_base - 1) • spread r (rebaseRV h U) := by
    rw [hPS0, sub_smul, sub_smul, one_smul]
  rw [hcomb]
  exact principal_smul_germ_eq_zero r (spread r (rebaseRV h U))

end PrincipalRelation

/-! ## Section 9.5: vanishing on the kernel of `toModP` -/

section ModPKernel

variable {e : ℕ} {Λ : Labels e}

/-- If an ordinary class in `K RV[*]_{Vr r a}` vanishes in `KRVModP (Vr r.val a)`, then its image
under `spreadStar r a h` vanishes in `Germ r`. -/
theorem spreadStar_zero_of_modP (r : Λ) (a : Fin e → VFU)
    (h : RVTransfer (Vr r.val a) (Br r.val)) (x : KRVStar (Vr r.val a))
    (hx : toModP (Vr r.val a) x = 0) :
    spreadStar r a h x = 0 := by
  let B := Vr r.val a
  let φ : KRVStar B ≃+* RVOrdinaryRing.Ring B :=
    (Section3RVRingEquivalences.ordinary ambient.hc B).symm
  have hφ_mem : φ x ∈ RVOrdinaryPNormalization.pIdeal B := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := RVOrdinaryPNormalization.pIdeal B)).mp
    exact hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hφ_mem
  let y : KRVStar B := φ.symm c
  have hxy : x = (gammaGroundRVPrincipalElement ambient.hc B - 1) * y := by
    apply φ.injective
    rw [map_mul, map_sub, map_one, φ.apply_symm_apply]
    have hP : φ (gammaGroundRVPrincipalElement ambient.hc B) =
        RVOrdinaryPNormalization.pClass B :=
      nativePrincipal_chart_class ambient.hc B
    rw [hP, hc]
  rw [hxy]
  exact spreadStar_principal r a h y

end ModPKernel

end AllExponent.Section4
