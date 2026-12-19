import AllExponentSection3.Homogeneous
import Section7.FieldConstructibility

/-! # Section 3: the residue factors of Lemma 3.3 are constructible over `ℂ`

Lemma 3.3 (a) asks the residue factor `Z` of each piece to be a constructible subset of a residue
torus `(𝕂^×)^{n'}` defined over `ℂ`. `Homogeneous` gives a factor `Z` definable over `ℂ` (also with
rational value parameters); this file proves that such a set is constructible over `ℂ`.

* `complex_mem_valuationSubring`, `cRes`: the complex numbers lie in the valuation ring of
  `VF(𝕌)`, and `cRes : ℂ →+* 𝕂` is the residue map on them; `residueRV_cRes`: in `RV₀`, the
  residue of `c` is `rv(c)`.
* `IsConstructibleOverC Z`: `Z ⊆ (RV^×)^m` lies in the residue torus `(𝕂^×)^m` and is a finite
  Boolean combination of zero sets of complex polynomials, written in normal form: there are
  `F_1, …, F_s ∈ ℂ[X_1, …, X_m]` and a family `𝒮` of subsets of `{1, …, s}` such that a point
  `x ∈ (𝕂^×)^m` lies in `Z` if and only if `{j : F_j(x) = 0} ∈ 𝒮`.
* `lemma_3_3_constructible`: a subset of the residue torus definable over `ℂ` is constructible
  over `ℂ`. `HomogeneousPiece.Z_constructible`: the residue factor of every piece of Lemma 3.3,
  over `ℂ` or with rational value parameters, is constructible over `ℂ`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AllExponent.Section3

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 (𝕌 VFU RV0U GammaU S0_base ratVal)

/-- A complex number lies in the valuation ring of `VF(𝕌)`. -/
theorem complex_mem_valuationSubring (c : ℂ) :
    DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c ∈
      (Values.presentationValuation (M := 𝕌)).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff]
  have h : VFValued.predV
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) 1 := by
    rw [Values.vf_pred_iff_gamma_le, map_one]
    exact Milnor.complex_value_ge ambient c
  simpa only [map_one] using (Values.presentation_compatible _ _).mp h

/-- The residue map `ℂ → 𝕂`, `c ↦ res(c)`, on the complex numbers in `VF(𝕌)`. -/
def cRes : ℂ →+* RVResidueField 𝕌 :=
  (IsLocalRing.residue (Values.presentationValuation (M := 𝕌)).valuationSubring).comp
    ((DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).codRestrict
      (Values.presentationValuation (M := 𝕌)).valuationSubring complex_mem_valuationSubring)

/-- The residue of a complex number `c`, seen in `RV₀`, is the leading term `rv(c)`. -/
theorem residueRV_cRes (c : ℂ) :
    SpecialTransformations.Section4.ResiduePurity.residueRV (cRes c) =
      rvU (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) := by
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, map_zero, SpecialTransformations.Section4.ResiduePurity.residueRV_zero]
    change (0 : CanonicalRV.RVSort 𝕌) = CanonicalRV.encodedRv (0 : VFU)
    rw [ValuedModelMap.encodedRv_zero, RVOperations.zeroRV_eq]
  · have hval : Values.presentationValuation
        (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) = 1 := by
      have hle : Values.presentationValuation
          (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) ≤ 1 :=
        (Valuation.mem_valuationSubring_iff _ _).mp (complex_mem_valuationSubring c)
      have hge : 1 ≤ Values.presentationValuation
          (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) := by
        have hp : VFValued.predV 1
            (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) := by
          rw [Values.vf_pred_iff_gamma_le, map_one, Milnor.complex_value ambient c hc]
        simpa only [map_one] using (Values.presentation_compatible _ _).mp hp
      exact le_antisymm hle hge
    change CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible
        (IsLocalRing.residue (Values.presentationValuation (M := 𝕌)).valuationSubring
          ⟨DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c,
            complex_mem_valuationSubring c⟩) =
      CanonicalRV.encodedRv
        (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c)
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction]
    simp only [hval, ↓reduceIte]

/-- `Z ⊆ (RV^×)^m` is a constructible subset of the residue torus `(𝕂^×)^m` defined over `ℂ`:
`Z` lies in the residue torus, and there are complex polynomials `F_1, …, F_s` and a family `𝒮` of
subsets of `{1, …, s}` such that a point `x ∈ (𝕂^×)^m` (seen in `(RV^×)^m`) lies in `Z` if and only
if the set of `j` with `F_j(x) = 0` belongs to `𝒮`. -/
def IsConstructibleOverC {m : ℕ} (Z : Set (Fin m → RVU)) : Prop :=
  Z ⊆ residueTorus m ∧
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin m) ℂ) (𝒮 : Set (Set (Fin s))),
      ∀ x : Fin m → (RVResidueField 𝕌)ˣ,
        (fun i => residueUnitToRV (x i)) ∈ Z ↔
          {j | MvPolynomial.eval₂ cRes (fun i => (x i : RVResidueField 𝕌)) (F j) = 0} ∈ 𝒮

private theorem residueParameterField_ambient_exists_cRes
    (a : SpecialTransformations.Section4.ResiduePurity.residueParameterField ambient.G.real) :
    ∃ c : ℂ, cRes c = a.val := by
  by_cases ha0 : a.val = 0
  · exact ⟨0, by rw [map_zero, ha0]⟩
  · have hmem : (SpecialTransformations.Section4.ResiduePurity.residueRV a.val).val ∈
        (DiamondIntegral.Section5.vfFieldSubstructure ambient.hc
          (DiamondIntegral.Section5.PuiseuxOriginal.ambientLaurentSubfield ambient.e) : Set 𝕌) := by
      rw [DiamondIntegral.Section5.PuiseuxOriginal.ambientLaurent_carrier ambient.e ambient.hc]
      have hB := ambient.hB
      simp only [GammaGroundContext.base] at hB
      rw [← hB]
      exact a.property
    obtain ⟨x, hx, hxc⟩ := (DiamondIntegral.Section5.vfFieldCarrier_rv _ _).mp hmem
    obtain ⟨f, -, rfl⟩ := (Subfield.mem_map
      (f := DiamondIntegral.Section5.PuiseuxOriginal.ambientPuiseuxFieldHom ambient.e)).mp hx
    have hrv0 : SpecialTransformations.Section4.ResiduePurity.residueRV a.val ≠ 0 := by
      intro h
      apply ha0
      apply SpecialTransformations.Section4.ResiduePurity.residueRV_injective
      exact h.trans SpecialTransformations.Section4.ResiduePurity.residueRV_zero.symm
    have hf0 : f ≠ 0 := by
      rintro rfl
      apply hrv0
      rw [← hxc, map_zero]
      exact (ValuedModelMap.encodedRv_zero (M := 𝕌)).trans (Subtype.ext RVOperations.zero_val.symm)
    have hval1 : Values.vrv (SpecialTransformations.Section4.ResiduePurity.residueRV a.val) =
        (1 : GammaU).val := by
      let u : (RVResidueField 𝕌)ˣ := Units.mk0 a.val ha0
      have hu : (residueUnitToRV u : CanonicalRV.RVSort 𝕌) =
          SpecialTransformations.Section4.ResiduePurity.residueRV a.val := rfl
      rw [← hu]
      exact congrArg Subtype.val (residueUnitToRV_value_one u)
    have hgam := DiamondIntegral.Section8.PuiseuxValues.gamma_of_ambient ambient f hf0 1 (by
      rw [← hval1, ← hxc]; rfl)
    have hord : (f : HahnSeries ℚ ℂ).order = 0 := by
      have hi := congrArg DiamondIntegral.Section8.GammaCells.ι hgam
      rw [DiamondIntegral.Section8.GammaCells.ι_one,
        DiamondIntegral.Section8.GammaCells.ι_qpow] at hi
      have ht0 : DiamondIntegral.Section8.GammaCells.ι AllExponent.Section2.tVal ≠ 0 := by
        have hlt := DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient
        have hlt' : (0 : DiamondIntegral.Section8.GammaCells.Hull GammaU) <
            DiamondIntegral.Section8.GammaCells.ι AllExponent.Section2.tVal := by
          rw [← DiamondIntegral.Section8.GammaCells.ι_one,
            DiamondIntegral.Section8.GammaCells.ι_lt_iff]
          exact hlt
        exact hlt'.ne'
      exact (smul_eq_zero.mp hi.symm).resolve_right ht0
    let c : ℂ := (f : HahnSeries ℚ ℂ).leadingCoeff
    have hc0 : c ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr
        (DiamondIntegral.Section5.puiseuxUnit_coe_ne_zero (Units.mk0 f hf0))
    have hrvf : DiamondIntegral.Section5.PuiseuxOriginal.rvOfField f =
        DiamondIntegral.Section5.PuiseuxOriginal.rvOfField
          (DiamondIntegral.Section5.puiseuxConstant c) := by
      rw [DiamondIntegral.Section5.PuiseuxOriginal.normal_constant c,
        DiamondIntegral.Section5.PuiseuxOriginal.rvOfField, RVCalc.rv_of_ne hf0,
        DiamondIntegral.Section5.PuiseuxOriginal.residueLift]
      simp only [hc0, ↓reduceDIte]
      change some (DiamondIntegral.Section5.puiseuxUnitLeadingTerm (Units.mk0 f hf0)) = _
      congr 1
      apply Prod.ext
      · change Multiplicative.ofAdd (f : HahnSeries ℚ ℂ).order = 1
        rw [hord]; rfl
      · exact Units.ext rfl
    have heq : SpecialTransformations.Section4.ResiduePurity.residueRV a.val =
        rvU (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c) := by
      apply Subtype.ext
      rw [← hxc, DiamondIntegral.Section5.PuiseuxOriginal.ambientPuiseux_rv_val ambient.e f, hrvf]
      exact (DiamondIntegral.Section5.PuiseuxOriginal.ambientPuiseux_rv_val ambient.e
        (DiamondIntegral.Section5.puiseuxConstant c)).symm
    refine ⟨c, ?_⟩
    apply SpecialTransformations.Section4.ResiduePurity.residueRV_injective
    rw [residueRV_cRes, heq]

section RingQE

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem bounded_formula_of_definable {L : Language} {T : Type} [L.Structure T]
    {S : Set T} {n : ℕ} {A : Set (Fin n → T)} (hA : S.Definable L A) :
    ∃ φ : L.BoundedFormula S n, ∀ x, φ.Realize Subtype.val x ↔ x ∈ A := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  refine ⟨BoundedFormula.relabel id φ, ?_⟩
  intro x
  rw [BoundedFormula.realize_relabel]
  have hv : Sum.elim (Subtype.val : S → T) (x ∘ Fin.castAdd 0) ∘ id =
      Sum.elim (Subtype.val : S → T) x := by
    funext u
    cases u <;> rfl
  have hx : (x ∘ Fin.natAdd n : Fin 0 → T) = default := Subsingleton.elim _ _
  rw [hv, hx]
  change φ.Realize (Sum.elim Subtype.val x) ↔ x ∈ A
  exact (Iff.of_eq (congrArg (fun U => x ∈ U) hφ)).symm

private theorem qf_ring_zero_pattern {K : Type} [Field K] (E : Subfield K) {n : ℕ}
    (φ : Language.ring.BoundedFormula E n) (hq : φ.IsQF) :
    ∃ (s : ℕ) (P : Fin s → MvPolynomial (Fin n) E),
      ∀ a b : Fin n → K,
        (∀ j, MvPolynomial.eval₂ E.subtype a (P j) = 0 ↔
          MvPolynomial.eval₂ E.subtype b (P j) = 0) →
        (φ.Realize E.subtype a ↔ φ.Realize E.subtype b) := by
  induction hq with
  | falsum => exact ⟨0, Fin.elim0, fun _ _ _ => Iff.rfl⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t u =>
      refine ⟨1, fun _ => SpecialTransformations.Section7.ringTermPolynomial E t -
        SpecialTransformations.Section7.ringTermPolynomial E u, ?_⟩
      intro a b h
      have h0 := h 0
      simp only [MvPolynomial.eval₂_sub,
        SpecialTransformations.Section7.eval_ringTermPolynomial, sub_eq_zero] at h0
      exact h0
    | rel r ts => cases r
  | @imp φ ψ hφ hψ ihφ ihψ =>
    obtain ⟨s₁, P₁, h₁⟩ := ihφ
    obtain ⟨s₂, P₂, h₂⟩ := ihψ
    refine ⟨s₁ + s₂, Fin.addCases P₁ P₂, ?_⟩
    intro a b h
    have hφab : φ.Realize E.subtype a ↔ φ.Realize E.subtype b := by
      apply h₁
      intro j
      simpa [Fin.addCases_left] using h (Fin.castAdd s₂ j)
    have hψab : ψ.Realize E.subtype a ↔ ψ.Realize E.subtype b := by
      apply h₂
      intro j
      simpa [Fin.addCases_right] using h (Fin.natAdd s₁ j)
    simp only [BoundedFormula.realize_imp, hφab, hψab]

private theorem field_definable_zero_pattern {K : Type} [Field K] [IsAlgClosed K]
    (E : Subfield K) {n : ℕ} (D : Set (Fin n → K))
    (hD : SpecialTransformations.Section4.ResiduePurity.Relative.Def E D) :
    ∃ (s : ℕ) (P : Fin s → MvPolynomial (Fin n) E),
      ∀ a b : Fin n → K,
        (∀ j, MvPolynomial.eval₂ E.subtype a (P j) = 0 ↔
          MvPolynomial.eval₂ E.subtype b (P j) = 0) →
        (a ∈ D ↔ b ∈ D) := by
  obtain ⟨φ, hφ⟩ := bounded_formula_of_definable hD
  obtain ⟨ψ, hq, heq⟩ := ProvedACFExtension.fullQE E n φ
  obtain ⟨s, P, hP⟩ := qf_ring_zero_pattern E ψ hq
  refine ⟨s, P, ?_⟩
  intro a b hab
  exact (hφ a).symm.trans ((heq K inferInstance E.subtype a).trans
    ((hP a b hab).trans ((heq K inferInstance E.subtype b).symm.trans (hφ b))))

end RingQE

/-- **Lemma 3.3 (a), constructibility.** A subset of the residue torus `(𝕂^×)^m` definable over
`ℂ` is constructible over `ℂ`. -/
theorem lemma_3_3_constructible {m : ℕ}
    (Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m))
    (hZ : Z.carrier ⊆ residueTorus m) :
    IsConstructibleOverC Z.carrier := by
  refine ⟨hZ, ?_⟩
  have hC : DefinableOverBase C_base (fun _ => .rv) (rvUnitValues '' Z.carrier) :=
    (gammaGroundRVUnit_definable_iff Z.carrier).mp Z.definable
  have hrawC : (Remark815.CC ambient).Definable LRV (rvUnitValues '' Z.carrier) :=
    definableOverBase_emptyGamma_raw hC
  have hraw : (ambient.G.real : Set 𝕌).Definable LRV (rvUnitValues '' Z.carrier) :=
    hrawC.mono (Remark815.CC_sub_real ambient)
  let A_car : Set (Fin m → CanonicalRV.RVSort 𝕌) :=
    (fun (x : Fin m → RVU) (i : Fin m) => (x i : CanonicalRV.RVSort 𝕌)) '' Z.carrier
  have hpre : (rawRVSpace (M := 𝕌) m).preimage A_car = rvUnitValues '' Z.carrier := by
    ext z
    constructor
    · rintro ⟨⟨r, rfl⟩, ⟨x, hx, hrx⟩⟩
      refine ⟨x, hx, ?_⟩
      have hr : r = fun i => (x i : CanonicalRV.RVSort 𝕌) := by
        simpa [decode_rvValues] using hrx.symm
      rw [hr]; rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨fun i => (x i : CanonicalRV.RVSort 𝕌), rfl⟩, x, hx, ?_⟩
      exact (decode_rvValues (fun i => (x i : CanonicalRV.RVSort 𝕌))).symm
  let A : DefSet (rawRVSpace (M := 𝕌) m) (ambient.G.real : Set 𝕌) :=
    ⟨A_car, by
      change (ambient.G.real : Set 𝕌).Definable LRV ((rawRVSpace m).preimage A_car)
      rw [hpre]
      exact hraw⟩
  let E := SpecialTransformations.Section4.ResiduePurity.residueParameterField ambient.G.real
  let s1 : Fin m → CanonicalRV.RVSort 𝕌 := fun _ => 1
  have hs1 (i : Fin m) : s1 i ∈
      SpecialTransformations.Section4.ResiduePurity.extendedCoefficients ambient.G.real E := by
    apply SpecialTransformations.Section4.ResiduePurity.extendedCoefficients_base ambient.G.real E
    change (1 : CanonicalRV.RVSort 𝕌).val ∈ ambient.G.real
    rw [RVOperations.one_val]
    exact SubstructureRVGroup.rvOne_mem ambient.G.real
  let A' : DefSet (rawRVSpace (M := 𝕌) m)
      (SpecialTransformations.Section4.ResiduePurity.residueExtendedBase ambient.G.real E) :=
    A.extend Set.subset_union_left
  have hD := SpecialTransformations.Section4.ResiduePurity.normalizedResidueSet_definable
    ambient.hc ambient.G.real E le_rfl A' s1 hs1
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : IsAlgClosed (RVResidueField 𝕌) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  obtain ⟨s, P, hP⟩ := field_definable_zero_pattern E _ hD
  have hmem_iff : ∀ x : Fin m → (RVResidueField 𝕌)ˣ,
      (fun i => (x i : RVResidueField 𝕌)) ∈
          SpecialTransformations.Section4.ResiduePurity.normalizedResidueSet A' s1 ↔
        (fun i => residueUnitToRV (x i)) ∈ Z.carrier := by
    intro x
    change (SpecialTransformations.Section4.ResiduePurity.residueScale s1
        (fun i => (x i : RVResidueField 𝕌)) ∈ A'.carrier ∧
      SpecialTransformations.Section4.ResiduePurity.residueZeroPattern s1
        (fun i => (x i : RVResidueField 𝕌))) ↔ _
    have hscale : SpecialTransformations.Section4.ResiduePurity.residueScale s1
        (fun i => (x i : RVResidueField 𝕌)) =
        fun i => (residueUnitToRV (x i) : CanonicalRV.RVSort 𝕌) := by
      funext i
      change (1 : CanonicalRV.RVSort 𝕌) *
        SpecialTransformations.Section4.ResiduePurity.residueRV (x i : RVResidueField 𝕌) = _
      rw [one_mul]
      rfl
    have hzero : SpecialTransformations.Section4.ResiduePurity.residueZeroPattern s1
        (fun i => (x i : RVResidueField 𝕌)) := by
      intro i hi
      exact (one_ne_zero hi).elim
    rw [hscale, and_iff_left hzero]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hzeq : z = fun i => residueUnitToRV (x i) := by
        funext i
        exact Units.ext (congrFun hzx i)
      rwa [← hzeq]
    · intro hx
      exact ⟨fun i => residueUnitToRV (x i), hx, rfl⟩
  let liftE : E → ℂ := fun e => Classical.choose (residueParameterField_ambient_exists_cRes e)
  have hliftE : ∀ e : E, cRes (liftE e) = e.val :=
    fun e => Classical.choose_spec (residueParameterField_ambient_exists_cRes e)
  let liftEHom : E →+* ℂ :=
    { toFun := liftE
      map_one' := cRes.injective (by rw [hliftE, map_one]; rfl)
      map_mul' := fun x y => cRes.injective (by rw [hliftE, map_mul, hliftE, hliftE]; rfl)
      map_zero' := cRes.injective (by rw [hliftE, map_zero]; rfl)
      map_add' := fun x y => cRes.injective (by rw [hliftE, map_add, hliftE, hliftE]; rfl) }
  have hcomp : cRes.comp liftEHom = E.subtype := RingHom.ext hliftE
  let F : Fin s → MvPolynomial (Fin m) ℂ := fun j => MvPolynomial.map liftEHom (P j)
  have heval : ∀ (a : Fin m → RVResidueField 𝕌) (j : Fin s),
      MvPolynomial.eval₂ cRes a (F j) = MvPolynomial.eval₂ E.subtype a (P j) := by
    intro a j
    change MvPolynomial.eval₂ cRes a (MvPolynomial.map liftEHom (P j)) = _
    rw [MvPolynomial.eval₂_map, hcomp]
  let 𝒮 : Set (Set (Fin s)) :=
    {T | ∃ y : Fin m → (RVResidueField 𝕌)ˣ,
      {j | MvPolynomial.eval₂ cRes (fun i => (y i : RVResidueField 𝕌)) (F j) = 0} = T ∧
        (fun i => residueUnitToRV (y i)) ∈ Z.carrier}
  refine ⟨s, F, 𝒮, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨x, rfl, hx⟩
  · rintro ⟨y, hyT, hyZ⟩
    have hpat : ∀ j,
        MvPolynomial.eval₂ E.subtype (fun i => (x i : RVResidueField 𝕌)) (P j) = 0 ↔
          MvPolynomial.eval₂ E.subtype (fun i => (y i : RVResidueField 𝕌)) (P j) = 0 := by
      intro j
      rw [← heval, ← heval]
      exact (Set.ext_iff.mp hyT j).symm
    exact (hmem_iff x).mp ((hP _ _ hpat).mpr ((hmem_iff y).mpr hyZ))

/-- The residue factor `Z` of a piece of Lemma 3.3, over `ℂ` or with rational value parameters,
is a constructible subset of the residue torus defined over `ℂ`. -/
theorem HomogeneousPiece.Z_constructible {B : Base (M := 𝕌)} {N : ℕ} (P : HomogeneousPiece B N) :
    IsConstructibleOverC P.Z.carrier :=
  lemma_3_3_constructible P.Z P.Z_subset

end AllExponent.Section3
