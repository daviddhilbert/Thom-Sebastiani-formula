import «section 8».ClosedStatements
import «section 8».TruncClasses
import «section 8».ThetaBridge
import FubiniTheorems.Decomposition.MonomialMatrixForm
import FubiniTheorems.Fubini.NativeMonomialEvaluation
import FubiniTheorems.Fubini.NativeRVObjectEvaluation
import FubiniTheorems.Fubini.NativeRVGroundTransfer
import FubiniTheorems.Fubini.NativeVFGroundTransfer
import FubiniTheorems.Prerequisites.Euler.GammaBijectiveRelations
import FubiniTheorems.Prerequisites.Euler.GammaCounterweightedRay
import FubiniTheorems.Prerequisites.Euler.Section3RVRingEquivalences
import HilbertMathlib.Foundation.Euler.EulerIntervals

/-! # Section 2.1 and the maps of Section 2.2: the ground, the tube, `∫`, `𝔼_b`, `χ_b`, `Θ`, `Vol`

The paper works in a sufficiently saturated, strongly homogeneous elementary extension `𝕌` of the
complex Puiseux series field (`DiamondIntegral.Section8.Closed.ambient`), in the language with the
sorts `VF` and `RV` and no cross-section of the valuation.

* The ground is `𝕊 = ℂ((t))` (`S_base`, the base of `ambient.G`). Every rational value
  `q = q · v(t)` is definable over `𝕊` (`ratVal_definable_S`), and `rv(t) ∈ RV(𝕊)`
  (`rv_t_definable_S`).
* The smaller base `𝕊₀ = ℂ ∪ ℚ` of Fichou–Yin, Section 5 (`S0_base`): complex numbers in `VF` and
  rational values in `Γ`. A set definable over `𝕊₀` is definable over `𝕊` (`definable_S_of_S0`).
* The tube `𝔪^d` of the origin of `𝔸^d` (`affineTube`) and the tube `X(𝔪)` of the origin of an
  affine variety `X = V(F) ⊆ 𝔸^n` (`varietyTube`); an étale chart identifies `X(𝔪)` with `𝔪^d`
  by `x ↦ q(x)` (`varietyTube_etale_bijection`, `varietyTube_etale_bijection_apply`), under
  diamond-integral's hypothesis `Milnor.EtaleChart`, which packages the conclusion of the
  multivariable Hensel lemma of Forey–Yin, §8.2.
* The maps of Section 2.2 over a ground context `C` (in the paper `C = 𝕊`): the integral
  `hkIntegral C : K VF_* → K RV[*] / (P − 1)`, the bounded retraction
  `Eb C : K RV[*] / (P − 1) → !K RES`, the bounded Euler characteristic `chi_b C`, and over `𝕊`
  the comparison `ThetaEquiv : !K RES ≃+* K^μ̂ Var_ℂ` and the motivic volume
  `Vol = Θ ∘ 𝔼_b ∘ ∫`.

The statements about them, equations (2.1)–(2.4), are in `AllExponentSection2.Integration`. -/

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
open DiamondIntegral.Section8.Closed (ambient)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ## Section 2.1: the ambient, the grounds `𝕊 = ℂ((t))` and `𝕊₀ = ℂ ∪ ℚ`, and the tube -/

/-- The carrier of the saturated, strongly homogeneous elementary extension `𝕌` of the complex
Puiseux series field. -/
abbrev 𝕌 : Type := ambient.N

/-- The valued field sort `VF(𝕌)`. -/
abbrev VFU : Type := Section2.VF 𝕌

/-- The sort `RV₀(𝕌) = RV(𝕌) ∪ {0}`. -/
abbrev RV0U : Type := Section2.RVInfinity 𝕌

/-- The value group `Γ(𝕌)`, written multiplicatively upstream and ordered as the paper's additive
valuation: `1` is `0`, and `1 < tVal` is `v(t) = 1 > 0`. -/
abbrev GammaU : Type := Values.Gamma (M := 𝕌)

/-- The uniformizer `t ∈ ℂ((t)) ⊆ VF(𝕌)`. -/
abbrev tElem : VFU := Milnor.tN ambient

/-- The value `v(t) ∈ Γ(𝕌)`, which the paper normalizes to `1`. -/
abbrev tVal : GammaU := uniformizerValue ambient

/-- The rational value `q · v(t) ∈ Γ(𝕌)`, which the paper writes `q`. -/
abbrev ratVal (q : ℚ) : GammaU := qpow tVal q

theorem ratVal_one : ratVal 1 = tVal := by
  simpa using qpow_intCast tVal 1

/-- The ground context `𝕊 = ℂ((t))`. -/
abbrev S_context : GammaGroundContext 𝕌 := ambient.G

/-- The ground `𝕊 = ℂ((t))` as a base of parameters. -/
abbrev S_base : Base (M := 𝕌) := S_context.base

/-- Every rational number `q` is definable over `𝕊`, as the unique solution of `Nγ = a v(t)`. -/
theorem ratVal_definable_S (q : ℚ) :
    GammaDefinableClosureAtBase (PuiseuxValues.base ambient) (ratVal q) :=
  PuiseuxValues.qpow_definable ambient q

/-- `rv(t) ∈ RV(𝕊)`. -/
theorem rv_t_definable_S : DefinableClosureAtBase S_base .rv (iRv tElem.val) :=
  Remark815.rvt_closure ambient

/-- The smaller base `𝕊₀ = ℂ ∪ ℚ` of Fichou–Yin, Section 5: the complex numbers in the sort `VF`
and the rational numbers `q · v(t)` in the imaginary sort `Γ`. -/
def S0_base : Base (M := 𝕌) := ⟨Remark815.CC ambient, Set.range ratVal⟩

/-- A set definable over `𝕊₀` is definable over `𝕊`. -/
theorem definable_S_of_S0 {n : ℕ} (sn : Fin n → SortTag) (A : Set (Fin n → 𝕌))
    (hA : DefinableOverBase S0_base sn A) :
    DefinableOverBase S_base sn A := by
  have hreal : S0_base.real ⊆ S_base.real := Remark815.CC_sub_real ambient
  have hgamma : ∀ γ ∈ S0_base.gamma, GammaDefinableClosureAtBase S_base γ := by
    rintro γ ⟨q, rfl⟩
    exact (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)
  exact hA.eliminate_definable_params
    (fun a ha => (subset_closureBase S_base).1 (hreal ha)) hgamma

private theorem rawMaximalIdeal_definable (S : Set 𝕌) :
    S.Definable₁ LRV (SpecialTransformations.Section8.rawOpenBall
      (0 : VFType (M := 𝕌)).val (1 : VFType (M := 𝕌)).val) := by
  let F (z : Fin 1 → 𝕌) : Fin 3 → 𝕌 :=
    ![(0 : VFType (M := 𝕌)).val, (1 : VFType (M := 𝕌)).val, z 0]
  have hz : S.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (0 : VFType (M := 𝕌)).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfZero)).comp
      (show S.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => Fin.elim0) from fun j => j.elim0)
  have ho : S.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (1 : VFType (M := 𝕌)).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfOne)).comp
      (show S.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => Fin.elim0) from fun j => j.elim0)
  have hF : S.DefinableMap LRV F := by
    intro i
    fin_cases i
    · exact hz
    · exact ho
    · exact Set.DefinableFun.proj LRV
  change S.Definable LRV {z : Fin 1 → 𝕌 | z 0 ∈ SpecialTransformations.Section8.rawOpenBall
    (0 : VFType (M := 𝕌)).val (1 : VFType (M := 𝕌)).val}
  convert (OpenBallCodes.membership_raw_definable S).preimage_map hF using 1
  ext z
  have hinit : Fin.init (F z) = ![(0 : VFType (M := 𝕌)).val, (1 : VFType (M := 𝕌)).val] := by
    funext i
    fin_cases i <;> rfl
  change z 0 ∈ SpecialTransformations.Section8.rawOpenBall
      (0 : VFType (M := 𝕌)).val (1 : VFType (M := 𝕌)).val ↔
    F z (Fin.last 2) ∈ OpenBallCodes.rawBall (Fin.init (F z))
  rw [hinit]
  rfl

private theorem affineTubeCodes_definable (S : Set 𝕌) (d : ℕ) :
    S.Definable LRV {z : Fin d ⊕ Fin 0 → 𝕌 | ∀ i, z (.inl i) ∈
      SpecialTransformations.Section8.rawOpenBall
        (0 : VFType (M := 𝕌)).val (1 : VFType (M := 𝕌)).val} := by
  have heach (i : Fin d) :=
    (rawMaximalIdeal_definable S).preimage_comp (fun _ : Fin 1 => (Sum.inl i : Fin d ⊕ Fin 0))
  convert Set.definable_iInter_of_finite heach using 1
  ext z
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rfl

private theorem polyCode_zero_definable_of_CC {S : Set 𝕌} (hC : Remark815.CC ambient ⊆ S)
    {n : ℕ} (g : MvPolynomial (Fin n) ℂ) :
    S.Definable LRV {z : Fin n ⊕ Fin 0 → 𝕌 |
      SpecialTransformations.Section5.mvPolynomialCode (Milnor.fN ambient g) z =
        (0 : VFType (M := 𝕌)).val} := by
  have hp := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) (S := S)
    (Milnor.fN ambient g) (fun c => hC (Remark815.CC_coeff ambient g c))
  change @Set.DefinableFun 𝕌 LRV (CanonicalStructure.normalize (M := 𝕌)) (Fin n ⊕ Fin 0) S
    (SpecialTransformations.Section5.mvPolynomialCode (m := 0) (Milnor.fN ambient g)) at hp
  rw [SpecialTransformations.Section4.canonical_normalize_eq ambient.hc] at hp
  have h0 : S.DefinableFun LRV (fun _ : Fin n ⊕ Fin 0 → 𝕌 => (0 : VFType (M := 𝕌)).val) :=
    LRV.definableFun_const _ (hC (Remark815.CC_zero ambient))
  convert hp.ofPred_eq h0 using 1

/-- The tube `𝔪^d` of the origin of `𝔸^d`, a set definable over any base. -/
def affineTube (B : Base (M := 𝕌)) (d : ℕ) :
    GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) d 0) where
  carrier := {p | ∀ i : Fin d, 1 < Values.vfValueHom (p.1 i)}
  definable := by
    refine GammaGroundDefinable.of_real ?_
    convert DiamondIntegral.Section6.mixedValues_preimage_definable _
      (affineTubeCodes_definable B.real d) using 1
    ext p
    exact forall_congr' fun i => (Milnor.mem_ball_iff ambient (p.1 i)).symm

/-- The tube `X(𝔪) = {x ∈ 𝔪^n : F_j(x) = 0}` of the origin of the affine variety
`X = V(F) ⊆ 𝔸^n`, definable over any base containing `ℂ`. -/
def varietyTube (B : Base (M := 𝕌)) (_hC : Remark815.CC ambient ⊆ B.real)
    {n k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) :
    GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {p | p.1 ∈ Milnor.tube ambient F}
  definable := by
    refine GammaGroundDefinable.of_real ?_
    have hF : B.real.Definable LRV {z : Fin n ⊕ Fin 0 → 𝕌 | ∀ j,
        SpecialTransformations.Section5.mvPolynomialCode (Milnor.fN ambient (F j)) z =
          (0 : VFType (M := 𝕌)).val} := by
      convert Set.definable_iInter_of_finite
        (fun j => polyCode_zero_definable_of_CC _hC (F j)) using 1
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    have hcodes := (affineTubeCodes_definable B.real n).inter hF
    convert DiamondIntegral.Section6.mixedValues_preimage_definable _ hcodes using 1
    ext p
    have hcode (j : Fin k) :=
      SpecialTransformations.Section5.mvPolynomialCode_eq (Milnor.fN ambient (F j))
        (mixedValues p) p.1 (fun _ => rfl)
    simp only [Milnor.tube, Set.mem_inter_iff, Set.mem_ofPred_eq, hcode]
    constructor
    · rintro ⟨hb, hz⟩
      exact ⟨fun i => (Milnor.mem_ball_iff ambient (p.1 i)).mpr (hb i),
        fun j => congrArg Subtype.val (hz j)⟩
    · rintro ⟨hb, hz⟩
      exact ⟨fun i => (Milnor.mem_ball_iff ambient (p.1 i)).mp (hb i),
        fun j => Subtype.ext (hz j)⟩

/-- An étale chart `q` at the origin identifies `X(𝔪)` with `𝔪^d` by a definable bijection
(Forey–Yin, §8.2; the hypothesis `Milnor.EtaleChart` is the conclusion of the multivariable Hensel
lemma, as in diamond-integral). -/
def varietyTube_etale_bijection (B : Base (M := 𝕌)) (hC : Remark815.CC ambient ⊆ B.real)
    {n d k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (q : Fin d → MvPolynomial (Fin n) ℂ)
    (_hq : Milnor.EtaleChart ambient F q) :
    GammaGroundBijection (varietyTube B hC F) (affineTube B d) := by
  let f : GammaGroundMap (varietyTube B hC F) (affineTube B d) :=
    (nativeVFPolynomialMap (varietyTube B hC F) (fun i => Milnor.fN ambient (q i))
      (fun i c => hC (Remark815.CC_coeff ambient (q i) c))).corestrict
      (fun a i => Milnor.poly_maximal ambient (q i) (_hq.zero i) a.property.1)
  refine ⟨f, ?_, ?_⟩
  · intro a a' ha
    have hchart : Milnor.chartMap ambient q a.val.1 = Milnor.chartMap ambient q a'.val.1 :=
      congrArg (fun x => x.val.1) ha
    refine Subtype.ext (Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _))
    by_contra hne
    have hsub : a.val.1 j - a'.val.1 j ≠ 0 := sub_ne_zero.mpr hne
    let γ : Values.Gamma (M := 𝕌) := ⟨Values.vfValueHom (a.val.1 j - a'.val.1 j), by
      rw [Values.infinity_eq_zero]
      exact (map_ne_zero _).mpr hsub⟩
    have hlt := _hq.lipschitz a.val.1 a.property a'.val.1 a'.property γ (fun i => by
      rw [congrFun hchart i, sub_self]
      exact SpecialTransformations.Section9.gamma_lt_value_zero γ) j
    exact lt_irrefl _ hlt
  · intro b
    obtain ⟨y, hy, hqy⟩ := _hq.surj b.val.1 b.property
    refine ⟨⟨(y, Fin.elim0), hy⟩, Subtype.ext (Prod.ext hqy (Subsingleton.elim _ _))⟩

/-- The bijection `varietyTube_etale_bijection` is the chart `x ↦ q(x)`. -/
theorem varietyTube_etale_bijection_apply (B : Base (M := 𝕌)) (hC : Remark815.CC ambient ⊆ B.real)
    {n d k : ℕ} (F : Fin k → MvPolynomial (Fin n) ℂ) (q : Fin d → MvPolynomial (Fin n) ℂ)
    (hq : Milnor.EtaleChart ambient F q) (a : varietyTube B hC F) :
    ((varietyTube_etale_bijection B hC F q hq).map a).val.1 = Milnor.chartMap ambient q a.val.1 :=
  rfl

/-! ## The maps of Section 2.2 -/

/-- Objects of `VF_*` over a base `B`: definable subsets of `VF^n × RV₀^m` with finite fibers over
`VF^n`. -/
abbrev VFStarObject (B : Base (M := 𝕌)) := GammaGroundFiniteVFObject ambient.hc B

/-- The Grothendieck ring `K VF_*` over `B`. -/
abbrev KVFStar (B : Base (M := 𝕌)) := GammaGroundVFGrothendieckRing ambient.hc B

/-- The class `[A] ∈ K VF_*`. -/
def vfClass {B : Base (M := 𝕌)} (A : VFStarObject B) : KVFStar B :=
  Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass A)

/-- A definable subset of `VF^n` over `𝕊`, as an object of `VF_*`. -/
def vfSetObject {n : ℕ} (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)) :
    VFStarObject S_base :=
  ⟨n, 0, D, fun _ => Set.toFinite _⟩

/-- Objects `(U, p)` of `RV[k]` over `B`: `U ⊆ RV₀^m` definable and `p : U → (RV^×)^k`
finite-to-one. Their morphisms are the definable bijections of the underlying sets. -/
abbrev RVObjectOver (B : Base (M := 𝕌)) (k : ℕ) := GammaGroundRVObject ambient.hc B k

/-- The lift `𝕃 U = {(u, y) : u ∈ U, rv(y) = p(u)}`, an object of `VF_*`. -/
abbrev liftRV {B : Base (M := 𝕌)} {k : ℕ} (X : RVObjectOver B k) : VFStarObject B :=
  gammaGroundObjectLiftFinite X

/-- The Grothendieck ring `K RV[*]` over `B`. -/
abbrev KRVStar (B : Base (M := 𝕌)) := GammaGroundRVGrothendieckRing ambient.hc B

/-- The class `[U] ∈ K RV[*]`. -/
def rvClass {B : Base (M := 𝕌)} {k : ℕ} (X : RVObjectOver B k) : KRVStar B :=
  Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass X)

/-- The quotient `K RV[*] / (P − 1)` over `B`. -/
abbrev KRVModP (B : Base (M := 𝕌)) := RVOrdinaryPNormalization.Ring B

/-- The map `K RV[*] → K RV[*] / (P − 1)`. -/
def toModP (B : Base (M := 𝕌)) : KRVStar B →+* KRVModP B :=
  nativeRVChartNormalized ambient.hc B

/-- The class of `U` in `K RV[*] / (P − 1)`. -/
def rvModPClass {B : Base (M := 𝕌)} {k : ℕ} (X : RVObjectOver B k) : KRVModP B :=
  toModP B (rvClass X)

/-- The integral `∫ : K VF_* → K RV[*] / (P − 1)` of Hrushovski and Kazhdan over a
`(VF, Γ)`-generated ground context `C` with a nontrivial value group. -/
def hkIntegral (C : GammaGroundContext 𝕌) : KVFStar C.base →+* KRVModP C.base :=
  nativeVFChartIntegral (completed18GroundLiftInput C ambient.hc)

/-- `!K RES` over `B`: the Grothendieck ring of `RES` modulo `[α^♯] − [𝔾_m]^n`. -/
abbrev KRESReduced (B : Base (M := 𝕌)) := RESDimensionFreeReduction.Ring B

/-- The class `[𝔾_m] ∈ !K RES`. -/
abbrev torusRES (B : Base (M := 𝕌)) : KRESReduced B := nativeTorusClass B

/-- The bounded retraction `𝔼_b : K RV[*] / (P − 1) → !K RES` (Forey–Yin, §4). -/
def Eb (C : GammaGroundContext 𝕌) : KRVModP C.base →+* KRESReduced C.base :=
  RVT001OrdinaryNormalization.bounded C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated C.base C.small_real C.small_gamma C.nontrivial_definable_gamma
    (Section3T001Integration.ordinary (hc := ambient.hc) C.uncountable.le C.saturated C.model00
      C.small_real C.small_gamma C.nontrivial_definable_gamma)

/-- The value `𝔼_b([V])` of a definable set `V ⊆ (RV^×)^m`. When `v_rv(V)` is a single point,
`V` is an object of `RES` and this is its class `[V] ∈ !K RES`. -/
def unitRESClass (C : GammaGroundContext 𝕌) {m : ℕ}
    (V : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) m)) : KRESReduced C.base :=
  nativeUnitRVSetValue C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded V

/-- The bounded Euler characteristic `χ_b(I) ∈ ℤ` of a definable set `I ⊆ Γ^ℓ`. -/
def chi_b (C : GammaGroundContext 𝕌) {ℓ : ℕ} (I : Set (Fin ℓ → GammaU))
    (hI : GammaOrderLogic.GammaDefinable C.base I) : ℤ :=
  GammaIteratedIntegral.integrateAll C.model00 C.uncountable.le C.saturated C.base
    C.small_real C.small_gamma EulerKind.bounded ℓ
    (GammaIndicators.indicatorFamily C.base I hI)

/-- `K^μ̂ Var_ℂ`, modulo the relations identifying linear actions on affine spaces with the
trivial ones. -/
abbrev KMuHatVar : Type 1 := EquivariantVariety.ModifiedRing

/-- `[𝔾_m] ∈ K^μ̂ Var_ℂ` with the trivial action. -/
abbrev torusVar : KMuHatVar := modifiedTorusClass

/-- The canonical comparison isomorphism `Θ : !K RES ≃+* K^μ̂ Var_ℂ` over `𝕊 = ℂ((t))`
(Forey–Yin, Notation 5.2; Fubini, Notation 7.3). -/
def ThetaEquiv : KRESReduced S_base ≃+* KMuHatVar :=
  ambientPuiseuxComparisonEquiv ambient.hc ambient.e S_base ambient.hB ambient.hγ

/-- The motivic volume `Vol = Θ ∘ 𝔼_b ∘ ∫ : K VF_* → K^μ̂ Var_ℂ` (Forey–Yin, Notation 5.3). -/
def Vol : KVFStar S_base →+* KMuHatVar := puiseuxBoundedVFVolume ambient

/-- `Vol(A) = Vol([A])`. -/
def VolObj (A : VFStarObject S_base) : KMuHatVar := Vol (vfClass A)

end AllExponent.Section2
