import AllExponentSection2.Ground
import FubiniTheorems.Decomposition.MonomialSourcePartitions
import FubiniTheorems.Decomposition.RawRVUnitPartitions
import FubiniTheorems.Fubini.NativeUnitGammaValues
import FubiniTheorems.Prerequisites.Grothendieck.RVUnitRectangularMonomials
import FubiniTheorems.Prerequisites.Euler.GammaCellUnboundedSections
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxRationalValues
import HilbertMathlib.Foundation.Euler.EulerTruncation

/-! # Section 2.2: integration and the motivic volume

Statements of Section 2.2 about the maps of `AllExponentSection2.Ground`, over a `(VF, Γ)`-generated
ground context `C` with a nontrivial value group (in the paper `C = 𝕊 = ℂ((t))`):

* `hkIntegral_lift`, `hkIntegral_bijective`: `∫ [𝕃 U] = [U]`, and `∫` is a ring isomorphism
  (Hrushovski–Kazhdan; Forey–Yin, Theorem 3.22).
* `MonomialDecompositionData`, `exists_monomialDecomposition`,
  `exists_monomialDecomposition_deletesZeros`: the decompositions `h_{M_i}(U_i) = V_i × I_i^♯` of an
  object of `RV[k]` (Forey–Yin, Lemma 5.1); the data allow any definable bijection from a piece to
  its unit part, and `DeletesZeros` says that it drops exactly the vanishing coordinates, as in the
  paper. Equation (2.1) holds for all such data.
* `eq_2_1`: **(2.1)**, the monomial evaluation of `𝔼_b`; `eq_2_1_piece` for one piece;
  `Eb_depends_only_on_domain`: `𝔼_b([U])` only depends on the underlying set.
* `eq_2_2_point`, `eq_2_2_open_interval`, `eq_2_2_half_open_interval`, `eq_2_2_ray`: **(2.2)**,
  the values of `χ_b`; `chi_b_open_convex_polyhedron`, `chi_b_closed_convex_polyhedron`: the values
  on polyhedra; `chi_b_rat_affine_inj`, `chi_b_definable_bijection`: invariance under injective
  rational affine maps and under definable bijections.
* `Eb_singleton_one`, `Eb_rvPositive_zero`: a prescribed leading ball has volume one.
* `eq_2_3`, `eq_2_3_exists`: **(2.3)**, the Kummer description of `Θ`; `Theta_torus`,
  `Theta_ratSharp`, `Theta_complexResidue`.
* `Vol_eq_comp`, `eq_2_4`: `Vol = Θ ∘ 𝔼_b ∘ ∫` and **(2.4)**. -/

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
open DiamondIntegral.Section8.Truncation (dcClass theta_diagonalRESClass)
open DiamondIntegral.Section8.Closed (ambient)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ## The integral -/

/-- Characterization of `∫` on lifts: `∫ [𝕃 X] = [X]` in `K RV[*] / (P − 1)`. -/
theorem hkIntegral_lift (C : GammaGroundContext 𝕌) {k : ℕ} (X : RVObjectOver C.base k) :
    hkIntegral C (vfClass (liftRV X)) = rvModPClass X := by
  rw [hkIntegral, vfClass, liftRV, nativeVFChartIntegral_lift_class, rvModPClass]
  change _ = RVOrdinaryPNormalization.quotient C.base
    (Section3RVChartRingMaps.ordinary ambient.hc C.base (Section3RVClassCuts.ordinaryClass X))
  rw [Section3RVChartRingMaps.ordinary_class]

/-- `∫ : K VF_* → K RV[*] / (P − 1)` is a ring isomorphism (Hrushovski–Kazhdan; Forey–Yin,
Theorem 3.22). -/
theorem hkIntegral_bijective (C : GammaGroundContext 𝕌) : Function.Bijective (hkIntegral C) := by
  let H := completed18GroundLiftInput C ambient.hc
  let p := gammaGroundRVSemiringClass
    (GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := C.base) (rvOneObject C.base.real))
  let b := gammaGroundRVSemiringClass
    (GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := C.base)
      (rvPositiveObject ambient.hc C.base.real))
  let r : GammaGroundRVPositiveSemiring ambient.hc C.base →
      GammaGroundRVPositiveSemiring ambient.hc C.base → Prop :=
    fun x y => x = p ∧ y = b + 1
  let e1 : KVFStar C.base ≃+*
      RingCompletion (gammaGroundRVSpecialCongruence ambient.hc C.base).Quotient :=
    ringCompletionCongr (gammaGroundUnmeasuredPositiveIntegral H)
  let e2 : RingCompletion (gammaGroundRVSpecialCongruence ambient.hc C.base).Quotient ≃+*
      KRVStar C.base ⧸ relationIdeal r :=
    completedCongruenceEquiv r
  let eqRV : KRVStar C.base ≃+* RVOrdinaryRing.Ring C.base :=
    (Section3RVRingEquivalences.ordinary ambient.hc C.base).symm
  have hmapI : Ideal.map eqRV.toRingHom (relationIdeal r) = RVOrdinaryPNormalization.pIdeal C.base := by
    rw [unmeasured_relationIdeal p b, Ideal.map_span, Set.image_singleton]
    change Ideal.span (Set.singleton (Section3RVChartRingMaps.ordinary ambient.hc C.base
      (gammaGroundRVPrincipalElement ambient.hc C.base - 1))) =
      Ideal.span (Set.singleton (RVOrdinaryPNormalization.pClass C.base - 1))
    rw [map_sub, map_one, nativePrincipal_chart_class]
  let e3 : KRVStar C.base ⧸ relationIdeal r ≃+* KRVModP C.base :=
    Ideal.quotientEquiv (relationIdeal r) (RVOrdinaryPNormalization.pIdeal C.base) eqRV hmapI.symm
  let e : KVFStar C.base ≃+* KRVModP C.base := e1.trans (e2.trans e3)
  have heq : hkIntegral C = e.toRingHom := by
    apply Algebra.GrothendieckAddGroup.ringHom_ext
    intro a
    obtain ⟨u, rfl⟩ := H.surjective a
    have hcomp :
        ((hkIntegral C).comp Algebra.GrothendieckAddGroup.ofRingHom).comp H.lift =
          (e.toRingHom.comp Algebra.GrothendieckAddGroup.ofRingHom).comp H.lift := by
      apply positivePresentationHom_ext (gammaGroundRVSemiringPresentation ambient.hc C.base)
      rintro ⟨k, U⟩
      change hkIntegral C (Algebra.GrothendieckAddGroup.of (H.lift (gammaGroundRVSemiringClass U))) =
        e (Algebra.GrothendieckAddGroup.of (H.lift (gammaGroundRVSemiringClass U)))
      rw [H.lift_class]
      have hL : hkIntegral C (vfClass (liftRV U)) = rvModPClass U := hkIntegral_lift C U
      change hkIntegral C (vfClass (liftRV U)) = _
      rw [hL]
      change rvModPClass U = e3 (e2 (e1 (Algebra.GrothendieckAddGroup.of
        (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U)))))
      have he1 : e1 (Algebra.GrothendieckAddGroup.of
          (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U))) =
        Algebra.GrothendieckAddGroup.of
          ((gammaGroundRVSpecialCongruence ambient.hc C.base).mk'
            (gammaGroundRVSemiringClass U)) := by
        simp only [e1, ringCompletionCongr_of, gammaGroundUnmeasuredPositiveIntegral_lift_class]
      have he2 : e2 (Algebra.GrothendieckAddGroup.of
          ((gammaGroundRVSpecialCongruence ambient.hc C.base).mk'
            (gammaGroundRVSemiringClass U))) =
        Ideal.Quotient.mk (relationIdeal r)
          (Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass U)) :=
        completedCongruenceEquiv_generator r (gammaGroundRVSemiringClass U)
      rw [he1, he2]
      change rvModPClass U =
        Ideal.Quotient.mk (RVOrdinaryPNormalization.pIdeal C.base)
          (eqRV (Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass U)))
      rfl
    exact RingHom.congr_fun hcomp u
  rw [heq]
  exact e.bijective

/-! ## The bounded retraction and equation (2.1) -/

/-- Monomial decomposition (Forey–Yin Lemma 5.1 / `monomial_decomposition_5_12`): every definable
set `X ⊆ (RVˣ)^n` over `C` admits a finite value-disjoint partition into pieces transformed by
explicit matrices `M_j ∈ GL_n(ℤ)` into `V_j × I_j^♯` with `v_rv(V_j) = {β_j}`. -/
theorem monomial_decomposition (C : GammaGroundContext 𝕌) {n : ℕ}
    (X : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) n)) :
    ∃ N : ℕ, ∃ P : Fin N → GroundMonomialPiece X,
      (∀ i j, i ≠ j → Disjoint (P i).values.carrier (P j).values.carrier) ∧
      (∀ γ, γ ∈ rvUnitTupleValues '' X.carrier ↔ ∃ j, γ ∈ (P j).values.carrier) ∧
      (∀ j, integerMonomialMap (P j).matrix.val '' (P j).source.carrier =
        (P j).blockSplit ⁻¹'
          ((P j).residue.prod (gammaGroundRVUnitGammaPreimage (P j).gamma)).carrier) :=
  monomial_decomposition_5_12 C.uncountable.le C.saturated C.model00
    C.small_real C.small_gamma C.nontrivial_definable_gamma X

/-- **Equation (2.1), single-piece chart form** (already proved upstream as
`nativeRVEvaluation_monomial`): if the underlying set of `X` is in definable bijection (for
instance via `h_M`, `M ∈ GL_n(ℤ)`) with `V × I^♯`, then `𝔼_b([X]) = χ_b(I) [V] [𝔾_m]^ℓ`. -/
theorem eq_2_1_piece (C : GammaGroundContext 𝕌) {k r ℓ : ℕ}
    (X : RVMeasuredCharts.Chart C.base k) (V : RVMeasuredCharts.RESChart C.base r)
    (I : GammaOrdinaryCharts.Chart C.base ℓ)
    (F : RVUnderlyingIsomorphisms.Iso X
      (RVMeasuredProduct.product V.toChart (GammaOrdinaryCharts.sharpChart I))) :
    Eb C (RVOrdinaryPNormalization.quotient C.base (RVOrdinaryRing.objectClass X)) =
      (chi_b C I.support I.support_definable : KRESReduced C.base) *
        RESDimensionFreeReduction.fromOrdinary C.base (RESOrdinaryRing.objectClass V) *
        torusRES C.base ^ ℓ := by
  change nativeRVEvaluation C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded (RVOrdinaryRing.objectClass X) = _
  rw [nativeRVEvaluation_monomial C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded X V I F]
  unfold chi_b torusRES
  ring

/-- Data of a finite monomial decomposition of `X = (U, p) ∈ RV[k]` as in Section 2.2: a finite
partition `(U_i)` of `U` where, after dropping vanishing coordinates to `(RVˣ)^{n_i}`, an integral
matrix `M_i ∈ GL_{n_i}(ℤ)` maps the piece onto `V_i × I_i^♯` with `v_rv(V_i) = {β_i}`. -/
structure MonomialDecompositionData (C : GammaGroundContext 𝕌) {k : ℕ} (X : RVObjectOver C.base k) where
  ι : Type
  [fintype : Fintype ι]
  piece : ι → GammaGroundDefSet ambient.hc C.base (rawRVSpace (M := 𝕌) X.arity)
  disjoint : ∀ i j, i ≠ j → Disjoint (piece i).carrier (piece j).carrier
  cover : ∀ u, u ∈ X.domain.carrier ↔ ∃ i, u ∈ (piece i).carrier
  m : ι → ℕ
  ℓ : ι → ℕ
  matrix : ∀ i, (Matrix (Fin (m i + ℓ i)) (Fin (m i + ℓ i)) ℤ)ˣ
  V : ∀ i, GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) (m i))
  V_nonempty : ∀ i, (V i).carrier.Nonempty
  β : ∀ i, Fin (m i) → GammaU
  V_single_value : ∀ i, ∀ v ∈ (V i).carrier, rvUnitTupleValues v = β i
  I : ∀ i, GammaOrdinaryCharts.Chart C.base (ℓ i)
  I_nonempty : ∀ i, (I i).support.Nonempty
  unitPiece : ∀ i, GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) (m i + ℓ i))
  unitProj : ∀ i, GammaGroundBijection (piece i) (unitPiece i)
  matrix_image : ∀ i, integerMonomialMap (matrix i).val '' (unitPiece i).carrier =
    {w | (fun a => w (Fin.castAdd (ℓ i) a)) ∈ (V i).carrier ∧
         ∃ γ ∈ (I i).support, ∀ b, Values.vrv ((w (Fin.natAdd (m i) b)).val) = (γ b).val}

attribute [instance] MonomialDecompositionData.fintype

private structure SingleMonomialPieceData (C : GammaGroundContext 𝕌) {k : ℕ}
    (piece : GammaGroundDefSet ambient.hc C.base (rawRVSpace (M := 𝕌) k)) where
  m : ℕ
  ℓ : ℕ
  matrix : (Matrix (Fin (m + ℓ)) (Fin (m + ℓ)) ℤ)ˣ
  V : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) m)
  V_nonempty : V.carrier.Nonempty
  β : Fin m → GammaU
  V_single_value : ∀ v ∈ V.carrier, rvUnitTupleValues v = β
  I : GammaOrdinaryCharts.Chart C.base ℓ
  I_nonempty : I.support.Nonempty
  unitPiece : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) (m + ℓ))
  unitProj : GammaGroundBijection piece unitPiece
  matrix_image : integerMonomialMap matrix.val '' unitPiece.carrier =
    {w | (fun a => w (Fin.castAdd ℓ a)) ∈ V.carrier ∧
         ∃ γ ∈ I.support, ∀ b, Values.vrv ((w (Fin.natAdd m b)).val) = (γ b).val}

private def singleMonomialPieceData_of_arityEq (C : GammaGroundContext 𝕌) {k n m ℓ : ℕ}
    (hn : m + ℓ = n)
    (piece : GammaGroundDefSet ambient.hc C.base (rawRVSpace (M := 𝕌) k))
    (U : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) n))
    (e : GammaGroundBijection piece U)
    (M : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (V : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) m))
    (hVne : V.carrier.Nonempty)
    (β : Fin m → GammaU)
    (hVval : ∀ v ∈ V.carrier, rvUnitTupleValues v = β)
    (G : GammaGroundDefSet ambient.hc C.base ((volumeGammaSpace ambient.hc).power (Fin ℓ)))
    (hGne : G.carrier.Nonempty)
    (himg : integerMonomialMap M.val '' U.carrier =
      {w | (fun a => w (Fin.cast hn (Fin.castAdd ℓ a))) ∈ V.carrier ∧
           rvUnitTupleValues (fun b => w (Fin.cast hn (Fin.natAdd m b))) ∈ G.carrier}) :
    SingleMonomialPieceData C piece := by
  subst hn
  refine ⟨m, ℓ, M, V, hVne, β, hVval, Section3GammaChartBridge.chart G, hGne, U, e, ?_⟩
  rw [himg]
  ext w
  simp only [Set.mem_ofPred_eq, Fin.cast_refl, id_eq]
  refine and_congr Iff.rfl ?_
  change rvUnitTupleValues (fun b => w (Fin.natAdd m b)) ∈ G.carrier ↔
    ∃ γ ∈ G.carrier, ∀ b, Values.vrv ((w (Fin.natAdd m b)).val) = (γ b).val
  constructor
  · intro h
    exact ⟨rvUnitTupleValues (fun b => w (Fin.natAdd m b)), h, fun _ => rfl⟩
  · rintro ⟨γ, hγ, h⟩
    have heq : rvUnitTupleValues (fun b => w (Fin.natAdd m b)) = γ := by
      funext b
      exact Subtype.ext (h b)
    rwa [heq]

private theorem singleMonomialPieceData_of_arityEq_deletesZeros
    (C : GammaGroundContext 𝕌) {k n m ℓ : ℕ}
    (hn : m + ℓ = n)
    (piece : GammaGroundDefSet ambient.hc C.base (rawRVSpace (M := 𝕌) k))
    (U : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) n))
    (e : GammaGroundBijection piece U)
    (M : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (V : GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) m))
    (hVne : V.carrier.Nonempty)
    (β : Fin m → GammaU)
    (hVval : ∀ v ∈ V.carrier, rvUnitTupleValues v = β)
    (G : GammaGroundDefSet ambient.hc C.base ((volumeGammaSpace ambient.hc).power (Fin ℓ)))
    (hGne : G.carrier.Nonempty)
    (himg : integerMonomialMap M.val '' U.carrier =
      {w | (fun a => w (Fin.cast hn (Fin.castAdd ℓ a))) ∈ V.carrier ∧
           rvUnitTupleValues (fun b => w (Fin.cast hn (Fin.natAdd m b))) ∈ G.carrier})
    (j : Fin n ↪ Fin k)
    (hzero : ∀ u ∈ piece.carrier, ∀ b, (u b).val ≠ iRVZero ↔ b ∈ Set.range j)
    (hproj : ∀ (u : piece) (a : Fin n), ((e.map u).val a).val = u.val (j a)) :
    let d := singleMonomialPieceData_of_arityEq C hn piece U e M V hVne β hVval G hGne himg
    ∃ j' : Fin (d.m + d.ℓ) ↪ Fin k,
      (∀ u ∈ piece.carrier, ∀ b, (u b).val ≠ iRVZero ↔ b ∈ Set.range j') ∧
      ∀ (u : piece) (a : Fin (d.m + d.ℓ)), ((d.unitProj.map u).val a).val = u.val (j' a) := by
  subst hn
  exact ⟨j, hzero, hproj⟩

private theorem exists_monomialDecomposition_aux (C : GammaGroundContext 𝕌) {k : ℕ}
    (X : RVObjectOver C.base k) :
    ∃ D : MonomialDecompositionData C X,
      ∀ i, ∃ j : Fin (D.m i + D.ℓ i) ↪ Fin X.arity,
        (∀ u ∈ (D.piece i).carrier, ∀ b, (u b).val ≠ iRVZero ↔ b ∈ Set.range j) ∧
        ∀ (u : D.piece i) (a : Fin (D.m i + D.ℓ i)), (((D.unitProj i).map u).val a).val = u.val (j a) := by
  let stratum : Finset (Fin X.arity) → GammaGroundDefSet ambient.hc C.base (rawRVSpace (M := 𝕌) X.arity) :=
    fun S => nativeRVZeroPatternBase X.domain id S
  let unitStratum : ∀ S : Finset (Fin X.arity),
      GammaGroundDefSet ambient.hc C.base (rawRVUnitSpace (M := 𝕌) S.card) :=
    fun S => inflatedFibreStratum X.domain S
  let toUnit : ∀ S : Finset (Fin X.arity), GammaGroundBijection (stratum S) (unitStratum S) :=
    fun S =>
      let cond := inflatedFibreStratum_conditions X.domain S
      (gammaGroundRVUnitPresentationBijection (unitStratum S)).symm.comp
        (inflatedUnitStratumBijection (stratum S) (inflatedPatternIndex S) cond.1 cond.2)
  have htoUnit : ∀ (S : Finset (Fin X.arity)) (x : stratum S) (a : Fin S.card),
      (((toUnit S).map x).val a).val = x.val (inflatedPatternIndex S a) := by
    intro S x a
    let cond := inflatedFibreStratum_conditions X.domain S
    let f1 := inflatedUnitStratumBijection (stratum S) (inflatedPatternIndex S) cond.1 cond.2
    let f2 := gammaGroundRVUnitPresentationBijection (unitStratum S)
    have hinv : f2.map ((toUnit S).map x) = f1.map x :=
      GammaGroundMap.apply_inverse f2.map f2.bijective (f1.map x)
    exact congrArg (fun z => z.val a) hinv
  choose N P hPdisj hPcov using fun S : Finset (Fin X.arity) =>
    ground_monomial_source_partition C.uncountable.le C.saturated C.model00
      C.small_real C.small_gamma C.nontrivial_definable_gamma (unitStratum S)
  let ι := (S : Finset (Fin X.arity)) × Fin (N S)
  let piece : ι → GammaGroundDefSet ambient.hc C.base (rawRVSpace (M := 𝕌) X.arity) :=
    fun i => (toUnit i.1).inverseImage (P i.1 i.2).source
  have hpiece_sub : ∀ i : ι, (piece i).carrier ⊆ (stratum i.1).carrier :=
    fun i => (toUnit i.1).inverseImage_subset _
  have hPsub : ∀ (S : Finset (Fin X.arity)) (j : Fin (N S)),
      (P S j).source.carrier ⊆ (unitStratum S).carrier :=
    fun S j x hx => (hPcov S x).mpr ⟨j, hx⟩
  let singleData : ∀ i : ι, SingleMonomialPieceData C (piece i) := fun i =>
    let Q := P i.1 i.2
    singleMonomialPieceData_of_arityEq C Q.arity_eq (piece i) Q.source
      ((toUnit i.1).restrictTarget Q.source (hPsub i.1 i.2))
      Q.matrix Q.residue Q.residue_nonempty Q.beta
      (fun v hv => by
        have hv' : rvUnitTupleValues v ∈ ({Q.beta} : Set _) :=
          Q.residue_values ▸ ⟨v, hv, rfl⟩
        exact hv')
      Q.gamma Q.gamma_nonempty
      (by
        rw [Q.matrix_image]
        ext w
        rfl)
  refine ⟨{
    ι := ι
    fintype := inferInstance
    piece := piece
    disjoint := by
      rintro ⟨S1, j1⟩ ⟨S2, j2⟩ hne
      by_cases hS : S1 = S2
      · subst hS
        have hj : j1 ≠ j2 := fun h => hne (by cases h; rfl)
        exact (groundBijection_pullback_partition (toUnit S1)
          (fun j => (P S1 j).source) (hPdisj S1) (hPcov S1)).1 j1 j2 hj
      · exact (nativeRVZeroPatternBase_disjoint X.domain id S1 S2 hS).mono
          (hpiece_sub ⟨S1, j1⟩) (hpiece_sub ⟨S2, j2⟩)
    cover := by
      intro u
      constructor
      · intro hu
        obtain ⟨S, hS⟩ := (nativeRVZeroPatternBase_cover X.domain id u).mp hu
        obtain ⟨j, hj⟩ := ((groundBijection_pullback_partition (toUnit S)
          (fun j => (P S j).source) (hPdisj S) (hPcov S)).2 u).mp hS
        exact ⟨⟨S, j⟩, hj⟩
      · rintro ⟨⟨S, j⟩, hu⟩
        exact (nativeRVZeroPatternBase_cover X.domain id u).mpr ⟨S, hpiece_sub ⟨S, j⟩ hu⟩
    m := fun i => (singleData i).m
    ℓ := fun i => (singleData i).ℓ
    matrix := fun i => (singleData i).matrix
    V := fun i => (singleData i).V
    V_nonempty := fun i => (singleData i).V_nonempty
    β := fun i => (singleData i).β
    V_single_value := fun i => (singleData i).V_single_value
    I := fun i => (singleData i).I
    I_nonempty := fun i => (singleData i).I_nonempty
    unitPiece := fun i => (singleData i).unitPiece
    unitProj := fun i => (singleData i).unitProj
    matrix_image := fun i => (singleData i).matrix_image
  }, fun i => ?_⟩
  let S := i.1
  let Q := P i.1 i.2
  refine singleMonomialPieceData_of_arityEq_deletesZeros C Q.arity_eq (piece i) Q.source
    ((toUnit S).restrictTarget Q.source (hPsub i.1 i.2))
    Q.matrix Q.residue Q.residue_nonempty Q.beta _ Q.gamma Q.gamma_nonempty _
    (S.orderEmbOfFin rfl).toEmbedding ?_ ?_
  · intro u hu b
    have hmem := ((nativeRVZeroPatternBase_mem X.domain id S u).mp (hpiece_sub i hu)).2 b
    have hrange : Set.range ((S.orderEmbOfFin rfl).toEmbedding) = (S : Set (Fin X.arity)) :=
      Finset.range_orderEmbOfFin S rfl
    rw [hrange]
    exact hmem.symm
  · intro u a
    exact htoUnit S ⟨u.val, hpiece_sub i u.property⟩ a

/-- Every object of `RV[k]` admits a decomposition `h_{M_i}(U_i) = V_i × I_i^♯` as in Section 2.2:
partition by the vanishing coordinates, drop them, and apply Forey–Yin, Lemma 5.1
(`monomial_decomposition`). -/
theorem exists_monomialDecomposition (C : GammaGroundContext 𝕌) {k : ℕ} (X : RVObjectOver C.base k) :
    Nonempty (MonomialDecompositionData C X) :=
  let ⟨D, _⟩ := exists_monomialDecomposition_aux C X
  ⟨D⟩

/-- The decomposition deletes exactly the vanishing coordinates, as in the paper: on the piece
`U_i` the coordinates in the range of an injection `j_i : Fin (m_i + ℓ_i) ↪ Fin m` are nonzero and
the others vanish, and `unitProj` keeps the coordinates `j_i(a)`. -/
def MonomialDecompositionData.DeletesZeros {C : GammaGroundContext 𝕌} {k : ℕ}
    {X : RVObjectOver C.base k} (D : MonomialDecompositionData C X) : Prop :=
  ∀ i, ∃ j : Fin (D.m i + D.ℓ i) ↪ Fin X.arity,
    (∀ u ∈ (D.piece i).carrier, ∀ b, (u b).val ≠ iRVZero ↔ b ∈ Set.range j) ∧
    ∀ (u : D.piece i) (a : Fin (D.m i + D.ℓ i)), (((D.unitProj i).map u).val a).val = u.val (j a)

/-- Every object of `RV[k]` admits a decomposition `h_{M_i}(U_i) = V_i × I_i^♯` obtained, as in
Section 2.2, by partitioning according to the vanishing coordinates, dropping them, and applying
Forey–Yin, Lemma 5.1. -/
theorem exists_monomialDecomposition_deletesZeros (C : GammaGroundContext 𝕌) {k : ℕ}
    (X : RVObjectOver C.base k) : ∃ D : MonomialDecompositionData C X, D.DeletesZeros :=
  exists_monomialDecomposition_aux C X

/-- **Equation (2.1)** (`EB:eval`): for every monomial decomposition `h_{M_i}(U_i) = V_i × I_i^♯`,
`𝔼_b([X]) = ∑_i χ_b(I_i) [V_i] [𝔾_m]^{ℓ_i}`. -/
theorem eq_2_1 (C : GammaGroundContext 𝕌) {k : ℕ} (X : RVObjectOver C.base k)
    (D : MonomialDecompositionData C X) :
    Eb C (rvModPClass X) =
      ∑ i : D.ι, (chi_b C (D.I i).support (D.I i).support_definable : KRESReduced C.base) *
        unitRESClass C (D.V i) * torusRES C.base ^ (D.ℓ i) := by
  have hEb : ∀ {l : ℕ} (U : RVObjectOver C.base l),
      Eb C (rvModPClass U) =
        nativeGroundRVEvaluation C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
          C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
          C.nontrivial_definable_gamma EulerKind.bounded (Section3RVClassCuts.ordinaryClass U) :=
    fun _ => rfl
  rw [hEb X, nativeGroundRVEvaluation_finite_partition C.model00
    Section5.GammaQE.gamma_piecewise_rational_affine C.uncountable.le C.saturated ambient.hc C.base
    C.small_real C.small_gamma C.nontrivial_definable_gamma EulerKind.bounded
    X D.piece D.disjoint D.cover]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpiece_eq := (nativeUnitRVSetValue_object C.model00
    Section5.GammaQE.gamma_piecewise_rational_affine C.uncountable.le C.saturated ambient.hc C.base
    C.small_real C.small_gamma C.nontrivial_definable_gamma EulerKind.bounded
    (D.unitPiece i) (X.restrict (D.piece i) (fun x hx => (D.cover x).mpr ⟨i, hx⟩))
    (D.unitProj i).symm).symm
  rw [hpiece_eq]
  let I_def : GammaGroundDefSet ambient.hc C.base
      ((volumeGammaSpace ambient.hc).power (Fin (D.ℓ i))) :=
    Section3GammaCodeBridge.native ambient.hc (D.I i).support (D.I i).support_definable
  let prodSet := (gammaGroundRVUnitTupleProductMap
    ((D.V i).prod (gammaGroundRVUnitGammaPreimage I_def))).image
  let Mmap := gammaGroundRVUnitRectangularMonomialMap (D.unitPiece i) (D.matrix i).val
  have hMinj : Function.Injective Mmap := by
    intro x y hxy
    have hval : integerMonomialMap (D.matrix i).val x.val =
        integerMonomialMap (D.matrix i).val y.val := congrArg Subtype.val hxy
    have hinv := congrArg (integerMonomialMap (G := (CanonicalRV.RVSort 𝕌)ˣ) (D.matrix i).inv) hval
    rw [integerMonomialMap_comp, integerMonomialMap_comp, (D.matrix i).inv_val,
      integerMonomialMap_one, integerMonomialMap_one] at hinv
    exact Subtype.ext hinv
  have hcar : Mmap.image.carrier = prodSet.carrier := by
    have h1 : Mmap.image.carrier = integerMonomialMap (D.matrix i).val '' (D.unitPiece i).carrier := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [h1, D.matrix_image i]
    ext w
    change ((fun a => w (Fin.castAdd (D.ℓ i) a)) ∈ (D.V i).carrier ∧
        ∃ γ ∈ (D.I i).support, ∀ b, Values.vrv ((w (Fin.natAdd (D.m i) b)).val) = (γ b).val) ↔
      ∃ u : (D.V i).prod (gammaGroundRVUnitGammaPreimage I_def), Fin.append u.val.1 u.val.2 = w
    constructor
    · rintro ⟨hV, γ, hγ, hval⟩
      have hI : rvUnitTupleValues (fun b => w (Fin.natAdd (D.m i) b)) ∈ I_def.carrier := by
        have heq : rvUnitTupleValues (fun b => w (Fin.natAdd (D.m i) b)) = γ := by
          funext b
          exact Subtype.ext (hval b)
        rw [heq]
        exact hγ
      refine ⟨⟨((fun a => w (Fin.castAdd (D.ℓ i) a)), (fun b => w (Fin.natAdd (D.m i) b))),
        hV, hI⟩, ?_⟩
      funext idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx <;> simp
    · rintro ⟨⟨⟨v, u⟩, hv, hu⟩, rfl⟩
      refine ⟨?_, rvUnitTupleValues u, hu, fun b => ?_⟩
      · simpa only [Fin.append_left] using hv
      · simp only [Fin.append_right]
        rfl
  let bijM : GammaGroundBijection (D.unitPiece i) prodSet :=
    (GammaGroundBijection.ofCarrierEq hcar).comp ⟨Mmap.toImage, Mmap.toImage_bijective hMinj⟩
  rw [nativeUnitRVSetValue_bijection C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
      C.nontrivial_definable_gamma EulerKind.bounded _ _ bijM,
    nativeUnitRVSetValue_product, nativeUnitRVSetValue_gamma]
  unfold unitRESClass chi_b torusRES
  change nativeUnitRVSetValue C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
      C.nontrivial_definable_gamma EulerKind.bounded (D.V i) *
    ((GammaIteratedIntegral.integrateAll C.model00 C.uncountable.le C.saturated C.base
        C.small_real C.small_gamma EulerKind.bounded (D.ℓ i)
        (GammaIndicators.indicatorFamily C.base (D.I i).support (D.I i).support_definable) :
        KRESReduced C.base) * nativeTorusClass C.base ^ (D.ℓ i)) = _
  ring

/-- In particular, `𝔼_b([X])` depends only on the underlying set `U` up to definable bijection,
not on the designated map `p` or its degree `k` (already proved upstream as
`nativeGroundRVEvaluation_bijection`). -/
theorem Eb_depends_only_on_domain (C : GammaGroundContext 𝕌) {k l : ℕ}
    (X : RVObjectOver C.base k) (Y : RVObjectOver C.base l)
    (f : GammaGroundBijection X.domain Y.domain) :
    Eb C (rvModPClass X) = Eb C (rvModPClass Y) :=
  nativeGroundRVEvaluation_bijection C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded X Y f

/-- A definable singleton of `RV` in degree `1` has bounded evaluation `1` (`nativeRVEvaluation_point`). -/
theorem Eb_singleton_one (C : GammaGroundContext 𝕌) :
    Eb C (RVOrdinaryPNormalization.quotient C.base
      (RVOrdinaryRing.objectClass (RESPointTuples.chart C.base 1))) = 1 :=
  nativeRVEvaluation_point C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
    C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
    C.nontrivial_definable_gamma EulerKind.bounded

/-- `𝔼_b([RV^{∘∘}]) = [𝔾_m] χ_b((0, ∞)) = 0`. -/
theorem Eb_rvPositive_zero (C : GammaGroundContext 𝕌) :
    Eb C (rvModPClass (GammaGroundRVObject.ofReal (rvPositiveObject ambient.hc C.base.real))) = 0 := by
  have hp : nativeRVChartNormalized ambient.hc C.base
      (gammaGroundRVPrincipalElement ambient.hc C.base) = 1 :=
    nativeRVChartNormalized_principal
  change Eb C (nativeRVChartNormalized ambient.hc C.base
    (Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass
      (GammaGroundRVObject.ofReal (rvPositiveObject ambient.hc C.base.real))))) = 0
  have h1 : Eb C (nativeRVChartNormalized ambient.hc C.base
      (Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass
        (GammaGroundRVObject.ofReal (rvOneObject C.base.real))))) = 1 := by
    change Eb C (RVOrdinaryPNormalization.quotient C.base
      (Section3RVChartRingMaps.ordinary ambient.hc C.base
        (Section3RVClassCuts.ordinaryClass (GammaGroundRVObject.ofReal (rvOneObject C.base.real))))) = 1
    rw [Section3RVChartRingMaps.ordinary_class,
      RVOrdinaryRing.objectClass_iso (nativePointChartIso ambient.hc C.base)]
    change nativeRVEvaluation C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
      C.nontrivial_definable_gamma EulerKind.bounded
      (RVOrdinaryRing.objectClass (RESFibreObjects.point C.base).toChart) = 1
    have hdom : (RESFibreObjects.point C.base).domain = (RESPointTuples.chart C.base 1).domain := by
      ext z
      simp only [RESFibreObjects.point, RVPointChoices.pointRESChart, RVPointChoices.pointChart,
        RESPointTuples.chart, Set.mem_singleton_iff]
      constructor <;> (rintro rfl; funext i; fin_cases i; rfl)
    have hiso : RVUnderlyingIsomorphisms.Iso (RESFibreObjects.point C.base).toChart
        (RESPointTuples.chart C.base 1) :=
      RVUnderlyingIsomorphisms.ofMap (RESFibreObjects.point C.base).toChart
        (RESPointTuples.chart C.base 1) id
        (RVSharpCharts.identity_graph_definable C.base _ (RESFibreObjects.point C.base).domain_definable)
        ⟨fun _ hu => hdom ▸ hu, fun _ _ _ _ h => h, fun u hu => ⟨u, hdom.symm ▸ hu, rfl⟩⟩
    rw [nativeRVEvaluation_underlyingIso C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
      C.nontrivial_definable_gamma EulerKind.bounded _ _ hiso]
    exact nativeRVEvaluation_point C.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      C.uncountable.le C.saturated ambient.hc C.base C.small_real C.small_gamma
      C.nontrivial_definable_gamma EulerKind.bounded
  unfold gammaGroundRVPrincipalElement at hp
  rw [map_sub] at hp
  have hsub : (1 : KRESReduced C.base) -
      Eb C (nativeRVChartNormalized ambient.hc C.base
        (Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass
          (GammaGroundRVObject.ofReal (rvPositiveObject ambient.hc C.base.real))))) = 1 := by
    simpa only [map_sub, map_one, h1] using congrArg (Eb C) hp
  exact sub_eq_self.mp hsub

/-! ### Bounded Euler characteristic values (2.2), polyhedra, and rational affine invariance -/

/-! ## The bounded Euler characteristic and equation (2.2) -/

/-- **Equation (2.2), point**: `χ_b({α}) = 1` (proved upstream as `integrateAll_singleton`). -/
theorem eq_2_2_point (C : GammaGroundContext 𝕌) {n : ℕ} (α : Fin n → GammaU)
    (hα : GammaOrderLogic.GammaDefinable C.base ({α} : Set (Fin n → GammaU))) :
    chi_b C ({α} : Set (Fin n → GammaU)) hα = 1 := by
  apply GammaPointFamilies.integrateAll_singleton C.model00 C.uncountable.le C.saturated
    C.base C.small_real C.small_gamma EulerKind.bounded n _ α 1
  intro z
  simp [GammaIndicators.indicatorFamily]

/-- **Equation (2.2), open interval**: for `α < β`, `χ_b((α, β)) = −1`
(proved from `integrateAll_unary_from_euler` and `EulerFunction.totalEuler_openInterval`). -/
theorem eq_2_2_open_interval (C : GammaGroundContext 𝕌) (α β : GammaU) (hαβ : α < β)
    (hdef : GammaOrderLogic.GammaDefinable C.base {z : Fin 1 → GammaU | α < z 0 ∧ z 0 < β}) :
    chi_b C {z : Fin 1 → GammaU | α < z 0 ∧ z 0 < β} hdef = -1 := by
  have hlt : GammaDefinableEuler.toPaperGamma α < GammaDefinableEuler.toPaperGamma β := hαβ
  have h := GammaIteratedIntegral.integrateAll_unary_from_euler C.model00 C.uncountable.le
    C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
    (GammaIndicators.indicatorFamily C.base _ hdef)
    (EulerFunction.openInterval EulerKind.bounded
      (GammaDefinableEuler.toPaperGamma α) (GammaDefinableEuler.toPaperGamma β))
    (fun γ => by
      rw [EulerFunction.openInterval_eval]
      have h1 : (GammaDefinableEuler.toPaperGamma α < GammaDefinableEuler.toPaperGamma γ) ↔ α < γ := Iff.rfl
      have h2 : (GammaDefinableEuler.toPaperGamma γ < GammaDefinableEuler.toPaperGamma β) ↔ γ < β := Iff.rfl
      simp [GammaIndicators.indicatorFamily, h1, h2])
  rw [chi_b, h, EulerFunction.totalEuler_openInterval]
  simp [hlt]

/-- **Equation (2.2), half-open interval**: for `α < β`, `χ_b((α, β]) = 0`
(proved from `EulerFunction.openInterval` + `EulerFunction.point`). -/
theorem eq_2_2_half_open_interval (C : GammaGroundContext 𝕌) (α β : GammaU) (hαβ : α < β)
    (hdef : GammaOrderLogic.GammaDefinable C.base {z : Fin 1 → GammaU | α < z 0 ∧ z 0 ≤ β}) :
    chi_b C {z : Fin 1 → GammaU | α < z 0 ∧ z 0 ≤ β} hdef = 0 := by
  have hlt : GammaDefinableEuler.toPaperGamma α < GammaDefinableEuler.toPaperGamma β := hαβ
  have h := GammaIteratedIntegral.integrateAll_unary_from_euler C.model00 C.uncountable.le
    C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
    (GammaIndicators.indicatorFamily C.base _ hdef)
    (EulerFunction.openInterval EulerKind.bounded
      (GammaDefinableEuler.toPaperGamma α) (GammaDefinableEuler.toPaperGamma β) +
      EulerFunction.point EulerKind.bounded (GammaDefinableEuler.toPaperGamma β))
    (fun γ => by
      rw [EulerFunction.eval_add, EulerFunction.openInterval_eval, EulerFunction.point_eval]
      have h1 : (GammaDefinableEuler.toPaperGamma α < GammaDefinableEuler.toPaperGamma γ) ↔ α < γ := Iff.rfl
      have h2 : (GammaDefinableEuler.toPaperGamma γ < GammaDefinableEuler.toPaperGamma β) ↔ γ < β := Iff.rfl
      have h3 : (GammaDefinableEuler.toPaperGamma γ = GammaDefinableEuler.toPaperGamma β) ↔ γ = β :=
        GammaDefinableEuler.toPaperGamma.injective.eq_iff
      dsimp only [GammaIndicators.indicatorFamily]
      simp only [h1, h2, h3]
      rcases lt_trichotomy γ β with hγβ | rfl | hβγ
      · by_cases hαγ : α < γ <;> simp [hαγ, hγβ, hγβ.le, hγβ.ne]
      · simp [hαβ]
      · have hnotlt : ¬ γ < β := not_lt_of_gt hβγ
        have hnotle : ¬ γ ≤ β := not_le_of_gt hβγ
        have hne : γ ≠ β := ne_of_gt hβγ
        by_cases hαγ : α < γ <;> simp [hαγ, hnotlt, hnotle, hne])
  rw [chi_b, h, map_add, EulerFunction.totalEuler_openInterval, EulerFunction.totalEuler_point]
  simp [hlt]

/-- **Equation (2.2), open ray `(0, ∞)`** (multiplicatively `{z : 1 < z 0}`): `χ_b((0, ∞)) = 0`
(proved upstream as `GammaCounterweightedRay.positiveRay_integral`). -/
theorem eq_2_2_positive_ray (C : GammaGroundContext 𝕌) :
    chi_b C GammaCounterweightedRay.positiveRay
      (GammaCounterweightedRay.positiveRay_definable C.base) = 0 :=
  GammaCounterweightedRay.positiveRay_integral C.model00 C.uncountable.le C.saturated
    C.base C.small_real C.small_gamma EulerKind.bounded

/-- **Equation (2.2), general open ray `(α, ∞)`**: `χ_b((α, ∞)) = 0`
(proved from `integrateAll_unary_from_euler` and `EulerFunction.totalEuler_ray`). -/
theorem eq_2_2_ray (C : GammaGroundContext 𝕌) (α : GammaU)
    (hdef : GammaOrderLogic.GammaDefinable C.base {z : Fin 1 → GammaU | α < z 0}) :
    chi_b C {z : Fin 1 → GammaU | α < z 0} hdef = 0 := by
  have h := GammaIteratedIntegral.integrateAll_unary_from_euler C.model00 C.uncountable.le
    C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
    (GammaIndicators.indicatorFamily C.base _ hdef)
    (EulerFunction.ray EulerKind.bounded (GammaDefinableEuler.toPaperGamma α))
    (fun γ => by
      rw [EulerFunction.ray_eval]
      have h1 : (GammaDefinableEuler.toPaperGamma α < GammaDefinableEuler.toPaperGamma γ) ↔ α < γ := Iff.rfl
      simp [GammaIndicators.indicatorFamily, h1])
  exact h.trans (EulerFunction.totalEuler_ray EulerKind.bounded _)

/-- A map `T : Γ^d → Γ^n` is rational affine over `C` if there exist `A ∈ M_{n × d}(ℚ)` and
`C`-definable `b ∈ Γ^n` such that `ι (T x j) = ∑ k, A j k • ι (x k) + ι (b j)`. -/
def IsRationalAffineMap (C : GammaGroundContext 𝕌) {d n : ℕ}
    (T : (Fin d → GammaU) → (Fin n → GammaU)) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → GammaU),
    (∀ j, GammaDefinableClosureAtBase C.base (b j)) ∧
    ∀ (x : Fin d → GammaU) (j : Fin n), ι (T x j) = ∑ k : Fin d, A j k • ι (x k) + ι (b j)

/-- A subset `P ⊆ Γ^d` is a full-dimensional bounded open convex polyhedron over `C` if it is a
finite intersection of strict rational halfspaces `{x : ∑ k, L r k • ι (x k) < ι (c r)}` that is
coordinatewise bounded between `C`-definable values `lo ≤ x k ≤ hi`. -/
def IsFullDimBoundedOpenConvexPolyhedron (C : GammaGroundContext 𝕌) {d : ℕ}
    (P : Set (Fin d → GammaU)) : Prop :=
  (∃ (R : ℕ) (L : Fin R → Fin d → ℚ) (c : Fin R → GammaU),
    (∀ r, GammaDefinableClosureAtBase C.base (c r)) ∧
    P = {x | ∀ r, ∑ k : Fin d, L r k • ι (x k) < ι (c r)}) ∧
  ∃ lo hi : GammaU, ∀ x ∈ P, ∀ k : Fin d, lo ≤ x k ∧ x k ≤ hi

/-- A subset `D ⊆ Γ^n` is a bounded relatively open convex polyhedron of dimension `d` over `C` if
it is the image of a nonempty full-dimensional bounded open convex polyhedron `P ⊆ Γ^d` under an
injective rational affine map `T : Γ^d → Γ^n`. -/
def IsBoundedRelOpenConvexPolyhedron (C : GammaGroundContext 𝕌) {n : ℕ} (d : ℕ)
    (D : Set (Fin n → GammaU)) : Prop :=
  ∃ (P : Set (Fin d → GammaU)) (T : (Fin d → GammaU) → (Fin n → GammaU)),
    P.Nonempty ∧ IsFullDimBoundedOpenConvexPolyhedron C P ∧
    IsRationalAffineMap C T ∧ Function.Injective T ∧ D = T '' P

/-- A subset `D ⊆ Γ^n` is a closed (not necessarily bounded) convex polyhedron over `C` if it is a
finite intersection of closed rational halfspaces `{z : ∑ j, L r j • ι (z j) ≤ ι (c r)}`. -/
def IsClosedConvexPolyhedron (C : GammaGroundContext 𝕌) {n : ℕ}
    (D : Set (Fin n → GammaU)) : Prop :=
  ∃ (R : ℕ) (L : Fin R → Fin n → ℚ) (c : Fin R → GammaU),
    (∀ r, GammaDefinableClosureAtBase C.base (c r)) ∧
    D = {z | ∀ r, ∑ j : Fin n, L r j • ι (z j) ≤ ι (c r)}

/-! ### Helper lemmas for rational affine maps and convex polyhedra -/

private theorem gammaProd_map_definable (B : Base (M := 𝕌)) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin n → GammaU) → GammaU) (hf : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (f a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := n) B (1 : GammaU) (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem gammaLinComb_map_definable (B : Base (M := 𝕌)) {n : ℕ} (L : Fin n → ℚ) :
    GammaDefinableMaps.MapDefinable B (fun x : Fin n → GammaU => ∏ k : Fin n, qpow (x k) (L k)) :=
  gammaProd_map_definable B Finset.univ _ fun k _ =>
    GammaCells.qpow_map_definable B _ (GammaDefinableMaps.projection_definable B k) (L k)

private theorem gammaDefinableClosure_of_const_map (B : Base (M := 𝕌)) (d : GammaU)
    (hd : GammaDefinableMaps.MapDefinable B (fun _ : Fin 1 → GammaU => d)) :
    GammaDefinableClosureAtBase B d := by
  refine (GammaOrderLogic.unary_definable_iff B {d}).mp ?_
  have heq := GammaDefinableMaps.equal_maps_definable B
    (fun z : Fin 1 → GammaU => z 0) (fun _ : Fin 1 → GammaU => d)
    (GammaDefinableMaps.projection_definable B (0 : Fin 1)) hd
  exact heq

private theorem gammaDefinableClosure_qpow (B : Base (M := 𝕌)) {c : GammaU}
    (hc : GammaDefinableClosureAtBase B c) (q : ℚ) :
    GammaDefinableClosureAtBase B (qpow c q) :=
  gammaDefinableClosure_of_const_map B (qpow c q)
    (GammaCells.qpow_map_definable B _ (GammaDefinableMaps.constant_definable (n := 1) B c hc) q)

private theorem gammaDefinableClosure_mul (B : Base (M := 𝕌)) {c1 c2 : GammaU}
    (hc1 : GammaDefinableClosureAtBase B c1) (hc2 : GammaDefinableClosureAtBase B c2) :
    GammaDefinableClosureAtBase B (c1 * c2) :=
  gammaDefinableClosure_of_const_map B (c1 * c2)
    (GammaDefinableMaps.mul_definable B _ _
      (GammaDefinableMaps.constant_definable (n := 1) B c1 hc1)
      (GammaDefinableMaps.constant_definable (n := 1) B c2 hc2))

private theorem ι_linComb {n : ℕ} (L : Fin n → ℚ) (x : Fin n → GammaU) :
    ι (∏ k : Fin n, qpow (x k) (L k)) = ∑ k : Fin n, L k • ι (x k) := by
  rw [ι_prod]
  refine Finset.sum_congr rfl fun k _ => ι_qpow (x k) (L k)

private theorem qpow_lt_qpow_iff {q : ℚ} (hq : 0 < q) {a b : GammaU} :
    qpow a q < qpow b q ↔ a < b := by
  have hden : q.den ≠ 0 := q.den_ne_zero
  have hnum : (0 : ℤ) < q.num := Rat.num_pos.mpr hq
  have h1 : StrictMono (fun x : GammaU => x ^ q.den) := pow_left_strictMono hden
  rw [← h1.lt_iff_lt, qpow_pow_den, qpow_pow_den]
  have hnat : q.num = (q.num.toNat : ℤ) := (Int.toNat_of_nonneg hnum.le).symm
  have hne : q.num.toNat ≠ 0 := by omega
  have h2 : StrictMono (fun x : GammaU => x ^ q.num.toNat) := pow_left_strictMono hne
  rw [hnat, zpow_natCast, zpow_natCast, h2.lt_iff_lt]

private theorem qsmul_ι_lt_iff {q : ℚ} (hq : 0 < q) {a b : GammaU} :
    q • ι a < q • ι b ↔ ι a < ι b := by
  rw [← ι_qpow, ← ι_qpow, ι_lt_iff, ι_lt_iff, qpow_lt_qpow_iff hq]

private theorem qsmul_ι_le_iff {q : ℚ} (hq : 0 < q) {a b : GammaU} :
    q • ι a ≤ q • ι b ↔ ι a ≤ ι b := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, qsmul_ι_lt_iff hq]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := congrArg (fun v => q⁻¹ • v) h
  simpa [smul_smul, inv_mul_cancel₀ hq.ne'] using h1

private theorem strictHalfspaces_definable (C : GammaGroundContext 𝕌) {d R : ℕ}
    (L : Fin R → Fin d → ℚ) (c : Fin R → GammaU)
    (hc : ∀ r, GammaDefinableClosureAtBase C.base (c r)) :
    GammaOrderLogic.GammaDefinable C.base
      {x : Fin d → GammaU | ∀ r, ∑ k : Fin d, L r k • ι (x k) < ι (c r)} := by
  have hset : {x : Fin d → GammaU | ∀ r, ∑ k : Fin d, L r k • ι (x k) < ι (c r)} =
      ⋂ r : Fin R, {x : Fin d → GammaU | (∏ k : Fin d, qpow (x k) (L r k)) < c r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_congr' fun r => by rw [← ι_linComb, ι_lt_iff]
  rw [hset]
  refine GammaQuantifierLogic.finite_iInter_definable_base C.base _ fun r => ?_
  exact GammaMapOrder.lt_maps_definable C.base _ _
    (gammaLinComb_map_definable C.base (L r))
    (GammaDefinableMaps.constant_definable C.base (c r) (hc r))

private theorem closedHalfspaces_definable (C : GammaGroundContext 𝕌) {d R : ℕ}
    (L : Fin R → Fin d → ℚ) (c : Fin R → GammaU)
    (hc : ∀ r, GammaDefinableClosureAtBase C.base (c r)) :
    GammaOrderLogic.GammaDefinable C.base
      {x : Fin d → GammaU | ∀ r, ∑ k : Fin d, L r k • ι (x k) ≤ ι (c r)} := by
  have hset : {x : Fin d → GammaU | ∀ r, ∑ k : Fin d, L r k • ι (x k) ≤ ι (c r)} =
      ⋂ r : Fin R, ({x : Fin d → GammaU | c r < (∏ k : Fin d, qpow (x k) (L r k))})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_lt]
    exact forall_congr' fun r => by rw [← ι_linComb, ι_le_iff]
  rw [hset]
  refine GammaQuantifierLogic.finite_iInter_definable_base C.base _ fun r => ?_
  exact GammaRelationLogic.complement_definable_base C.base _
    (GammaMapOrder.lt_maps_definable C.base _ _
      (GammaDefinableMaps.constant_definable C.base (c r) (hc r))
      (gammaLinComb_map_definable C.base (L r)))

private theorem graphOn_ratAffine_definable (C : GammaGroundContext 𝕌) {m n : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable C.base I)
    (T : (Fin m → GammaU) → (Fin n → GammaU)) (haff : IsRationalAffineMap C T) :
    GammaOrderLogic.GammaDefinable C.base (GammaBijectiveRelations.graphOn I T) := by
  obtain ⟨A, b, hb, hT⟩ := haff
  have hTcoord : ∀ (x : Fin m → GammaU) (j : Fin n),
      T x j = (∏ k : Fin m, qpow (x k) (A j k)) * b j := by
    intro x j
    apply ι_injective
    rw [hT x j, ι_mul, ι_linComb]
  have hTdef : ∀ j : Fin n, GammaDefinableMaps.MapDefinable C.base (fun x => T x j) := by
    intro j
    have h := GammaDefinableMaps.mul_definable C.base _ _
      (gammaLinComb_map_definable C.base (A j))
      (GammaDefinableMaps.constant_definable C.base (b j) (hb j))
    convert h using 1
    funext x
    exact hTcoord x j
  have hG : GammaBijectiveRelations.graphOn I T =
      {z : Fin (n + m) → GammaU | z ∘ FiniteTupleBlocks.headIndex n m ∈ I} ∩
      ⋂ j : Fin n, {z : Fin (n + m) → GammaU |
        T (z ∘ FiniteTupleBlocks.headIndex n m) j = z (FiniteTupleBlocks.tailIndex n m j)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hG]
  refine GammaRelationLogic.inter_definable_base C.base _ _
    (GammaRelationLogic.preimage_definable_base C.base I hI (FiniteTupleBlocks.headIndex n m)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base C.base _ fun j => ?_
  exact GammaDefinableMaps.equal_maps_definable C.base _ _
    (GammaDefinableMaps.reindex_definable C.base _ (hTdef j) (FiniteTupleBlocks.headIndex n m))
    (GammaDefinableMaps.projection_definable C.base (FiniteTupleBlocks.tailIndex n m j))

private theorem chi_b_rat_affine_inj_aux (C : GammaGroundContext 𝕌) {m n : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable C.base I)
    (T : (Fin m → GammaU) → (Fin n → GammaU)) (haff : IsRationalAffineMap C T)
    (hinj : Function.Injective T) (hTI : GammaOrderLogic.GammaDefinable C.base (T '' I)) :
    chi_b C (T '' I) hTI = chi_b C I hI :=
  (GammaBijectiveRelations.integrateAll_bijOn C.model00
    Section5.GammaQE.gamma_piecewise_rational_affine C.uncountable.le C.saturated
    C.base C.small_real C.small_gamma C.nontrivial_definable_gamma
    EulerKind.bounded n m I hI (T '' I) hTI T
    (graphOn_ratAffine_definable C I hI T haff)
    (Set.InjOn.bijOn_image hinj.injOn)).symm

private def fmBound {d : ℕ} (L0 : ℚ) (Ltail : Fin d → ℚ) (c : GammaU)
    (y : Fin d → GammaU) : GammaU :=
  qpow c L0⁻¹ * ∏ k : Fin d, qpow (y k) (-(Ltail k / L0))

private theorem ι_fmBound {d : ℕ} (L0 : ℚ) (Ltail : Fin d → ℚ)
    (c : GammaU) (y : Fin d → GammaU) :
    ι (fmBound L0 Ltail c y) = L0⁻¹ • (ι c - ∑ k : Fin d, Ltail k • ι (y k)) := by
  unfold fmBound
  rw [ι_mul, ι_qpow, ι_linComb, smul_sub, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ← neg_smul, div_eq_inv_mul]

private theorem fm_lt_pos {d : ℕ} {L0 : ℚ} (hL0 : 0 < L0) (Ltail : Fin d → ℚ)
    (c a : GammaU) (y : Fin d → GammaU) :
    (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) < ι c) ↔ a < fmBound L0 Ltail c y := by
  have hrhs : ι c - ∑ k : Fin d, Ltail k • ι (y k) =
      ι (c * (∏ k : Fin d, qpow (y k) (Ltail k))⁻¹) := by
    rw [ι_mul, ι_inv, ι_linComb, sub_eq_add_neg]
  have h1 : (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) < ι c) ↔
      L0 • ι a < ι c - ∑ k : Fin d, Ltail k • ι (y k) := lt_sub_iff_add_lt.symm
  rw [h1, ← ι_lt_iff (γ := a), ι_fmBound L0, hrhs, ← ι_qpow a L0,
    ← qsmul_ι_lt_iff (inv_pos.mpr hL0), ι_qpow a L0, smul_smul, inv_mul_cancel₀ hL0.ne', one_smul]

private theorem fm_lt_neg {d : ℕ} {L0 : ℚ} (hL0 : L0 < 0) (Ltail : Fin d → ℚ)
    (c a : GammaU) (y : Fin d → GammaU) :
    (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) < ι c) ↔ fmBound L0 Ltail c y < a := by
  have hneg : 0 < -L0 := neg_pos.mpr hL0
  have h1 : (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) < ι c) ↔
      ∑ k : Fin d, Ltail k • ι (y k) - ι c < (-L0) • ι a := by
    rw [neg_smul L0 (ι a), sub_lt_iff_lt_add, lt_neg_add_iff_add_lt]
  have hlhs : ∑ k : Fin d, Ltail k • ι (y k) - ι c =
      ι ((∏ k : Fin d, qpow (y k) (Ltail k)) * c⁻¹) := by
    rw [ι_mul, ι_inv, ι_linComb, sub_eq_add_neg]
  rw [h1, ← ι_lt_iff (δ := a), ι_fmBound L0, hlhs, ← ι_qpow a (-L0),
    ← qsmul_ι_lt_iff (inv_pos.mpr hneg), ι_qpow a (-L0), smul_smul, inv_mul_cancel₀ hneg.ne', one_smul]
  have hcoeff : (-L0)⁻¹ • ι ((∏ k : Fin d, qpow (y k) (Ltail k)) * c⁻¹) =
      L0⁻¹ • (ι c - ∑ k : Fin d, Ltail k • ι (y k)) := by
    rw [← hlhs, inv_neg, smul_sub, smul_sub, neg_smul L0⁻¹ (ι c),
      neg_smul L0⁻¹ (∑ k : Fin d, Ltail k • ι (y k))]
    abel
  rw [hcoeff]

private theorem fm_le_pos {d : ℕ} {L0 : ℚ} (hL0 : 0 < L0) (Ltail : Fin d → ℚ)
    (c a : GammaU) (y : Fin d → GammaU) :
    (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) ≤ ι c) ↔ a ≤ fmBound L0 Ltail c y := by
  have hrhs : ι c - ∑ k : Fin d, Ltail k • ι (y k) =
      ι (c * (∏ k : Fin d, qpow (y k) (Ltail k))⁻¹) := by
    rw [ι_mul, ι_inv, ι_linComb, sub_eq_add_neg]
  have h1 : (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) ≤ ι c) ↔
      L0 • ι a ≤ ι c - ∑ k : Fin d, Ltail k • ι (y k) := le_sub_iff_add_le.symm
  rw [h1, ← ι_le_iff (γ := a), ι_fmBound L0, hrhs, ← ι_qpow a L0,
    ← qsmul_ι_le_iff (inv_pos.mpr hL0), ι_qpow a L0, smul_smul, inv_mul_cancel₀ hL0.ne', one_smul]

private theorem fm_le_neg {d : ℕ} {L0 : ℚ} (hL0 : L0 < 0) (Ltail : Fin d → ℚ)
    (c a : GammaU) (y : Fin d → GammaU) :
    (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) ≤ ι c) ↔ fmBound L0 Ltail c y ≤ a := by
  have hneg : 0 < -L0 := neg_pos.mpr hL0
  have h1 : (L0 • ι a + ∑ k : Fin d, Ltail k • ι (y k) ≤ ι c) ↔
      ∑ k : Fin d, Ltail k • ι (y k) - ι c ≤ (-L0) • ι a := by
    rw [neg_smul L0 (ι a), sub_le_iff_le_add, le_neg_add_iff_add_le]
  have hlhs : ∑ k : Fin d, Ltail k • ι (y k) - ι c =
      ι ((∏ k : Fin d, qpow (y k) (Ltail k)) * c⁻¹) := by
    rw [ι_mul, ι_inv, ι_linComb, sub_eq_add_neg]
  rw [h1, ← ι_le_iff (δ := a), ι_fmBound L0, hlhs, ← ι_qpow a (-L0),
    ← qsmul_ι_le_iff (inv_pos.mpr hneg), ι_qpow a (-L0), smul_smul, inv_mul_cancel₀ hneg.ne', one_smul]
  have hcoeff : (-L0)⁻¹ • ι ((∏ k : Fin d, qpow (y k) (Ltail k)) * c⁻¹) =
      L0⁻¹ • (ι c - ∑ k : Fin d, Ltail k • ι (y k)) := by
    rw [← hlhs, inv_neg, smul_sub, smul_sub, neg_smul L0⁻¹ (ι c),
      neg_smul L0⁻¹ (∑ k : Fin d, Ltail k • ι (y k))]
    abel
  rw [hcoeff]

private theorem fm_pair_diff {d : ℕ} (L10 L20 : ℚ) (L1t L2t : Fin d → ℚ)
    (c1 c2 : GammaU) (y : Fin d → GammaU) :
    (-L10) • (ι c2 - ∑ k : Fin d, L2t k • ι (y k)) -
      (-L20) • (ι c1 - ∑ k : Fin d, L1t k • ι (y k)) =
      (L20 • ι c1 + (-L10) • ι c2) -
        ∑ k : Fin d, (L20 * L1t k - L10 * L2t k) • ι (y k) := by
  rw [smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  have hsum : (∑ k : Fin d, (-L10) • (L2t k • ι (y k))) -
      (∑ k : Fin d, (-L20) • (L1t k • ι (y k))) =
      ∑ k : Fin d, (L20 * L1t k - L10 * L2t k) • ι (y k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  rw [← hsum, neg_smul L20 (ι c1)]
  abel

private theorem fm_pair_lt {d : ℕ} {L10 L20 : ℚ} (h1 : L10 < 0) (h2 : 0 < L20)
    (L1t L2t : Fin d → ℚ) (c1 c2 : GammaU) (y : Fin d → GammaU) :
    fmBound L10 L1t c1 y < fmBound L20 L2t c2 y ↔
      ∑ k : Fin d, (L20 * L1t k - L10 * L2t k) • ι (y k) <
        ι (qpow c1 L20 * qpow c2 (-L10)) := by
  have hpos : 0 < (-L10) * L20 := mul_pos (neg_pos.mpr h1) h2
  rw [← ι_lt_iff (γ := fmBound L10 L1t c1 y), ← qsmul_ι_lt_iff hpos, ι_fmBound L10, ι_fmBound L20,
    ι_mul, ι_qpow, ι_qpow]
  have hL : ((-L10) * L20) • (L10⁻¹ • (ι c1 - ∑ k : Fin d, L1t k • ι (y k))) =
      (-L20) • (ι c1 - ∑ k : Fin d, L1t k • ι (y k)) := by
    rw [smul_smul]
    congr 1
    field_simp [h1.ne]
  have hR : ((-L10) * L20) • (L20⁻¹ • (ι c2 - ∑ k : Fin d, L2t k • ι (y k))) =
      (-L10) • (ι c2 - ∑ k : Fin d, L2t k • ι (y k)) := by
    rw [smul_smul]
    congr 1
    field_simp [h2.ne']
  rw [hL, hR, ← sub_pos, fm_pair_diff, sub_pos]

private theorem fm_pair_le {d : ℕ} {L10 L20 : ℚ} (h1 : L10 < 0) (h2 : 0 < L20)
    (L1t L2t : Fin d → ℚ) (c1 c2 : GammaU) (y : Fin d → GammaU) :
    fmBound L10 L1t c1 y ≤ fmBound L20 L2t c2 y ↔
      ∑ k : Fin d, (L20 * L1t k - L10 * L2t k) • ι (y k) ≤
        ι (qpow c1 L20 * qpow c2 (-L10)) := by
  have hpos : 0 < (-L10) * L20 := mul_pos (neg_pos.mpr h1) h2
  rw [← ι_le_iff (γ := fmBound L10 L1t c1 y), ← qsmul_ι_le_iff hpos, ι_fmBound L10, ι_fmBound L20,
    ι_mul, ι_qpow, ι_qpow]
  have hL : ((-L10) * L20) • (L10⁻¹ • (ι c1 - ∑ k : Fin d, L1t k • ι (y k))) =
      (-L20) • (ι c1 - ∑ k : Fin d, L1t k • ι (y k)) := by
    rw [smul_smul]
    congr 1
    field_simp [h1.ne]
  have hR : ((-L10) * L20) • (L20⁻¹ • (ι c2 - ∑ k : Fin d, L2t k • ι (y k))) =
      (-L10) • (ι c2 - ∑ k : Fin d, L2t k • ι (y k)) := by
    rw [smul_smul]
    congr 1
    field_simp [h2.ne']
  rw [hL, hR, ← sub_nonneg, fm_pair_diff, sub_nonneg]

private theorem chi_b_fullDim_open_convex_polyhedron (C : GammaGroundContext 𝕌) :
    ∀ {d : ℕ} (P : Set (Fin d → GammaU)) (hP : GammaOrderLogic.GammaDefinable C.base P),
      P.Nonempty → IsFullDimBoundedOpenConvexPolyhedron C P → chi_b C P hP = (-1 : ℤ) ^ d
  | 0, P, hP, hne, _ => by
    obtain ⟨x, hx⟩ := hne
    have h0 : GammaIteratedIntegral.emptyTuple ∈ P := by convert hx
    change (GammaIndicators.indicatorFamily C.base P hP).val GammaIteratedIntegral.emptyTuple = 1
    simp [GammaIndicators.indicatorFamily, h0]
  | d + 1, P, hP, hne, hpoly => by
    obtain ⟨⟨R, L, c, hc, hPeq⟩, ⟨lo, hi, hbd⟩⟩ := hpoly
    let S0 : Finset (Fin R) := Finset.univ.filter fun r => L r 0 = 0
    let Spos : Finset (Fin R) := Finset.univ.filter fun r => 0 < L r 0
    let Sneg : Finset (Fin R) := Finset.univ.filter fun r => L r 0 < 0
    have hmem : ∀ (a : GammaU) (y : Fin d → GammaU),
        Fin.cons a y ∈ P ↔
          (∀ r ∈ S0, ∑ k : Fin d, L r k.succ • ι (y k) < ι (c r)) ∧
          (∀ r ∈ Sneg, fmBound (L r 0) (fun k => L r k.succ) (c r) y < a) ∧
          (∀ r ∈ Spos, a < fmBound (L r 0) (fun k => L r k.succ) (c r) y) := by
      intro a y
      rw [hPeq]
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      constructor
      · intro h
        refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · have hr0 : L r 0 = 0 := (Finset.mem_filter.mp hr).2
          simpa [hr0] using h r
        · have hr0 : L r 0 < 0 := (Finset.mem_filter.mp hr).2
          exact (fm_lt_neg hr0 _ _ _ _).mp (h r)
        · have hr0 : 0 < L r 0 := (Finset.mem_filter.mp hr).2
          exact (fm_lt_pos hr0 _ _ _ _).mp (h r)
      · rintro ⟨h0, hneg, hpos⟩ r
        rcases lt_trichotomy (L r 0) 0 with hr | hr | hr
        · exact (fm_lt_neg hr _ _ _ _).mpr (hneg r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
        · simpa [hr] using h0 r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        · exact (fm_lt_pos hr _ _ _ _).mpr (hpos r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
    obtain ⟨x0, hx0⟩ := hne
    have hcons0 : Fin.cons (x0 0) (Fin.tail x0) ∈ P := by
      simpa only [Fin.cons_self_tail] using hx0
    have hSneg_ne : Sneg.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      obtain ⟨a, ha⟩ := exists_lt (min (x0 0) lo)
      have ha_lt_x0 : a < x0 0 := lt_of_lt_of_le ha (min_le_left _ _)
      have ha_lt_lo : a < lo := lt_of_lt_of_le ha (min_le_right _ _)
      have h0 := (hmem (x0 0) (Fin.tail x0)).mp hcons0
      have haP : Fin.cons a (Fin.tail x0) ∈ P := (hmem a (Fin.tail x0)).mpr
        ⟨h0.1, fun r hr => by simp [hE] at hr,
         fun r hr => lt_trans ha_lt_x0 (h0.2.2 r hr)⟩
      exact not_le_of_gt ha_lt_lo (hbd _ haP 0).1
    have hSpos_ne : Spos.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      obtain ⟨a, ha⟩ := exists_gt (max (x0 0) hi)
      have hx0_lt_a : x0 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
      have hi_lt_a : hi < a := lt_of_le_of_lt (le_max_right _ _) ha
      have h0 := (hmem (x0 0) (Fin.tail x0)).mp hcons0
      have haP : Fin.cons a (Fin.tail x0) ∈ P := (hmem a (Fin.tail x0)).mpr
        ⟨h0.1, fun r hr => lt_trans (h0.2.1 r hr) hx0_lt_a,
         fun r hr => by simp [hE] at hr⟩
      exact not_le_of_gt hi_lt_a (hbd _ haP 0).2
    let α : (Fin d → GammaU) → GammaU := fun y =>
      Sneg.sup' hSneg_ne fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
    let β : (Fin d → GammaU) → GammaU := fun y =>
      Spos.inf' hSpos_ne fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
    let P' : Set (Fin d → GammaU) := {y | ∃ a : GammaU, Fin.cons a y ∈ P}
    have hP'_def : GammaOrderLogic.GammaDefinable C.base P' :=
      GammaRelationLogic.exists_definable_base C.base P hP
    have hP'_iff : ∀ y, y ∈ P' ↔
        (∀ r ∈ S0, ∑ k : Fin d, L r k.succ • ι (y k) < ι (c r)) ∧
        (∀ r1 ∈ Sneg, ∀ r2 ∈ Spos,
          fmBound (L r1 0) (fun k => L r1 k.succ) (c r1) y <
            fmBound (L r2 0) (fun k => L r2 k.succ) (c r2) y) := by
      intro y
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨h0, hneg, hpos⟩ := (hmem a y).mp ha
        exact ⟨h0, fun r1 hr1 r2 hr2 => lt_trans (hneg r1 hr1) (hpos r2 hr2)⟩
      · rintro ⟨h0, hpair⟩
        have hαβ : α y < β y := by
          rw [Finset.sup'_lt_iff]
          intro r1 hr1
          rw [Finset.lt_inf'_iff]
          intro r2 hr2
          exact hpair r1 hr1 r2 hr2
        obtain ⟨a, hαa, haβ⟩ := exists_between hαβ
        refine ⟨a, (hmem a y).mpr ⟨h0, fun r1 hr1 => ?_, fun r2 hr2 => ?_⟩⟩
        · exact lt_of_le_of_lt (Finset.le_sup' (f := fun r =>
            fmBound (L r 0) (fun k => L r k.succ) (c r) y) hr1) hαa
        · exact lt_of_lt_of_le haβ (Finset.inf'_le (f := fun r =>
            fmBound (L r 0) (fun k => L r k.succ) (c r) y) hr2)
    have hαβ_of_P' : ∀ y ∈ P', α y < β y := by
      intro y hy
      obtain ⟨_, hpair⟩ := (hP'_iff y).mp hy
      rw [Finset.sup'_lt_iff]
      intro r1 hr1
      rw [Finset.lt_inf'_iff]
      intro r2 hr2
      exact hpair r1 hr1 r2 hr2
    have hfiber : ∀ y ∈ P', ∀ a : GammaU, Fin.cons a y ∈ P ↔ α y < a ∧ a < β y := by
      intro y hy a
      rw [hmem a y, and_iff_right ((hP'_iff y).mp hy).1]
      simp only [α, β, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
    have hP'_ne : P'.Nonempty := ⟨Fin.tail x0, x0 0, hcons0⟩
    have hP'_poly : IsFullDimBoundedOpenConvexPolyhedron C P' := by
      refine ⟨?_, lo, hi, ?_⟩
      · let idx := {r : Fin R // r ∈ S0} ⊕ ({r : Fin R // r ∈ Sneg} × {r : Fin R // r ∈ Spos})
        let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
        let L' : idx → Fin d → ℚ := fun s => match s with
          | Sum.inl r => fun k => L r.1 k.succ
          | Sum.inr ⟨r1, r2⟩ => fun k => L r2.1 0 * L r1.1 k.succ - L r1.1 0 * L r2.1 k.succ
        let c' : idx → GammaU := fun s => match s with
          | Sum.inl r => c r.1
          | Sum.inr ⟨r1, r2⟩ => qpow (c r1.1) (L r2.1 0) * qpow (c r2.1) (-L r1.1 0)
        refine ⟨Fintype.card idx, fun i => L' (e i), fun i => c' (e i), fun i => ?_, ?_⟩
        · dsimp only
          cases h : e i with
          | inl r =>
            simpa only [c'] using hc r.1
          | inr p =>
            simpa only [c'] using gammaDefinableClosure_mul C.base
              (gammaDefinableClosure_qpow C.base (hc p.1.1) (L p.2.1 0))
              (gammaDefinableClosure_qpow C.base (hc p.2.1) (-L p.1.1 0))
        · ext y
          rw [hP'_iff y]
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h0, hpair⟩ i
            cases h : e i with
            | inl r => exact h0 r.1 r.2
            | inr p =>
              have hr1 : L p.1.1 0 < 0 := (Finset.mem_filter.mp p.1.2).2
              have hr2 : 0 < L p.2.1 0 := (Finset.mem_filter.mp p.2.2).2
              exact (fm_pair_lt hr1 hr2 _ _ _ _ y).mp (hpair p.1.1 p.1.2 p.2.1 p.2.2)
          · intro hall
            refine ⟨fun r hr => ?_, fun r1 hr1 r2 hr2 => ?_⟩
            · have hi := hall (e.symm (Sum.inl ⟨r, hr⟩))
              simpa [e.apply_symm_apply, L', c'] using hi
            · have hi := hall (e.symm (Sum.inr (⟨r1, hr1⟩, ⟨r2, hr2⟩)))
              simp only [e.apply_symm_apply, L', c'] at hi
              exact (fm_pair_lt (Finset.mem_filter.mp hr1).2
                (Finset.mem_filter.mp hr2).2 _ _ _ _ y).mpr hi
      · rintro y ⟨a, ha⟩ k
        simpa only [Fin.cons_succ] using hbd (Fin.cons a y) ha k.succ
    have hstep : GammaWeightedFamilies.integrateFirst C.model00 C.uncountable.le C.saturated
        C.base C.small_real C.small_gamma EulerKind.bounded d
        (GammaIndicators.indicatorFamily C.base P hP) =
        (-1 : ℤ) • GammaIndicators.indicatorFamily C.base P' hP'_def := by
      refine GammaCellUnboundedSections.integrateFirst_specified C.model00 C.uncountable.le
        C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
        (GammaIndicators.indicatorFamily C.base P hP) P' hP'_def
        (fun y => EulerFunction.openInterval EulerKind.bounded
          (GammaDefinableEuler.toPaperGamma (α y)) (GammaDefinableEuler.toPaperGamma (β y)))
        (-1) ?_ ?_
      · intro y a
        by_cases hy : y ∈ P'
        · rw [ite_eq_left hy, EulerFunction.openInterval_eval]
          have h1 : GammaDefinableEuler.toPaperGamma (α y) < GammaDefinableEuler.toPaperGamma a ↔
              α y < a := Iff.rfl
          have h2 : GammaDefinableEuler.toPaperGamma a < GammaDefinableEuler.toPaperGamma (β y) ↔
              a < β y := Iff.rfl
          simp only [GammaIndicators.indicatorFamily, hfiber y hy a, h1, h2]
        · rw [ite_eq_right hy]
          have hnot : Fin.cons a y ∉ P := fun ha => hy ⟨a, ha⟩
          simp [GammaIndicators.indicatorFamily, hnot]
      · intro y hy
        rw [EulerFunction.totalEuler_openInterval]
        have hlt : GammaDefinableEuler.toPaperGamma (α y) <
            GammaDefinableEuler.toPaperGamma (β y) := hαβ_of_P' y hy
        simp [hlt]
    have hchi : chi_b C P hP =
        GammaIteratedIntegral.integrateAll C.model00 C.uncountable.le C.saturated C.base
          C.small_real C.small_gamma EulerKind.bounded d
          (GammaWeightedFamilies.integrateFirst C.model00 C.uncountable.le C.saturated
            C.base C.small_real C.small_gamma EulerKind.bounded d
            (GammaIndicators.indicatorFamily C.base P hP)) := rfl
    rw [hchi, hstep, map_zsmul]
    change (-1 : ℤ) * chi_b C P' hP'_def = (-1 : ℤ) ^ (d + 1)
    rw [chi_b_fullDim_open_convex_polyhedron C P' hP'_def hP'_ne hP'_poly, pow_succ']

/-- **Polyhedral value of `χ_b` (open bounded case)**: `χ_b(D) = (−1)^{\dim D}` for any nonempty
bounded relatively open convex polyhedron `D ⊆ Γ^n` of dimension `d`. -/
theorem chi_b_open_convex_polyhedron (C : GammaGroundContext 𝕌) {n : ℕ} (d : ℕ)
    (D : Set (Fin n → GammaU)) (hD : GammaOrderLogic.GammaDefinable C.base D)
    (_hpoly : IsBoundedRelOpenConvexPolyhedron C d D) :
    chi_b C D hD = (-1 : ℤ) ^ d := by
  obtain ⟨P, T, hPne, hPpoly, haff, hinj, rfl⟩ := _hpoly
  have hPdef : GammaOrderLogic.GammaDefinable C.base P := by
    obtain ⟨⟨R, L, c, hc, rfl⟩, _⟩ := hPpoly
    exact strictHalfspaces_definable C L c hc
  rw [chi_b_rat_affine_inj_aux C P hPdef T haff hinj hD]
  exact chi_b_fullDim_open_convex_polyhedron C P hPdef hPne hPpoly

/-- **Polyhedral value of `χ_b` (closed case)**: `χ_b(D) = 1` for any nonempty closed (not
necessarily bounded) convex polyhedron `D ⊆ Γ^n`. -/
theorem chi_b_closed_convex_polyhedron (C : GammaGroundContext 𝕌) {n : ℕ}
    (D : Set (Fin n → GammaU)) (hD : GammaOrderLogic.GammaDefinable C.base D)
    (_hnonempty : D.Nonempty) (_hpoly : IsClosedConvexPolyhedron C D) :
    chi_b C D hD = 1 := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := _hnonempty
    have h0 : GammaIteratedIntegral.emptyTuple ∈ D := by convert hx
    change (GammaIndicators.indicatorFamily C.base D hD).val GammaIteratedIntegral.emptyTuple = 1
    simp [GammaIndicators.indicatorFamily, h0]
  | succ d ih =>
    obtain ⟨R, L, c, hc, hDeq⟩ := _hpoly
    let S0 : Finset (Fin R) := Finset.univ.filter fun r => L r 0 = 0
    let Spos : Finset (Fin R) := Finset.univ.filter fun r => 0 < L r 0
    let Sneg : Finset (Fin R) := Finset.univ.filter fun r => L r 0 < 0
    have hmem : ∀ (a : GammaU) (y : Fin d → GammaU),
        Fin.cons a y ∈ D ↔
          (∀ r ∈ S0, ∑ k : Fin d, L r k.succ • ι (y k) ≤ ι (c r)) ∧
          (∀ r ∈ Sneg, fmBound (L r 0) (fun k => L r k.succ) (c r) y ≤ a) ∧
          (∀ r ∈ Spos, a ≤ fmBound (L r 0) (fun k => L r k.succ) (c r) y) := by
      intro a y
      rw [hDeq]
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      constructor
      · intro h
        refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · have hr0 : L r 0 = 0 := (Finset.mem_filter.mp hr).2
          simpa [hr0] using h r
        · have hr0 : L r 0 < 0 := (Finset.mem_filter.mp hr).2
          exact (fm_le_neg hr0 _ _ _ _).mp (h r)
        · have hr0 : 0 < L r 0 := (Finset.mem_filter.mp hr).2
          exact (fm_le_pos hr0 _ _ _ _).mp (h r)
      · rintro ⟨h0, hneg, hpos⟩ r
        rcases lt_trichotomy (L r 0) 0 with hr | hr | hr
        · exact (fm_le_neg hr _ _ _ _).mpr (hneg r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
        · simpa [hr] using h0 r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        · exact (fm_le_pos hr _ _ _ _).mpr (hpos r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
    let D' : Set (Fin d → GammaU) := {y | ∃ a : GammaU, Fin.cons a y ∈ D}
    have hD'_def : GammaOrderLogic.GammaDefinable C.base D' :=
      GammaRelationLogic.exists_definable_base C.base D hD
    obtain ⟨x0, hx0⟩ := _hnonempty
    have hD'_ne : D'.Nonempty := ⟨Fin.tail x0, x0 0, by simpa only [Fin.cons_self_tail] using hx0⟩
    have hD'_iff : ∀ y, y ∈ D' ↔
        (∀ r ∈ S0, ∑ k : Fin d, L r k.succ • ι (y k) ≤ ι (c r)) ∧
        (∀ r1 ∈ Sneg, ∀ r2 ∈ Spos,
          fmBound (L r1 0) (fun k => L r1 k.succ) (c r1) y ≤
            fmBound (L r2 0) (fun k => L r2 k.succ) (c r2) y) := by
      intro y
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨h0, hneg, hpos⟩ := (hmem a y).mp ha
        exact ⟨h0, fun r1 hr1 r2 hr2 => le_trans (hneg r1 hr1) (hpos r2 hr2)⟩
      · rintro ⟨h0, hpair⟩
        by_cases hN : Sneg.Nonempty
        · let α := Sneg.sup' hN fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
          refine ⟨α, (hmem α y).mpr ⟨h0, fun r1 hr1 => Finset.le_sup' (f := fun r =>
            fmBound (L r 0) (fun k => L r k.succ) (c r) y) hr1, fun r2 hr2 => ?_⟩⟩
          exact Finset.sup'_le hN _ fun r1 hr1 => hpair r1 hr1 r2 hr2
        · rw [Finset.not_nonempty_iff_eq_empty] at hN
          by_cases hP : Spos.Nonempty
          · let β := Spos.inf' hP fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
            refine ⟨β, (hmem β y).mpr ⟨h0, fun r1 hr1 => by simp [hN] at hr1,
              fun r2 hr2 => Finset.inf'_le (f := fun r =>
                fmBound (L r 0) (fun k => L r k.succ) (c r) y) hr2⟩⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hP
            exact ⟨1, (hmem 1 y).mpr ⟨h0, fun r1 hr1 => by simp [hN] at hr1,
              fun r2 hr2 => by simp [hP] at hr2⟩⟩
    have hD'_poly : IsClosedConvexPolyhedron C D' := by
      let idx := {r : Fin R // r ∈ S0} ⊕ ({r : Fin R // r ∈ Sneg} × {r : Fin R // r ∈ Spos})
      let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
      let L' : idx → Fin d → ℚ := fun s => match s with
        | Sum.inl r => fun k => L r.1 k.succ
        | Sum.inr ⟨r1, r2⟩ => fun k => L r2.1 0 * L r1.1 k.succ - L r1.1 0 * L r2.1 k.succ
      let c' : idx → GammaU := fun s => match s with
        | Sum.inl r => c r.1
        | Sum.inr ⟨r1, r2⟩ => qpow (c r1.1) (L r2.1 0) * qpow (c r2.1) (-L r1.1 0)
      refine ⟨Fintype.card idx, fun i => L' (e i), fun i => c' (e i), fun i => ?_, ?_⟩
      · dsimp only
        cases h : e i with
        | inl r => simpa only [c'] using hc r.1
        | inr p =>
          simpa only [c'] using gammaDefinableClosure_mul C.base
            (gammaDefinableClosure_qpow C.base (hc p.1.1) (L p.2.1 0))
            (gammaDefinableClosure_qpow C.base (hc p.2.1) (-L p.1.1 0))
      · ext y
        rw [hD'_iff y]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h0, hpair⟩ i
          cases h : e i with
          | inl r => exact h0 r.1 r.2
          | inr p =>
            have hr1 : L p.1.1 0 < 0 := (Finset.mem_filter.mp p.1.2).2
            have hr2 : 0 < L p.2.1 0 := (Finset.mem_filter.mp p.2.2).2
            exact (fm_pair_le hr1 hr2 _ _ _ _ y).mp (hpair p.1.1 p.1.2 p.2.1 p.2.2)
        · intro hall
          refine ⟨fun r hr => ?_, fun r1 hr1 r2 hr2 => ?_⟩
          · have hi := hall (e.symm (Sum.inl ⟨r, hr⟩))
            simpa [e.apply_symm_apply, L', c'] using hi
          · have hi := hall (e.symm (Sum.inr (⟨r1, hr1⟩, ⟨r2, hr2⟩)))
            simp only [e.apply_symm_apply, L', c'] at hi
            exact (fm_pair_le (Finset.mem_filter.mp hr1).2
              (Finset.mem_filter.mp hr2).2 _ _ _ _ y).mpr hi
    have hstep : GammaWeightedFamilies.integrateFirst C.model00 C.uncountable.le C.saturated
        C.base C.small_real C.small_gamma EulerKind.bounded d
        (GammaIndicators.indicatorFamily C.base D hD) =
        (1 : ℤ) • GammaIndicators.indicatorFamily C.base D' hD'_def := by
      by_cases hN : Sneg.Nonempty
      · by_cases hP : Spos.Nonempty
        · let α : (Fin d → GammaU) → GammaU := fun y =>
            Sneg.sup' hN fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
          let β : (Fin d → GammaU) → GammaU := fun y =>
            Spos.inf' hP fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
          refine GammaCellUnboundedSections.integrateFirst_specified C.model00 C.uncountable.le
            C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
            (GammaIndicators.indicatorFamily C.base D hD) D' hD'_def
            (fun y => EulerFunction.closedInterval EulerKind.bounded
              (GammaDefinableEuler.toPaperGamma (α y)) (GammaDefinableEuler.toPaperGamma (β y)))
            1 ?_ ?_
          · intro y a
            by_cases hy : y ∈ D'
            · rw [ite_eq_left hy, EulerFunction.closedInterval_eval]
              have h0 := ((hD'_iff y).mp hy).1
              have h1 : GammaDefinableEuler.toPaperGamma (α y) ≤
                  GammaDefinableEuler.toPaperGamma a ↔ α y ≤ a := Iff.rfl
              have h2 : GammaDefinableEuler.toPaperGamma a ≤
                  GammaDefinableEuler.toPaperGamma (β y) ↔ a ≤ β y := Iff.rfl
              have hfib : Fin.cons a y ∈ D ↔ α y ≤ a ∧ a ≤ β y := by
                rw [hmem a y, and_iff_right h0]
                simp only [α, β, Finset.sup'_le_iff, Finset.le_inf'_iff]
              simp only [GammaIndicators.indicatorFamily, hfib, h1, h2]
            · rw [ite_eq_right hy]
              have hnot : Fin.cons a y ∉ D := fun ha => hy ⟨a, ha⟩
              simp [GammaIndicators.indicatorFamily, hnot]
          · intro y hy
            rw [EulerFunction.totalEuler_closedInterval]
            have hle : GammaDefinableEuler.toPaperGamma (α y) ≤
                GammaDefinableEuler.toPaperGamma (β y) := by
              change α y ≤ β y
              rw [Finset.sup'_le_iff]
              intro r1 hr1
              rw [Finset.le_inf'_iff]
              intro r2 hr2
              exact ((hD'_iff y).mp hy).2 r1 hr1 r2 hr2
            simp [hle]
        · rw [Finset.not_nonempty_iff_eq_empty] at hP
          let α : (Fin d → GammaU) → GammaU := fun y =>
            Sneg.sup' hN fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
          refine GammaCellUnboundedSections.integrateFirst_specified C.model00 C.uncountable.le
            C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
            (GammaIndicators.indicatorFamily C.base D hD) D' hD'_def
            (fun y => EulerFunction.ray EulerKind.bounded (GammaDefinableEuler.toPaperGamma (α y)) +
              EulerFunction.point EulerKind.bounded (GammaDefinableEuler.toPaperGamma (α y)))
            1 ?_ ?_
          · intro y a
            by_cases hy : y ∈ D'
            · rw [ite_eq_left hy, EulerFunction.eval_add, EulerFunction.ray_eval,
                EulerFunction.point_eval]
              have h0 := ((hD'_iff y).mp hy).1
              have hfib : Fin.cons a y ∈ D ↔ α y ≤ a := by
                rw [hmem a y, and_iff_right h0]
                simp [hP, α, Finset.sup'_le_iff]
              have h1 : GammaDefinableEuler.toPaperGamma (α y) <
                  GammaDefinableEuler.toPaperGamma a ↔ α y < a := Iff.rfl
              have h2 : GammaDefinableEuler.toPaperGamma a =
                  GammaDefinableEuler.toPaperGamma (α y) ↔ a = α y :=
                GammaDefinableEuler.toPaperGamma.injective.eq_iff
              simp only [GammaIndicators.indicatorFamily, hfib, h1, h2]
              rcases lt_trichotomy (α y) a with hlt | heq | hgt
              · simp [hlt, hlt.le, hlt.ne']
              · simp [heq]
              · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hgt.ne]
            · rw [ite_eq_right hy]
              have hnot : Fin.cons a y ∉ D := fun ha => hy ⟨a, ha⟩
              simp [GammaIndicators.indicatorFamily, hnot]
          · intro y _
            rw [map_add, EulerFunction.totalEuler_ray, EulerFunction.totalEuler_point]
            rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hN
        by_cases hP : Spos.Nonempty
        · let β : (Fin d → GammaU) → GammaU := fun y =>
            Spos.inf' hP fun r => fmBound (L r 0) (fun k => L r k.succ) (c r) y
          refine GammaCellUnboundedSections.integrateFirst_specified C.model00 C.uncountable.le
            C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
            (GammaIndicators.indicatorFamily C.base D hD) D' hD'_def
            (fun y => EulerFunction.leftRay EulerKind.bounded
                (GammaDefinableEuler.toPaperGamma (β y)) +
              EulerFunction.point EulerKind.bounded (GammaDefinableEuler.toPaperGamma (β y)))
            1 ?_ ?_
          · intro y a
            by_cases hy : y ∈ D'
            · rw [ite_eq_left hy, EulerFunction.eval_add, EulerFunction.leftRay_eval,
                EulerFunction.point_eval]
              have h0 := ((hD'_iff y).mp hy).1
              have hfib : Fin.cons a y ∈ D ↔ a ≤ β y := by
                rw [hmem a y, and_iff_right h0]
                simp [hN, β, Finset.le_inf'_iff]
              have h1 : GammaDefinableEuler.toPaperGamma a <
                  GammaDefinableEuler.toPaperGamma (β y) ↔ a < β y := Iff.rfl
              have h2 : GammaDefinableEuler.toPaperGamma a =
                  GammaDefinableEuler.toPaperGamma (β y) ↔ a = β y :=
                GammaDefinableEuler.toPaperGamma.injective.eq_iff
              simp only [GammaIndicators.indicatorFamily, hfib, h1, h2]
              rcases lt_trichotomy a (β y) with hlt | heq | hgt
              · simp [hlt, hlt.le, hlt.ne]
              · simp [heq]
              · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hgt.ne']
            · rw [ite_eq_right hy]
              have hnot : Fin.cons a y ∉ D := fun ha => hy ⟨a, ha⟩
              simp [GammaIndicators.indicatorFamily, hnot]
          · intro y _
            rw [map_add, EulerFunction.totalEuler_leftRay, EulerFunction.totalEuler_point]
            rfl
        · rw [Finset.not_nonempty_iff_eq_empty] at hP
          refine GammaCellUnboundedSections.integrateFirst_specified C.model00 C.uncountable.le
            C.saturated C.base C.small_real C.small_gamma EulerKind.bounded
            (GammaIndicators.indicatorFamily C.base D hD) D' hD'_def
            (fun _ => EulerFunction.line EulerKind.bounded) 1 ?_ ?_
          · intro y a
            by_cases hy : y ∈ D'
            · rw [ite_eq_left hy, EulerFunction.line_eval]
              have h0 := ((hD'_iff y).mp hy).1
              have hfib : Fin.cons a y ∈ D := (hmem a y).mpr
                ⟨h0, fun r hr => by simp [hN] at hr, fun r hr => by simp [hP] at hr⟩
              simp [GammaIndicators.indicatorFamily, hfib]
            · rw [ite_eq_right hy]
              have hnot : Fin.cons a y ∉ D := fun ha => hy ⟨a, ha⟩
              simp [GammaIndicators.indicatorFamily, hnot]
          · intro y _
            rw [EulerFunction.totalEuler_line]
            rfl
    have hchi : chi_b C D hD =
        GammaIteratedIntegral.integrateAll C.model00 C.uncountable.le C.saturated C.base
          C.small_real C.small_gamma EulerKind.bounded d
          (GammaWeightedFamilies.integrateFirst C.model00 C.uncountable.le C.saturated
            C.base C.small_real C.small_gamma EulerKind.bounded d
            (GammaIndicators.indicatorFamily C.base D hD)) := rfl
    rw [hchi, hstep, one_smul]
    exact ih D' hD'_def hD'_ne hD'_poly

/-- **Invariance of `χ_b` under definable bijections** (including all injective rational affine
maps and all piecewise rational affine injections with finitely many polyhedral pieces!):
already proved upstream in full generality as `GammaBijectiveRelations.integrateAll_bijOn`. -/
theorem chi_b_definable_bijection (C : GammaGroundContext 𝕌) {m n : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable C.base I)
    (J : Set (Fin n → GammaU)) (hJ : GammaOrderLogic.GammaDefinable C.base J)
    (T : (Fin m → GammaU) → (Fin n → GammaU))
    (hT : GammaOrderLogic.GammaDefinable C.base (GammaBijectiveRelations.graphOn I T))
    (hbij : Set.BijOn T I J) :
    chi_b C I hI = chi_b C J hJ :=
  GammaBijectiveRelations.integrateAll_bijOn C.model00
    Section5.GammaQE.gamma_piecewise_rational_affine C.uncountable.le C.saturated
    C.base C.small_real C.small_gamma C.nontrivial_definable_gamma
    EulerKind.bounded n m I hI J hJ T hT hbij

/-- Corollary: `χ_b` is invariant under injective rational affine maps `T : Γ^m → Γ^n`. -/
theorem chi_b_rat_affine_inj (C : GammaGroundContext 𝕌) {m n : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable C.base I)
    (T : (Fin m → GammaU) → (Fin n → GammaU)) (_haff : IsRationalAffineMap C T)
    (_hinj : Function.Injective T) (hTI : GammaOrderLogic.GammaDefinable C.base (T '' I)) :
    chi_b C (T '' I) hTI = chi_b C I hI :=
  chi_b_rat_affine_inj_aux C I hI T _haff _hinj hTI

/-! ### The comparison isomorphism `Θ : !K RES ≃+* K^{μ̂} Var_ℂ` and Kummer coordinates (2.3) -/

/-! ## The comparison `Θ` and equation (2.3) -/

/-- `Θ([𝔾_m]) = [𝔾_m]` (`ambientPuiseuxComparison_nativeTorusClass`). -/
theorem Theta_torus : ThetaEquiv (torusRES S_base) = torusVar :=
  ambientPuiseuxComparison_nativeTorusClass ambient.hc ambient.e S_base ambient.hB ambient.hγ

/-- `Θ([γ^♯]) = [𝔾_m]` with the trivial action for every rational `γ ∈ ℚ`. -/
theorem Theta_ratSharp (q : ℚ) :
    ThetaEquiv (RESDimensionFreeReduction.fromOrdinary S_base (RESOrdinaryRing.objectClass
      (RESFibreObjects.fibre S_base (ratVal q) 1
        ((ratVal_definable_S q).mono subset_rfl (Set.empty_subset _))
        (GammaGroupNames.one_definable_base S_base)))) = torusVar := by
  rw [← RESDimensionFreeReduction.fromGradedReduced_raw, RESOrdinaryReduction.fibre_class]
  exact Theta_torus

section Eq23

local instance eq23CarrierStructure : LRV.Structure Carrier := canonicalInterpret
local instance eq23CarrierModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private theorem carrier_value_of_elementary_vrv_eq_ratVal
    (x : CanonicalRV.RVSort Carrier) (q : ℚ)
    (h : Values.vrv (elementaryRVMap ambient.e x) = (ratVal q).val) :
    value (taggedRVEquiv x) = (q : WithTop ℚ) := by
  obtain ⟨a, ha⟩ := CanonicalRV.encodedRv_surjective x
  let f : Section5.PuiseuxSeries ℂ := taggedFieldEquiv a
  have haf : a = taggedFieldEquiv.symm f := (taggedFieldEquiv.symm_apply_apply a).symm
  have hx_val : x.val = Sum.inr (rvOfField f) := by
    rw [← ha, haf]
    change (if ∀ i : Fin 1, @sortEval Carrier interpret .vf
        ((![Sum.inl f] : Fin 1 → Carrier) i) then Sum.inr (rvOfField f) else _) = _
    exact ite_eq_left (by intro i; fin_cases i; trivial)
  have htag : taggedRVEquiv x = rvOfField f := by
    change rvPart x.val = rvOfField f
    rw [hx_val]
    rfl
  have hel : elementaryRVMap ambient.e x = CanonicalRV.encodedRv (ambientPuiseuxFieldHom ambient.e f) := by
    apply Subtype.ext
    rw [ambientPuiseux_rv_val ambient.e f]
    change ambient.e x.val = ambient.e (Sum.inr (rvOfField f))
    rw [hx_val]
  have hv : (ratVal q).val = Values.vfValueHom (ambientPuiseuxFieldHom ambient.e f) := by
    rw [← h, hel]
    rfl
  have hfne : f ≠ 0 := by
    intro hf0
    apply (ratVal q).property
    rw [hv, hf0, map_zero]
    change Values.vrv (CanonicalRV.encodedRv (0 : VFU)) = Values.infinity
    rw [Values.vrv_eq_infinity_iff, ValuedModelMap.encodedRv_zero]
    rfl
  have hgam : ratVal q = qpow (uniformizerValue ambient) (f : HahnSeries ℚ ℂ).order :=
    PuiseuxValues.gamma_of_ambient ambient f hfne (ratVal q) hv
  have hι := congrArg ι hgam
  rw [ι_qpow, ι_qpow] at hι
  have hpos : (0 : Hull GammaU) < ι tVal := pos_ι_of_one_lt (one_lt_uniformizerValue ambient)
  have hq : q = (f : HahnSeries ℚ ℂ).order := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (smul_lt_smul_iff_of_pos_right hpos).mpr hlt
      exact lt_irrefl _ (hι ▸ h1)
    · have h1 := (smul_lt_smul_iff_of_pos_right hpos).mpr hgt
      exact lt_irrefl _ (hι ▸ h1)
  have hfcoe : (f : HahnSeries ℚ ℂ) ≠ 0 := fun h0 => hfne (Subtype.ext h0)
  rw [htag, rvOfField_value f, (HahnSeries.order_eq_orderTop_of_ne_zero hfcoe).symm, ← hq]

private theorem ambient_e_rvZero :
    ambient.e (Sum.inr (none : RV)) = (iRVZero : 𝕌) := by
  have h0 : (Sum.inr (none : RV) : Carrier) = iRVZero := rfl
  rw [h0]
  have hf := ambient.e.map_fun Fn.rvZero Fin.elim0
  have he : ambient.e ∘ (Fin.elim0 : Fin 0 → Carrier) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [he] at hf
  exact hf

private theorem eq_2_3_core {r : ℕ} (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) r))
    (n : ℕ+) (a : Fin r → ℤ)
    (hβ : ∀ v ∈ V.carrier, ∀ j : Fin r, Values.vrv (v j).val = (ratVal ((a j : ℚ) / (n : ℕ))).val) :
    ∃ X : DiagonalConstructible.Object, ∃ hr : X.arity = r,
      (∀ j : Fin r, X.weights (j.cast hr.symm) = (a j : ℚ) / (n : ℕ)) ∧
      X.domain = {c : Fin X.arity → ℂ | (∀ i, c i ≠ 0) ∧
        ∃ v ∈ V.carrier, ∀ j : Fin r,
          (v j).val.val = ambient.e (Sum.inr (finiteFrame n a (fun k => c (k.cast hr.symm)) j))} ∧
      ThetaEquiv (unitRESClass S_context V) = dcClass X := by
  let A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) r) :=
    (gammaGroundRVUnitToRVMap V).image
  let q : Fin r → ℚ := fun j => (a j : ℚ) / (n : ℕ)
  have hAfin : GammaRVFiniteValues ambient.hc S_base A := by
    refine (Set.finite_singleton (fun j : Fin r => (ratVal (q j)).val)).subset ?_
    rintro _ ⟨u, ⟨v, rfl⟩, rfl⟩
    change (fun j => Values.vrv (v.val j).val) = fun j => (ratVal (q j)).val
    funext j
    exact hβ v.val v.property j
  let R : GammaGroundRESObject ambient.hc S_base r :=
    nativeRESObjectOfGammaSet ambient.hc S_base A hAfin
  let C : RVMeasuredCharts.RESChart S_base r := Section3RVChartBridge.chartRES R
  have hunit_eq : unitRESClass S_context V = nativeRESChartClass C := by
    unfold unitRESClass nativeUnitRVSetValue nativeRVSetValue
    have hchart : Section3RVChartBridge.chart (nativeRVObjectOfGammaSet A) = C.toChart := rfl
    rw [hchart, ← RVOrdinaryMaps.ofRES_class S_base C, nativeRVEvaluation_res]
    rfl
  obtain ⟨D, hD, hDmem, hTheta⟩ :=
    Truncation.ambient_chart_class ambient.hc ambient.e S_base ambient.hB ambient.hγ C
  have hD_iff : ∀ x : Fin r → CanonicalRV.RVSort Carrier,
      x ∈ D.carrier ↔ ∃ v ∈ V.carrier, ∀ j : Fin r, (v j).val.val = ambient.e (x j).val := by
    intro x
    rw [hDmem x]
    change (fun i => ambient.e (x i).val) ∈ rvValues '' A.carrier ↔ _
    constructor
    · rintro ⟨u, ⟨v, rfl⟩, hu⟩
      refine ⟨v.val, v.property, fun j => ?_⟩
      exact congrFun hu j
    · rintro ⟨v, hv, hveq⟩
      refine ⟨fun j => (v j).val, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
      funext j
      exact hveq j
  have hsupp : RationalFrameSupport q D := by
    intro x hx j
    obtain ⟨v, hv, hveq⟩ := (hD_iff x).mp hx
    right
    have hel : elementaryRVMap ambient.e (x j) = (v j).val := Subtype.ext (hveq j).symm
    have hvrv : Values.vrv (elementaryRVMap ambient.e (x j)) = (ratVal (q j)).val := by
      rw [hel]
      exact hβ v hv j
    exact carrier_value_of_elementary_vrv_eq_ratVal (x j) (q j) hvrv
  let X0 : DiagonalConstructible.Object := framedObject q D
  have hdom0 : X0.domain = {c : Fin r → ℂ | (∀ i, c i ≠ 0) ∧
      ∃ v ∈ V.carrier, ∀ j : Fin r,
        (v j).val.val = ambient.e (Sum.inr (finiteFrame n a c j))} := by
    ext c
    change rationalFrame q c ∈ D.carrier ↔ _
    rw [rationalFrame_common_level q n a (fun _ => rfl) c, hD_iff]
    constructor
    · rintro ⟨v, hv, hveq⟩
      refine ⟨fun i => ?_, v, hv, hveq⟩
      intro hci0
      have hnone : finiteFrame n a c i = none := by simp [finiteFrame, linePoint, hci0]
      have h0 : (v i).val.val = (iRVZero : 𝕌) := by
        rw [hveq i, hnone]
        exact ambient_e_rvZero
      exact (GammaRVLifts.unit_nonzero_code (v i)).2 h0
    · rintro ⟨_, v, hv, hveq⟩
      exact ⟨v, hv, hveq⟩
  refine ⟨X0, rfl, fun _ => rfl, hdom0, ?_⟩
  rw [hunit_eq]
  change ambientPuiseuxComparison ambient.hc ambient.e S_base ambient.hB ambient.hγ
      (nativeRESChartClass C) = dcClass X0
  rw [hTheta]
  have hres : resSetClass canonicalInterpret_isCanonical D hD = diagonalRESClass X0 :=
    (diagonalToRES_framedObject q D hD hsupp).symm.trans (diagonalToRES_objectClass X0)
  rw [hres]
  exact theta_diagonalRESClass X0

end Eq23

/-- **Equation (2.3), Kummer coordinate description of `Θ([V])`**:
Let `V ⊆ (RVˣ)^r` be `𝕊`-definable with `v_rv(V) = {β}` where `β_j = ratVal (a_j / n)` for
`n ∈ ℕ+` and `a ∈ ℤ^r`. Let `X` be the diagonal constructible object (`DiagonalConstructible.Object`)
with weights `a_j / n` and domain `{c ∈ (ℂˣ)^r : (c_j r_n^{a_j})_j ∈ V(ℂ((t^{1/∞})))}` (written in
the concrete model's Kummer frame `finiteFrame n a c`, transported via `ambient.e`). Then
`Θ([V]) = dcClass X`. -/
theorem eq_2_3 {r : ℕ} (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) r))
    (n : ℕ+) (a : Fin r → ℤ)
    (hβ : ∀ v ∈ V.carrier, ∀ j : Fin r, Values.vrv (v j).val = (ratVal ((a j : ℚ) / (n : ℕ))).val)
    (X : DiagonalConstructible.Object) (hr : X.arity = r)
    (hw : ∀ j : Fin r, X.weights (j.cast hr.symm) = (a j : ℚ) / (n : ℕ))
    (hdom : X.domain = {c : Fin X.arity → ℂ | (∀ i, c i ≠ 0) ∧
      ∃ v ∈ V.carrier, ∀ j : Fin r,
        (v j).val.val = ambient.e (Sum.inr (finiteFrame n a (fun k => c (k.cast hr.symm)) j))}) :
    ThetaEquiv (unitRESClass S_context V) = dcClass X := by
  obtain ⟨X0, hr0, hw0, hdom0, hth0⟩ := eq_2_3_core V n a hβ
  rw [hth0]
  cases X with
  | mk m wX domX defX invX =>
    cases X0 with
    | mk r0 w0 dom0 def0 inv0 =>
      dsimp only at hr hw hdom hr0 hw0 hdom0
      subst hr hr0
      have hw' : w0 = wX := funext fun j => (hw0 j).trans (hw j).symm
      have hdom' : dom0 = domX := hdom0.trans hdom.symm
      subst hw' hdom'
      rfl

/-- The constructible set (2.3) with its diagonal action exists as a diagonal constructible
object, so that `eq_2_3` is not vacuous. -/
theorem eq_2_3_exists {r : ℕ} (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) r))
    (n : ℕ+) (a : Fin r → ℤ)
    (hβ : ∀ v ∈ V.carrier, ∀ j : Fin r, Values.vrv (v j).val = (ratVal ((a j : ℚ) / (n : ℕ))).val) :
    ∃ X : DiagonalConstructible.Object, ∃ hr : X.arity = r,
      (∀ j : Fin r, X.weights (j.cast hr.symm) = (a j : ℚ) / (n : ℕ)) ∧
      X.domain = {c : Fin X.arity → ℂ | (∀ i, c i ≠ 0) ∧
        ∃ v ∈ V.carrier, ∀ j : Fin r,
          (v j).val.val = ambient.e (Sum.inr (finiteFrame n a (fun k => c (k.cast hr.symm)) j))} := by
  obtain ⟨X, hr, hw, hdom, _⟩ := eq_2_3_core V n a hβ
  exact ⟨X, hr, hw, hdom⟩

/-- Special case of (2.3) for a definable subset `V ⊆ (𝕂ˣ)^r` (`v_rv = 1` multiplicatively,
additive `0`): `Θ([V])` is the class of the complex constructible subset `V(ℂ) ⊆ (ℂˣ)^r` with the
trivial `μ̂`-action (`weights = 0`). -/
theorem Theta_complexResidue {r : ℕ}
    (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) r))
    (h0 : ∀ v ∈ V.carrier, ∀ j : Fin r, Values.vrv (v j).val = 1)
    (X : DiagonalConstructible.Object) (hr : X.arity = r)
    (hw : ∀ j : Fin r, X.weights (j.cast hr.symm) = 0)
    (hdom : X.domain = {c : Fin X.arity → ℂ | (∀ i, c i ≠ 0) ∧
      ∃ v ∈ V.carrier, ∀ j : Fin r,
        (v j).val.val = ambient.e (Sum.inr (finiteFrame 1 0 (fun k => c (k.cast hr.symm)) j))}) :
    ThetaEquiv (unitRESClass S_context V) = dcClass X := by
  refine eq_2_3 V 1 0 (fun v hv j => ?_) X hr (fun j => by simpa using hw j) hdom
  have hr0 : ratVal 0 = 1 := by
    apply ι_injective
    rw [ι_qpow, zero_smul, ι_one]
  have hdiv : ((0 : Fin r → ℤ) j : ℚ) / ((1 : ℕ+) : ℕ) = 0 := by simp
  rw [hdiv, hr0]
  exact h0 v hv j

/-! ### The motivic volume `Vol = Θ ∘ 𝔼_b ∘ ∫` and (2.4) -/

/-! ## The motivic volume and equation (2.4) -/

/-- `Vol = Θ ∘ 𝔼_b ∘ ∫` (`VolComparison.vol_eq`, definitionally equal!). -/
theorem Vol_eq_comp :
    Vol = ThetaEquiv.toRingHom.comp ((Eb S_context).comp (hkIntegral S_context)) := rfl

/-- **Equation (2.4)** (`twist:C`): if `∫ [A] = [X]` and `h_{M_i}(U_i) = V_i × I_i^♯` is a monomial
decomposition of `X`, then `Vol([A]) = ∑_i χ_b(I_i) Θ([V_i]) [𝔾_m]^{ℓ_i}`. -/
theorem eq_2_4 (A : VFStarObject S_base) {k : ℕ} (X : RVObjectOver S_base k)
    (hint : hkIntegral S_context (vfClass A) = rvModPClass X)
    (D : MonomialDecompositionData S_context X) :
    Vol (vfClass A) =
      ∑ i : D.ι, (chi_b S_context (D.I i).support (D.I i).support_definable : KMuHatVar) *
        ThetaEquiv (unitRESClass S_context (D.V i)) * torusVar ^ (D.ℓ i) := by
  rw [Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, eq_2_1 S_context X D, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_intCast, map_pow]
  change (chi_b S_context (D.I i).support (D.I i).support_definable : KMuHatVar) *
    ThetaEquiv (unitRESClass S_context (D.V i)) * ThetaEquiv (torusRES S_base) ^ (D.ℓ i) = _
  rw [Theta_torus]

/-! ## Section 2.3: Motivic Milnor fiber operator `𝒮_h([D])` -/

end AllExponent.Section2
