import AllExponentSection5.Walls
import AllExponentSection5.NewtonFaces

/-! # Section 5.2: exceptional pairs (Definition 5.2, Proposition 5.3)

Here `A ⊆ VF^n` and `g, f : A → VF` are definable over `ℂ` (in the paper, the tube `𝒳` and the
functions `g`, `f`).

* `exactFibres A g f`: the family of exact fibers `X_{a,b} = {x ∈ A : g(x) = a, f(x) = b}`, as its
  total space `{((a, b), x)} ⊆ VF² × VF^n`.
* **Definition 5.2** (`UniformExactPresentation A g f Ω`, `AdmitsUniformExactPresentation`): for
  `Ω ⊆ RV²` definable over `ℂ`, finitely many families `U_{ν,u,w}` of objects of `RV[*]` indexed by
  `(u, w) ∈ Ω`, and families of bijections `X_{a,b} → ⨆_ν 𝕃 U_{ν,rv(a),rv(b)}` indexed by the
  `(a, b)` with `(rv(a), rv(b)) ∈ Ω`, all definable over `ℂ`. As in Lemma 3.2
  (`Section3.LabelledLiftPiece`), the families are written with the parameters `(a, b)`, and the
  bijection onto the disjoint union is given by a partition of the total space into parts and
  fiberwise bijections onto the lifts. The objects depend only on the leading terms: their fibers at
  `(a, b)` and `(a', b')` with `(rv(a), rv(b)) = (rv(a'), rv(b')) ∈ Ω` are equal (the same subset of
  `RV₀^m` with the same designated map), so that `U_{ν,u,w}` is well defined; the bijections may
  depend on `(a, b)`. Whether the exact fiber is empty then only depends on `(u, w)`
  (`UniformExactPresentation.fibre_nonempty_iff`).
* **Proposition 5.3** (`proposition_5_3`): there is a finite set `E ⊆ ℚ⁺ × ℂ^×` such that `(g, f)`
  admits a uniform exact presentation on the complement of `⋃_{(q,c) ∈ E} Ω_{q,c}` in `(RV^{∘∘})²`
  (`omegaOffE E`).
* The closing remarks of the section: the sets `Ω_{q,c}` are pairwise disjoint
  (`omegaSet_disjoint`); presentations restrict (`admitsUniformExactPresentation_mono`); for
  `(q, c) ∉ E` there is a uniform exact presentation on `Ω_{q,c}`
  (`admits_omegaSet_of_not_mem`), and for `q ∉ pr₁ E` on `Ω_q`
  (`admits_omegaSlope_of_not_mem`); `W_ex = pr₁ E`, `W = W_sl ∪ W_ex`, `ρ(g, f) = max({0} ∪ W)`
  (5.6) (`wallsEx`, `wallsAll`, `rhoGF`); the set of pairs `(q, c)` without a uniform exact
  presentation on `Ω_{q,c}` is intrinsic (`exceptionalPairs`) and contained in `E`
  (`exceptionalPairs_subset`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section5

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4

/-! ## Subsets of `RV²` -/

/-- The complement of `⋃_{(q,c) ∈ E} Ω_{q,c}` in `(RV^{∘∘})²`. -/
def omegaOffE (E : Finset (ℚ × ℂ)) : Set (Fin 2 → RV0U) :=
  {uw | uw ∈ rvPosSq ∧ ∀ e ∈ E, uw ∉ omegaSet e.1 e.2}

/-- `Ω_q = {(u, w) ∈ (RV^{∘∘})² : r vrv(w) = p vrv(u)}`, where `q = p/r > 0` in lowest terms
(the definition uses `p = |q.num|`, so it is meant for `q > 0`). -/
def omegaSlope (q : ℚ) : Set (Fin 2 → RV0U) :=
  {uw | uw ∈ rvPosSq ∧ Values.vrv (uw 1 ^ q.den) = Values.vrv (uw 0 ^ q.num.natAbs)}

private theorem rvPair_definable {p : (Fin 2 → 𝕌) → Prop}
    (hp : C_base.real.Definable LRV {z | p z}) :
    GammaGroundDefinable ambient.hc C_base (rawRVSpace (M := 𝕌) 2)
      {uw | p (rvValues uw)} := by
  apply GammaGroundDefinable.of_real
  let Q := rawRVSpace (M := 𝕌) 2
  change C_base.real.Definable LRV (Q.preimage {uw | p (rvValues uw)})
  convert (Q.definable_domain C_base.real).inter hp using 1
  ext z
  change (∃ hz : z ∈ Q.domain, p (rvValues (Q.decode ⟨z, hz⟩))) ↔ z ∈ Q.domain ∧ p z
  have hdecode (hz : z ∈ Q.domain) : rvValues (Q.decode ⟨z, hz⟩) = z :=
    rvValues_decode ⟨z, hz⟩
  constructor
  · rintro ⟨hz, h⟩
    rw [hdecode hz] at h
    exact ⟨hz, h⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, by rwa [hdecode hz]⟩

private theorem rvOne_definableFun :
    C_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => iRVOne) :=
  SpecialTransformations.DefinableConstants.constant
    (SpecialTransformations.DefinableConstants.function_symbol (L := LRV) Fn.rvOne Fin.elim0
      (fun i => i.elim0))

private theorem rvMul_definableFun {u w : (Fin 2 → 𝕌) → 𝕌}
    (hu : C_base.real.DefinableFun LRV u) (hw : C_base.real.DefinableFun LRV w) :
    C_base.real.DefinableFun LRV (fun z => iRVMul (u z) (w z)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMul)).comp
    (show C_base.real.DefinableMap LRV (fun z => ![u z, w z]) from by
      intro j
      fin_cases j
      · exact hu
      · exact hw)

private theorem rvLe_definableFun {u w : (Fin 2 → 𝕌) → 𝕌}
    (hu : C_base.real.DefinableFun LRV u) (hw : C_base.real.DefinableFun LRV w) :
    C_base.real.Definable LRV {z | iLe (u z) (w z)} :=
  (raw_le_definable C_base.real).preimage_map
    (show C_base.real.DefinableMap LRV (fun z => ![u z, w z]) from by
      intro j
      fin_cases j
      · exact hu
      · exact hw)

private def rawRVPow (u : 𝕌) : ℕ → 𝕌
  | 0 => iRVOne
  | k + 1 => iRVMul (rawRVPow u k) u

private theorem rvPow_definableFun (i : Fin 2) (k : ℕ) :
    C_base.real.DefinableFun LRV (fun z : Fin 2 → 𝕌 => rawRVPow (z i) k) := by
  induction k with
  | zero => exact rvOne_definableFun
  | succ k ih => exact rvMul_definableFun ih (Set.DefinableFun.proj LRV)

private theorem rvPow_val (u : RV0U) (k : ℕ) :
    (u ^ k).val = rawRVPow u.val k := by
  induction k with
  | zero => rw [pow_zero, rawRVPow, RVOperations.one_val]
  | succ k ih => rw [pow_succ, RVOperations.mul_val, rawRVPow, ih]

private theorem rvPosSq_definable :
    GammaGroundDefinable ambient.hc C_base (rawRVSpace (M := 𝕌) 2) rvPosSq := by
  have hi (i : Fin 2) :
      C_base.real.Definable LRV {z : Fin 2 → 𝕌 | NonzeroRV (z i) ∧ ¬ iLe (z i) iRVOne} :=
    ((nonzero_rv_definable C_base.real).preimage_comp (fun _ : Fin 1 => i)).inter
      (rvLe_definableFun (Set.DefinableFun.proj LRV) rvOne_definableFun).compl
  have h : C_base.real.Definable LRV
      {z : Fin 2 → 𝕌 | ∀ i, NonzeroRV (z i) ∧ ¬ iLe (z i) iRVOne} := by
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite hi
  apply (rvPair_definable h).congr
  intro uw
  change (∀ i, NonzeroRV (uw i).val ∧ ¬ iLe (uw i).val iRVOne) ↔
    ∀ i, uw i ≠ 0 ∧ 1 < Values.vrv (uw i)
  apply forall_congr'
  intro i
  apply and_congr
  · unfold NonzeroRV
    rw [and_iff_right (uw i).property, ← RVOperations.zero_val (M := 𝕌)]
    exact not_congr ⟨Subtype.ext, congrArg Subtype.val⟩
  · rw [← RVOperations.one_val (M := 𝕌), ← Values.vrv_le_iff, RVOperations.vrv_one, not_le]

theorem omegaSet_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base (rawRVSpace (M := 𝕌) 2) (omegaSet q c) := by
  have hc : C_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => (rvU (cVF c)).val) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 2 → 𝕌 => ![(cVF c).val]) from by
        intro j
        fin_cases j
        exact LRV.definableFun_const _ (DiamondIntegral.Section8.Remark815.CC_complex ambient c))
  have h := (rvPow_definableFun 1 q.den).ofPred_eq
    (rvMul_definableFun hc (rvPow_definableFun 0 q.num.natAbs))
  apply (rvPosSq_definable.inter (rvPair_definable h)).congr
  intro uw
  change (uw ∈ rvPosSq ∧ rawRVPow (uw 1).val q.den =
    iRVMul (rvU (cVF c)).val (rawRVPow (uw 0).val q.num.natAbs)) ↔
    uw ∈ rvPosSq ∧ uw 1 ^ q.den = rvU (cVF c) * uw 0 ^ q.num.natAbs
  rw [← rvPow_val (uw 1) q.den, ← rvPow_val (uw 0) q.num.natAbs, ← RVOperations.mul_val]
  exact and_congr_right (fun _ => ⟨Subtype.ext, congrArg Subtype.val⟩)

theorem omegaOffE_definable (E : Finset (ℚ × ℂ)) :
    GammaGroundDefinable ambient.hc C_base (rawRVSpace (M := 𝕌) 2) (omegaOffE E) := by
  induction E using Finset.induction_on with
  | empty => simpa [omegaOffE] using rvPosSq_definable
  | @insert e E he hE =>
    apply (hE.inter (omegaSet_definable e.1 e.2).compl).congr
    intro uw
    change ((uw ∈ rvPosSq ∧ ∀ j ∈ E, uw ∉ omegaSet j.1 j.2) ∧ uw ∉ omegaSet e.1 e.2) ↔
      uw ∈ rvPosSq ∧ ∀ j ∈ insert e E, uw ∉ omegaSet j.1 j.2
    rw [Finset.forall_mem_insert]
    exact ⟨fun ⟨⟨hpos, hE⟩, he⟩ => ⟨hpos, he, hE⟩, fun ⟨hpos, he, hE⟩ => ⟨⟨hpos, hE⟩, he⟩⟩

theorem omegaSlope_definable (q : ℚ) :
    GammaGroundDefinable ambient.hc C_base (rawRVSpace (M := 𝕌) 2) (omegaSlope q) := by
  have hw := rvPow_definableFun 1 q.den
  have hu := rvPow_definableFun 0 q.num.natAbs
  apply (rvPosSq_definable.inter (rvPair_definable
    ((rvLe_definableFun hw hu).inter (rvLe_definableFun hu hw)))).congr
  intro uw
  change (uw ∈ rvPosSq ∧
    (iLe (rawRVPow (uw 1).val q.den) (rawRVPow (uw 0).val q.num.natAbs) ∧
    iLe (rawRVPow (uw 0).val q.num.natAbs) (rawRVPow (uw 1).val q.den))) ↔
    uw ∈ rvPosSq ∧ Values.vrv (uw 1 ^ q.den) = Values.vrv (uw 0 ^ q.num.natAbs)
  rw [← rvPow_val (uw 1) q.den, ← rvPow_val (uw 0) q.num.natAbs,
    ← Values.vrv_le_iff, ← Values.vrv_le_iff]
  exact and_congr_right (fun _ => ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩)

/-- `Ω_{q,c}`, as a set definable over `ℂ`. -/
def omegaSetDef (q : ℚ) (c : ℂ) : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2) :=
  ⟨omegaSet q c, omegaSet_definable q c⟩

/-- `(RV^{∘∘})² ∖ ⋃_{(q,c) ∈ E} Ω_{q,c}`, as a set definable over `ℂ`. -/
def omegaOffEDef (E : Finset (ℚ × ℂ)) : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2) :=
  ⟨omegaOffE E, omegaOffE_definable E⟩

/-- `Ω_q`, as a set definable over `ℂ`. -/
def omegaSlopeDef (q : ℚ) : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2) :=
  ⟨omegaSlope q, omegaSlope_definable q⟩

/-! ## Exact fibers and Definition 5.2 -/

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

theorem exactFibres_definable :
    GammaGroundDefinable ambient.hc C_base (paramMixedSpace 2 n 0)
      {z | ∃ x : A, x.val = z.2 ∧ (g x).val 0 = z.1 0 ∧ (f x).val 0 = z.1 1} := by
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  let Aspace := rawMixedSpace (M := 𝕌) n 0
  let Vspace := rawVFSpace (M := 𝕌) 2
  let swap : SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (Vspace.prod Aspace) C_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (Aspace.prod Vspace) C_base.real) :=
    ((universalProductSnd Vspace Aspace C_base.real).pair
      (universalProductFst Vspace Aspace C_base.real)).corestrict (fun _ => Set.mem_univ _)
  apply (((append.comp (g.pair f)).graph_definable).preimage swap).congr
  intro z
  change (∃ x : A, x.val = z.2 ∧ vfAppend (g x).val (f x).val = z.1) ↔ _
  have hcoord (x : A) : vfAppend (g x).val (f x).val = ![(g x).val 0, (f x).val 0] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨x, hx, h⟩
    rw [hcoord] at h
    exact ⟨x, hx, congrFun h 0, congrFun h 1⟩
  · rintro ⟨x, hx, hg, hf⟩
    refine ⟨x, hx, ?_⟩
    rw [hcoord]
    funext i
    fin_cases i
    · exact hg
    · exact hf

/-- The family of exact fibers `X_{a,b} = {x ∈ A : g(x) = a, f(x) = b}` with the `VF`-parameters
`(a, b)`, as its total space `{((a, b), x)} ⊆ VF² × VF^n`. -/
def exactFibres : GammaGroundDefSet ambient.hc C_base (paramMixedSpace 2 n 0) :=
  ⟨_, exactFibres_definable A g f⟩

/-- The empty tuple of labels `X → RV₀^0`. -/
def noLabels {Q : SpecialTransformations.DefinableGeometry.Space LRV 𝕌}
    (X : GammaGroundDefSet ambient.hc C_base Q) :
    GammaGroundMap X (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 0)) where
  toFun _ := ⟨Fin.elim0, Set.mem_univ _⟩
  graph_definable := by
    let R := GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 0)
    apply (X.prod R).definable.congr
    intro z
    constructor
    · intro hz
      refine ⟨⟨z.1, hz.1⟩, rfl, ?_⟩
      exact funext fun i => i.elim0
    · rintro ⟨x, hx, _⟩
      exact ⟨hx ▸ x.property, Set.mem_univ _⟩

/-- **Definition 5.2 (uniform exact presentations).** Let `Ω ⊆ RV²` be definable over `ℂ`. A uniform
exact presentation of `(g, f)` on `Ω` consists of, definable over `ℂ`:

* finitely many families `U_{ν,u,w}` of objects of `RV[*]`, indexed by `(u, w) ∈ Ω` (the families
  `(P ν).family`, written with the parameters `(a, b)`; their fibers only depend on
  `(u, w) = (rv(a), rv(b))`: `uniform_domain`, `uniform_volume`);
* families of bijections, indexed by the `(a, b)` with `(rv(a), rv(b)) = (u, w) ∈ Ω`,
  `{x ∈ A : g(x) = a, f(x) = b} → ⨆_ν 𝕃 U_{ν,u,w}` (the parts `(P ν).piece` of the exact fibers over
  `Ω`, which partition them, and the fiberwise bijections `(P ν).map` onto the lifts). -/
structure UniformExactPresentation (Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) where
  /-- The number of families. -/
  N : ℕ
  /-- The families of objects and of bijections. -/
  P : Fin N → LabelledLiftPiece C_base (exactFibres A g f) (noLabels (exactFibres A g f))
  disjoint : ∀ ν μ, ν ≠ μ → Disjoint (P ν).piece.carrier (P μ).piece.carrier
  /-- The parts partition the exact fibers `X_{a,b}` with `(rv(a), rv(b)) ∈ Ω`. -/
  cover : (⋃ ν, (P ν).piece.carrier) =
    {z | z ∈ (exactFibres A g f).carrier ∧ (fun i => rvU (z.1 i)) ∈ Ω.carrier}
  /-- The underlying sets `U_{ν,a,b}` only depend on `(rv(a), rv(b)) ∈ Ω`. -/
  uniform_domain : ∀ ν (ab ab' : Fin 2 → VFU), (fun i => rvU (ab i)) = (fun i => rvU (ab' i)) →
    (fun i => rvU (ab i)) ∈ Ω.carrier →
    ∀ ξ, (ab, ξ) ∈ (P ν).family.domain.carrier ↔ (ab', ξ) ∈ (P ν).family.domain.carrier
  /-- The designated maps `p_{ν,a,b}` only depend on `(rv(a), rv(b)) ∈ Ω`. -/
  uniform_volume : ∀ ν (ab ab' : Fin 2 → VFU), (fun i => rvU (ab i)) = (fun i => rvU (ab' i)) →
    (fun i => rvU (ab i)) ∈ Ω.carrier →
    ∀ ξ, (ab, ξ) ∈ (P ν).family.domain.carrier → (P ν).family.volume (ab, ξ) = (P ν).family.volume (ab', ξ)

/-- `(g, f)` admits a uniform exact presentation on `Ω` (Definition 5.2). -/
def AdmitsUniformExactPresentation (Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) :
    Prop :=
  Nonempty (UniformExactPresentation A g f Ω)

variable {A g f} in
/-- Whether the exact fiber `X_{a,b}` is empty only depends on `(rv(a), rv(b)) ∈ Ω`: the image of
`(g, f)` is saturated on the leading polydiscs in `Ω`. -/
theorem UniformExactPresentation.fibre_nonempty_iff
    {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (_U : UniformExactPresentation A g f Ω) (ab ab' : Fin 2 → VFU)
    (hrv : (fun i => rvU (ab i)) = (fun i => rvU (ab' i))) (hΩ : (fun i => rvU (ab i)) ∈ Ω.carrier) :
    (∃ x : A, (g x).val 0 = ab 0 ∧ (f x).val 0 = ab 1) ↔
      (∃ x : A, (g x).val 0 = ab' 0 ∧ (f x).val 0 = ab' 1) := by
  have nonempty (p : Fin 2 → VFU) (hp : (fun i => rvU (p i)) ∈ Ω.carrier) :
      (∃ x : A, (g x).val 0 = p 0 ∧ (f x).val 0 = p 1) ↔
        ∃ ν ξ, (p, ξ) ∈ (_U.P ν).family.domain.carrier := by
    constructor
    · rintro ⟨x, hg, hf⟩
      have hz : (p, x.val) ∈ ⋃ ν, (_U.P ν).piece.carrier := by
        rw [_U.cover]
        exact ⟨⟨x, rfl, hg, hf⟩, hp⟩
      obtain ⟨ν, hzν⟩ := Set.mem_iUnion.mp hz
      let L := _U.P ν
      have hLift : L.map (p, x.val) ∈ L.family.liftCarrier := by
        rw [← L.map_image]
        exact ⟨_, hzν, rfl⟩
      have hdom : ((L.map (p, x.val)).1, (L.map (p, x.val)).2.2) ∈ L.family.domain.carrier :=
        hLift.1
      rw [L.map_fst (p, x.val) hzν] at hdom
      refine ⟨ν, (L.map (p, x.val)).2.2, ?_⟩
      exact hdom
    · rintro ⟨ν, ξ, hξ⟩
      let L := _U.P ν
      obtain ⟨y, hy⟩ := DiamondIntegral.Section2.tupleRV_surjective (L.family.volume (p, ξ))
      have hLift : (p, (y, ξ)) ∈ L.family.liftCarrier := ⟨hξ, hy.symm⟩
      rw [← L.map_image] at hLift
      obtain ⟨z, hz, he⟩ := hLift
      have hpz : z.1 = p := (L.map_fst z hz).symm.trans (congrArg Prod.fst he)
      have hex : (p, z.2) ∈ (exactFibres A g f).carrier := by
        rw [← hpz]
        exact L.piece_subset hz
      obtain ⟨x, _, hg, hf⟩ := hex
      exact ⟨x, hg, hf⟩
  rw [nonempty ab hΩ, nonempty ab' (hrv ▸ hΩ)]
  exact exists_congr fun ν => exists_congr fun ξ => _U.uniform_domain ν ab ab' hrv hΩ ξ

/-! ## Proposition 5.3 -/

private theorem parameterRV_definable
    (Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2))
    (Q : SpecialTransformations.DefinableGeometry.Space LRV 𝕌) :
    GammaGroundDefinable ambient.hc C_base ((rawVFSpace (M := 𝕌) 2).prod Q)
      {z | (fun i => rvU (z.1 i)) ∈ Ω.carrier} :=
  Ω.definable.preimage
    ((universalTupleRVMap C_base.real 2).comp (universalProductFst (rawVFSpace 2) Q C_base.real))

private def restrictLiftPiece
    (Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2))
    (P : LabelledLiftPiece C_base (exactFibres A g f) (noLabels (exactFibres A g f))) :
    LabelledLiftPiece C_base (exactFibres A g f) (noLabels (exactFibres A g f)) := by
  let U := P.family
  let D : GammaGroundDefSet ambient.hc C_base (paramRVSpace 2 U.arity) :=
    ⟨_, U.domain.definable.inter (parameterRV_definable Ω (rawRVSpace U.arity))⟩
  let X : GammaGroundDefSet ambient.hc C_base (paramMixedSpace 2 n 0) :=
    ⟨_, P.piece.definable.inter (parameterRV_definable Ω (rawMixedSpace n 0))⟩
  have hgraph {Q R : SpecialTransformations.DefinableGeometry.Space LRV 𝕌}
      {S : Set (((rawVFSpace (M := 𝕌) 2).prod Q).prod R).Carrier}
      (hS : GammaGroundDefinable ambient.hc C_base (((rawVFSpace 2).prod Q).prod R) S) :
      GammaGroundDefinable ambient.hc C_base (((rawVFSpace 2).prod Q).prod R)
        {z | z ∈ S ∧ (fun i => rvU (z.1.1 i)) ∈ Ω.carrier} :=
    hS.inter ((parameterRV_definable Ω Q).preimage
      (universalProductFst ((rawVFSpace 2).prod Q) R C_base.real))
  let U' : RVFamily C_base 2 0 :=
    { U with
      domain := D
      volume_definable := (hgraph U.volume_definable).congr (fun _ => and_right_comm)
      volume_ne_zero := fun z hz => U.volume_ne_zero z hz.1
      volume_finite := fun a c => (U.volume_finite a c).subset (fun _ hu => ⟨hu.1.1, hu.2⟩)
      label_definable := (hgraph U.label_definable).congr (fun _ => and_right_comm) }
  refine
    { family := U'
      piece := X
      piece_subset := fun _ hx => P.piece_subset hx.1
      map := P.map
      map_definable := (hgraph P.map_definable).congr (fun _ => and_right_comm)
      map_injOn := P.map_injOn.mono (fun _ hx => hx.1)
      map_image := ?_
      map_fst := fun x hx => P.map_fst x hx.1
      map_label := fun x hx => P.map_label x hx.1 }
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hy := Set.mem_image_of_mem P.map hx.1
    rw [P.map_image] at hy
    exact ⟨⟨hy.1, by rw [P.map_fst x hx.1]; exact hx.2⟩, hy.2⟩
  · intro hy
    have hy' : y ∈ U.liftCarrier := ⟨hy.1.1, hy.2⟩
    change y ∈ P.family.liftCarrier at hy'
    rw [← P.map_image] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    have hΩ : (fun i => rvU ((P.map x).1 i)) ∈ Ω.carrier := hy.1.2
    rw [P.map_fst x hx] at hΩ
    exact ⟨x, ⟨hx, hΩ⟩, rfl⟩

private theorem restrictLiftPieces_cover
    {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    {T : Set (paramMixedSpace 2 n 0).Carrier} {N : ℕ}
    (P : Fin N → LabelledLiftPiece C_base (exactFibres A g f) (noLabels (exactFibres A g f)))
    (hcover : (⋃ ν, (P ν).piece.carrier) = T) :
    (⋃ ν, (restrictLiftPiece A g f Ω (P ν)).piece.carrier) =
      {z | z ∈ T ∧ (fun i => rvU (z.1 i)) ∈ Ω.carrier} := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  have hmem : z ∈ T ↔ ∃ ν, z ∈ (P ν).piece.carrier := by
    rw [← hcover, Set.mem_iUnion]
  rw [hmem]
  exact exists_and_right

private theorem rvFibres_off_omega {m : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) 2 m)) :
    ∃ E : Finset (ℚ × ℂ), (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      ∀ ab ab' : Fin 2 → VFU, (fun i => rvU (ab i)) = (fun i => rvU (ab' i)) →
        (fun i => rvU (ab i)) ∈ omegaOffE E →
        ∀ ξ, (ab, ξ) ∈ D.carrier ↔ (ab', ξ) ∈ D.carrier := by
  obtain ⟨s, F, hF⟩ := lemma_3_1 D
  choose E hE hterms using fun (j : Fin s) => leadingTerm_off_omega (F j)
  let Eall := Finset.univ.biUnion E
  have hsub (j : Fin s) : E j ⊆ Eall := fun e he =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩
  refine ⟨Eall, ?_, fun ab ab' hrv hΩ => hF ab ab' (fun j => ?_)⟩
  · intro e he
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
    exact hE j e hej
  · exact hterms j ab ab' hrv hΩ.1 (fun e he => hΩ.2 e (hsub j he))

private def unpackVolumeGraph (m k : ℕ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ
        (rawMixedSpace (M := 𝕌) 2 (m + k)) C_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ
        ((paramRVSpace 2 m).prod (rawRVSpace k)) C_base.real) :=
  let S := C_base.real
  let a := universalProductFst (rawVFSpace (M := 𝕌) 2) (rawRVSpace (m + k)) S
  let uv := universalProductSnd (rawVFSpace (M := 𝕌) 2) (rawRVSpace (m + k)) S
  let u := (rvSelectCoordinates (Fin.castAdd k) _).comp uv
  let v := (rvSelectCoordinates (Fin.natAdd m) _).comp uv
  ((a.pair u).toUniv.pair v).toUniv

private theorem volumeGraph_off_omega (U : RVFamily C_base 2 0) :
    ∃ E : Finset (ℚ × ℂ), (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      ∀ ab ab' : Fin 2 → VFU, (fun i => rvU (ab i)) = (fun i => rvU (ab' i)) →
        (fun i => rvU (ab i)) ∈ omegaOffE E →
        ∀ ξ, (ab, ξ) ∈ U.domain.carrier → U.volume (ab, ξ) = U.volume (ab', ξ) := by
  let D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) 2 (U.arity + U.k)) :=
    ⟨_, U.volume_definable.preimage (unpackVolumeGraph U.arity U.k)⟩
  obtain ⟨E, hE, hD⟩ := rvFibres_off_omega D
  refine ⟨E, hE, fun ab ab' hrv hΩ ξ hξ => ?_⟩
  let η := Fin.append ξ (U.volume (ab, ξ))
  have hmem (a : Fin 2 → VFU) :
      (a, η) ∈ D.carrier ↔ (a, ξ) ∈ U.domain.carrier ∧ U.volume (a, ξ) = U.volume (ab, ξ) := by
    change ((a, η ∘ Fin.castAdd U.k) ∈ U.domain.carrier ∧
      U.volume (a, η ∘ Fin.castAdd U.k) = η ∘ Fin.natAdd U.arity) ↔ _
    simp [η, Function.comp_def]
  have hgraph : (ab, η) ∈ D.carrier := (hmem ab).mpr ⟨hξ, rfl⟩
  have hgraph' := (hD ab ab' hrv hΩ η).mp hgraph
  exact ((hmem ab').mp hgraph').2.symm

private theorem omegaOffE_anti {E E' : Finset (ℚ × ℂ)} (h : E ⊆ E') :
    omegaOffE E' ⊆ omegaOffE E :=
  fun _ hw => ⟨hw.1, fun e he => hw.2 e (h he)⟩

/-- **Proposition 5.3 (exceptional pairs).** There is a finite set `E = E(g, f) ⊆ ℚ⁺ × ℂ^×` such that
`(g, f)` admits a uniform exact presentation on the complement of `⋃_{(q,c) ∈ E} Ω_{q,c}` in
`(RV^{∘∘})²`, where `Ω_{q,c} = {(u, w) ∈ RV² : vrv(u), vrv(w) > 0, w^r = c u^p}` for `q = p/r` in
lowest terms. -/
theorem proposition_5_3 : ∃ E : Finset (ℚ × ℂ), (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
    AdmitsUniformExactPresentation A g f (omegaOffEDef E) := by
  obtain ⟨N, P, hdisjoint, hcover⟩ := lemma_3_2_C (exactFibres A g f) (noLabels (exactFibres A g f))
  choose Ed hEd hdomain using fun ν => rvFibres_off_omega (P ν).family.domain
  choose Ev hEv hvolume using fun ν => volumeGraph_off_omega (P ν).family
  let E := Finset.univ.biUnion (fun ν => Ed ν ∪ Ev ν)
  have hsub (ν : Fin N) : Ed ν ∪ Ev ν ⊆ E := fun e he =>
    Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, he⟩
  refine ⟨E, ?_, ⟨{
    N := N
    P := fun ν => restrictLiftPiece A g f (omegaOffEDef E) (P ν)
    disjoint := fun ν μ hne => (hdisjoint ν μ hne).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    cover := restrictLiftPieces_cover A g f P hcover
    uniform_domain := ?_
    uniform_volume := ?_ }⟩⟩
  · intro e he
    obtain ⟨ν, _, hν⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_union.mp hν).elim (hEd ν e) (hEv ν e)
  · intro ν ab ab' hrv hΩ ξ
    have hΩ' : (fun i => rvU (ab' i)) ∈ omegaOffE E := hrv ▸ hΩ
    have hD := hdomain ν ab ab' hrv
      (omegaOffE_anti ((Finset.subset_union_left).trans (hsub ν)) hΩ) ξ
    exact ⟨fun h => ⟨hD.mp h.1, hΩ'⟩, fun h => ⟨hD.mpr h.1, hΩ⟩⟩
  · intro ν ab ab' hrv hΩ ξ hξ
    exact hvolume ν ab ab' hrv
      (omegaOffE_anti ((Finset.subset_union_right).trans (hsub ν)) hΩ) ξ hξ.1

/-! ## After Proposition 5.3 -/

private theorem omegaCoefficient_ne_zero {q : ℚ} {c : ℂ} {uw : Fin 2 → RV0U}
    (h : uw ∈ omegaSet q c) : c ≠ 0 := by
  rintro rfl
  obtain ⟨hpos, heq⟩ := h
  change uw 1 ^ q.den = RVOperations.rvHom
    (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e 0) *
      uw 0 ^ q.num.natAbs at heq
  rw [map_zero, map_zero, zero_mul] at heq
  exact pow_ne_zero _ (hpos 1).1 heq

private theorem mem_omegaSlope_of_mem_omegaSet {q : ℚ} {c : ℂ} {uw : Fin 2 → RV0U}
    (h : uw ∈ omegaSet q c) : uw ∈ omegaSlope q := by
  refine ⟨h.1, ?_⟩
  have heq := congrArg (RVOperations.vrvHom (M := 𝕌)) h.2
  have hc : RVOperations.vrvHom (rvU (cVF c)) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c (omegaCoefficient_ne_zero h)
  rw [map_mul, hc, one_mul] at heq
  exact heq

open DiamondIntegral.Section8 in
private theorem omegaSlope_eq_of_mem {q q' : ℚ} {uw : Fin 2 → RV0U}
    (hq : 0 < q) (hq' : 0 < q') (h : uw ∈ omegaSlope q) (h' : uw ∈ omegaSlope q') :
    q = q' := by
  let α : GammaU := rvUnitValueHom (Units.mk0 (uw 0) (h.1 0).1)
  let β : GammaU := rvUnitValueHom (Units.mk0 (uw 1) (h.1 1).1)
  have hratio (r : ℚ) (hr : 0 < r) (hu : uw ∈ omegaSlope r) : β = GammaCells.qpow α r := by
    apply HasUniqueRoots.pow_left_injective r.den_ne_zero
    change β ^ r.den = GammaCells.qpow α r ^ r.den
    rw [GammaCells.qpow_pow_den, ← Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le, zpow_natCast]
    apply Subtype.ext
    rw [PuiseuxValues.gamma_val_npow ambient, PuiseuxValues.gamma_val_npow ambient]
    change RVOperations.vrvHom (uw 1) ^ r.den = RVOperations.vrvHom (uw 0) ^ r.num.natAbs
    rw [← map_pow, ← map_pow]
    exact hu.2
  have hα : 1 < α := (h.1 0).2
  have heq := congrArg GammaCells.ι ((hratio q hq h).symm.trans (hratio q' hq' h'))
  rw [GammaCells.ι_qpow, GammaCells.ι_qpow] at heq
  exact smul_left_injective ℚ (GammaCells.pos_ι_of_one_lt hα).ne' heq

/-- The sets `Ω_{q,c}`, `(q, c) ∈ ℚ⁺ × ℂ`, are pairwise disjoint. -/
theorem omegaSet_disjoint {q q' : ℚ} {c c' : ℂ} (hq : 0 < q) (hq' : 0 < q') (hne : (q, c) ≠ (q', c')) :
    Disjoint (omegaSet q c) (omegaSet q' c') := by
  refine Set.disjoint_left.mpr ?_
  intro uw h h'
  have hqq' := omegaSlope_eq_of_mem hq hq' (mem_omegaSlope_of_mem_omegaSet h)
    (mem_omegaSlope_of_mem_omegaSet h')
  subst q'
  have hrv : rvU (cVF c) = rvU (cVF c') :=
    mul_right_cancel₀ (pow_ne_zero _ (h.1 0).1) (h.2.symm.trans h'.2)
  have hc' := omegaCoefficient_ne_zero h'
  have hcc' : c ≠ c' := fun e => hne (Prod.ext rfl e)
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  have hc'VF : C c' ≠ 0 := fun e => hc' (C.injective (e.trans (map_zero C).symm))
  have hclose := (DiamondIntegral.Section6.rv_eq_iff_value_close hc'VF).mp hrv
  change Values.vfValueHom (C c') < Values.vfValueHom (C c - C c') at hclose
  rw [← map_sub C, DiamondIntegral.Section8.Milnor.complex_value ambient c' hc',
    DiamondIntegral.Section8.Milnor.complex_value ambient (c - c') (sub_ne_zero.mpr hcc')] at hclose
  exact lt_irrefl _ hclose

/-- `Ω_{q,c} ⊆ Ω_q`. -/
theorem omegaSet_subset_omegaSlope (q : ℚ) (c : ℂ) (_hq : 0 < q) : omegaSet q c ⊆ omegaSlope q := by
  exact fun _ h => mem_omegaSlope_of_mem_omegaSet h

/-- A uniform exact presentation on `Ω` restricts to one on every `Ω' ⊆ Ω` definable over `ℂ`. -/
theorem admitsUniformExactPresentation_mono
    {Ω Ω' : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)} (h : Ω'.carrier ⊆ Ω.carrier) :
    AdmitsUniformExactPresentation A g f Ω → AdmitsUniformExactPresentation A g f Ω' := by
  rintro ⟨U⟩
  refine ⟨{
    N := U.N
    P := fun ν => restrictLiftPiece A g f Ω' (U.P ν)
    disjoint := fun ν μ hne => (U.disjoint ν μ hne).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    cover := ?_
    uniform_domain := ?_
    uniform_volume := ?_ }⟩
  · rw [restrictLiftPieces_cover A g f U.P U.cover]
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, h hz.2⟩, hz.2⟩⟩
  · intro ν ab ab' hrv hΩ' ξ
    have hD := U.uniform_domain ν ab ab' hrv (h hΩ') ξ
    have hΩ'' : (fun i => rvU (ab' i)) ∈ Ω'.carrier := hrv ▸ hΩ'
    exact ⟨fun hx => ⟨hD.mp hx.1, hΩ''⟩, fun hx => ⟨hD.mpr hx.1, hΩ'⟩⟩
  · intro ν ab ab' hrv hΩ' ξ hξ
    exact U.uniform_volume ν ab ab' hrv (h hΩ') ξ hξ.1

/-- For a set `E` as in Proposition 5.3 and `(q, c) ∈ ℚ⁺ × ℂ` with `(q, c) ∉ E`, the set `Ω_{q,c}` is
disjoint from all `Ω_{q',c'}` with `(q', c') ∈ E`, so `(g, f)` admits a uniform exact presentation on
`Ω_{q,c}`. -/
theorem admits_omegaSet_of_not_mem {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hP : AdmitsUniformExactPresentation A g f (omegaOffEDef E)) {q : ℚ} {c : ℂ} (hq : 0 < q)
    (hqc : (q, c) ∉ E) : AdmitsUniformExactPresentation A g f (omegaSetDef q c) := by
  refine admitsUniformExactPresentation_mono A g f ?_ hP
  intro uw hu
  change uw ∈ omegaOffE E
  refine ⟨hu.1, ?_⟩
  intro e he heω
  have hne : (q, c) ≠ (e.1, e.2) := fun h => hqc (h.symm ▸ he)
  exact Set.disjoint_left.mp (omegaSet_disjoint hq (hE e he).1 hne) hu heω

/-- For a set `E` as in Proposition 5.3 and a slope `q ∈ ℚ⁺` that is not the first coordinate of an
element of `E`, `(g, f)` admits a uniform exact presentation on `Ω_q`. -/
theorem admits_omegaSlope_of_not_mem {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hP : AdmitsUniformExactPresentation A g f (omegaOffEDef E)) {q : ℚ} (hq : 0 < q)
    (hqE : q ∉ E.image Prod.fst) : AdmitsUniformExactPresentation A g f (omegaSlopeDef q) := by
  refine admitsUniformExactPresentation_mono A g f ?_ hP
  intro uw hu
  change uw ∈ omegaOffE E
  refine ⟨hu.1, ?_⟩
  intro e he heω
  have hqe := omegaSlope_eq_of_mem hq (hE e he).1 hu (omegaSet_subset_omegaSlope e.1 e.2
    (hE e he).1 heω)
  exact hqE (Finset.mem_image.mpr ⟨e, he, hqe.symm⟩)

/-- `W_ex = pr₁ E` (5.6). -/
def wallsEx (E : Finset (ℚ × ℂ)) : Finset ℚ := E.image Prod.fst

/-- `W = W_sl ∪ W_ex` (5.6). -/
def wallsAll (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)) : Finset ℚ := Wsl ∪ wallsEx E

/-- `ρ(g, f) = max({0} ∪ W)` (5.6). -/
def rhoGF (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)) : ℚ :=
  (insert 0 (wallsAll Wsl E)).max' (Finset.insert_nonempty _ _)

/-- The choices of (5.6) exist: a set `W_sl` of Proposition 5.1 (for `A`, `g`, `f` regarded over
`𝕊₀`) and a set `E` of Proposition 5.3. -/
theorem wallData_exists : ∃ (Wsl : Finset ℚ) (E : Finset (ℚ × ℂ)),
    IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) Wsl ∧ (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      AdmitsUniformExactPresentation A g f (omegaOffEDef E) := by
  obtain ⟨Wsl, hWsl⟩ := proposition_5_1_a (setCToS0 A) (mapCToS0 g) (mapCToS0 f)
  obtain ⟨E, hE, hP⟩ := proposition_5_3 A g f
  exact ⟨Wsl, E, hWsl, hE, hP⟩

/-- The set of pairs `(q, c) ∈ ℚ⁺ × ℂ^×` for which `(g, f)` admits no uniform exact presentation on
`Ω_{q,c}`. It is defined without choices. -/
def exceptionalPairs : Set (ℚ × ℂ) :=
  {e | 0 < e.1 ∧ e.2 ≠ 0 ∧ ¬ AdmitsUniformExactPresentation A g f (omegaSetDef e.1 e.2)}

/-- The set of pairs `(q, c)` for which no uniform exact presentation exists on `Ω_{q,c}` is
contained in every set `E` of Proposition 5.3. -/
theorem exceptionalPairs_subset {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hP : AdmitsUniformExactPresentation A g f (omegaOffEDef E)) : exceptionalPairs A g f ⊆ ↑E := by
  rintro ⟨q, c⟩ ⟨hq, _, h⟩
  by_contra hn
  exact h (admits_omegaSet_of_not_mem A g f hE hP hq hn)

/-- The set of exceptional pairs is finite. -/
theorem exceptionalPairs_finite : (exceptionalPairs A g f).Finite := by
  obtain ⟨E, hE, hP⟩ := proposition_5_3 A g f
  exact E.finite_toSet.subset (exceptionalPairs_subset A g f hE hP)

end AllExponent.Section5
