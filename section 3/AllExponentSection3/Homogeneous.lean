import AllExponentSection3.Basic
import FubiniTheorems.Decomposition.GlobalAngularPartition
import FubiniTheorems.Decomposition.MonomialDecomposition
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVCharacterSymmetry
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVUnitProducts
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVAngularQuotient
import FubiniTheorems.Prerequisites.Grothendieck.FullGammaFunctionOrder
import «section 8».GammaHalfspaces
import «section 8».PuiseuxBase
import Section4.ResidueFieldInterpretation
import Section4.ResidueNormalization

/-! # Section 3: Lemma 3.3 (homogeneous decomposition)

The value group is written multiplicatively upstream and ordered like the paper's additive
valuation: `1` is `0`, `1 < γ` means `γ > 0`, and an integral linear form `s ↦ a · s` on `Γ^k` is
the monomial `s ↦ ∏ s_i^{a_i}` (`monomial s a`).

* `monomial x b = ∏ x_i^{b_i}`, in `RV^×` or in `Γ`.
* `residueTorus m = (𝕂^×)^m`, the tuples of `(RV^×)^m` of value `0`; `sharp D = D^♯`.
* `IsRelOpenRatCone D`: `D ⊆ Γ^k` is a nonempty relatively open rational polyhedral cone, that is,
  `D = {s : a · s = 0 (a ∈ E), c · s > 0 (c ∈ I)} ≠ ∅` for finite sets `E`, `I ⊆ ℤ^k`;
  `IsRelOpenRatPolyhedron D`: the same with rational right-hand sides.
* `SpansCharacters D`: no nonzero `a ∈ ℤ^k` vanishes on `D` (`D` spans `ℚ^k`).
* `HomogeneousPiece B N`: a nonempty piece `P ⊆ (RV^×)^N` with an integral unimodular monomial change
  of coordinates `x ↦ (z, u) = ((x^{b_i})_i, (x^{c_j})_j)` (a `ℤ`-basis `(b, c)` of `ℤ^N`) under which
  `P` becomes `Z × D^♯`, with `Z` in a residue torus and `D` spanning; every coordinate of `x` is a
  monomial `z^α u^a` on `P`.
* `lemma_3_3`: the decomposition for a set over `ℂ` and finitely many maps over `ℂ`, with cones;
  `lemma_3_3_rational`: with rational value parameters (over `𝕊₀`), with rational polyhedra.
* `lemma_3_3_value_zero`: the remark after Lemma 3.3: on a piece, a function `h(z) u^a` of value `0`
  has `a = 0`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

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

/-- The monomial `x^b = ∏_i x_i^{b_i}` in a commutative group. -/
def monomial {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) (b : Fin N → ℤ) : G :=
  ∏ i, x i ^ b i

/-- The nonzero leading terms `RV^× = RV(𝕌)`. -/
abbrev RVU : Type := (CanonicalRV.RVSort 𝕌)ˣ

/-- The value map `RV^× → Γ`. -/
abbrev vrv : RVU →* GammaU := rvUnitValueHom

/-- The residue torus `(𝕂^×)^m ⊆ (RV^×)^m`: the tuples all of whose coordinates have value `0`. -/
def residueTorus (m : ℕ) : Set (Fin m → RVU) := {z | ∀ i, vrv (z i) = 1}

/-- `D^♯ = {u ∈ (RV^×)^k : v_rv(u) ∈ D}` for `D ⊆ Γ^k`. -/
def sharp {k : ℕ} (D : Set (Fin k → GammaU)) : Set (Fin k → RVU) := {u | (fun i => vrv (u i)) ∈ D}

/-- `D ⊆ Γ^k` is a nonempty relatively open rational polyhedral cone:
`D = {s : a · s = 0 for a ∈ E, c · s > 0 for c ∈ I}` for finite `E`, `I ⊆ ℤ^k`. -/
def IsRelOpenRatCone {k : ℕ} (D : Set (Fin k → GammaU)) : Prop :=
  D.Nonempty ∧ ∃ E I : Finset (Fin k → ℤ),
    D = {s | (∀ a ∈ E, monomial s a = 1) ∧ ∀ c ∈ I, 1 < monomial s c}

/-- `D ⊆ Γ^k` is a nonempty relatively open rational polyhedron:
`D = {s : a · s = q_a for (a, q_a) ∈ E, c · s > q_c for (c, q_c) ∈ I}` for finite
`E`, `I ⊆ ℤ^k × ℚ`. -/
def IsRelOpenRatPolyhedron {k : ℕ} (D : Set (Fin k → GammaU)) : Prop :=
  D.Nonempty ∧ ∃ E I : Finset ((Fin k → ℤ) × ℚ),
    D = {s | (∀ a ∈ E, monomial s a.1 = ratVal a.2) ∧ ∀ c ∈ I, ratVal c.2 < monomial s c.1}

/-- `D ⊆ Γ^k` spans `ℚ^k`: no nonzero integral character vanishes on `D`. -/
def SpansCharacters {k : ℕ} (D : Set (Fin k → GammaU)) : Prop :=
  ∀ a : Fin k → ℤ, (∀ s ∈ D, monomial s a = 1) → a = 0

/-- A piece of a homogeneous decomposition (Lemma 3.3): a nonempty definable set `P ⊆ (RV^×)^N`
and an integral unimodular monomial change of the coordinates, given by a `ℤ`-basis
`(b_i)_{i < n'}, (c_j)_{j < k}` of `ℤ^N`, `x ↦ (z, u) = ((x^{b_i})_i, (x^{c_j})_j)`, such that

* (a) `P` becomes `Z × D^♯`, where `Z` is a subset of the residue torus `(𝕂^×)^{n'}` definable over
  `ℂ` and
  `D ⊆ Γ^k` (whose shape, cone or polyhedron, is stated in `lemma_3_3` and `lemma_3_3_rational`)
  spans `ℚ^k`;
* (b) each original coordinate is of the form `h(z) u^a` on `P`, with `h(z) = z^α` a monomial (in
  particular a nonvanishing function on `Z` defined over `ℂ`) and `a ∈ ℤ^k`. -/
structure HomogeneousPiece (B : Base (M := 𝕌)) (N : ℕ) where
  /-- The piece `P`. -/
  carrier : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) N)
  nonempty : carrier.carrier.Nonempty
  /-- The number of residue coordinates `z`. -/
  resArity : ℕ
  /-- The number of value coordinates `u`. -/
  valArity : ℕ
  /-- The monomial change of coordinates: a `ℤ`-basis of `ℤ^N`. -/
  basis : Module.Basis (Fin resArity ⊕ Fin valArity) ℤ (Fin N → ℤ)
  /-- The residue factor `Z ⊆ (𝕂^×)^{n'}`, defined over `ℂ` (also when `B` has rational values). -/
  Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) resArity)
  Z_subset : Z.carrier ⊆ residueTorus resArity
  /-- The value factor `D ⊆ Γ^k`. -/
  D : Set (Fin valArity → GammaU)
  D_spans : SpansCharacters D
  /-- (a): the new coordinates map `P` onto `Z × D^♯`. -/
  image : (fun x : Fin N → RVU =>
      ((fun i => monomial x (basis (.inl i))), (fun j => monomial x (basis (.inr j))))) ''
        carrier.carrier = Z.carrier ×ˢ sharp D
  /-- (b): every coordinate is a monomial `z^α u^a` in the new coordinates. -/
  coord : ∀ i : Fin N, ∃ (α : Fin resArity → ℤ) (a : Fin valArity → ℤ), ∀ x ∈ carrier.carrier,
    x i = monomial (fun l => monomial x (basis (.inl l))) α *
      monomial (fun l => monomial x (basis (.inr l))) a

/-- The graph `{(x, f(x))} ⊆ (RV^×)^{n + r}` of a map `f : U → (RV^×)^r`. -/
def graphSet {B : Base (M := 𝕌)} {n r : ℕ} (U : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc B (rawRVUnitSpace (M := 𝕌) r))) :
    Set (Fin (n + r) → RVU) :=
  {y | ∃ x : U, y = Fin.append x.val (f x).val}

/-! ## Private algebraic and lattice helpers -/

private theorem monomial_zero {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) :
    monomial x 0 = 1 := by
  simp [monomial]

private theorem monomial_add {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) (a b : Fin N → ℤ) :
    monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, zpow_add, Finset.prod_mul_distrib]

private theorem monomial_neg {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) (a : Fin N → ℤ) :
    monomial x (-a) = (monomial x a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem monomial_smul {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) (c : ℤ)
    (a : Fin N → ℤ) : monomial x (c • a) = (monomial x a) ^ c := by
  simp only [monomial, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul]

private theorem zpow_finset_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (x : G) (f : ι → ℤ) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private theorem monomial_single {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) (i : Fin N) :
    monomial x (Pi.single i (1 : ℤ)) = x i := by
  simp [monomial, Pi.single_apply]

private theorem monomial_map {G H : Type*} [CommGroup G] [CommGroup H] {N : ℕ}
    (φ : G →* H) (x : Fin N → G) (a : Fin N → ℤ) :
    φ (monomial x a) = monomial (fun i => φ (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem monomial_one_base {G : Type*} [CommGroup G] {N : ℕ} (a : Fin N → ℤ) :
    monomial (fun _ : Fin N => (1 : G)) a = 1 := by
  simp [monomial]

private theorem monomial_mul_base {G : Type*} [CommGroup G] {N : ℕ} (x y : Fin N → G)
    (a : Fin N → ℤ) : monomial (fun i => x i * y i) a = monomial x a * monomial y a := by
  simp [monomial, mul_zpow, Finset.prod_mul_distrib]

private theorem monomial_sum {G : Type*} [CommGroup G] {N : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin N → G) (s : Finset ι) (f : ι → Fin N → ℤ) :
    monomial x (∑ i ∈ s, f i) = ∏ i ∈ s, monomial x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, monomial_add, ih]

private theorem monomial_linearComb {G : Type*} [CommGroup G] {N M : ℕ}
    (x : Fin N → G) (v : Fin M → Fin N → ℤ) (c : Fin M → ℤ) :
    monomial x (∑ j : Fin M, c j • v j) = monomial (fun j => monomial x (v j)) c := by
  rw [monomial_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [monomial_smul]

private theorem monomial_append {G : Type*} [CommGroup G] {m k : ℕ}
    (x : Fin m → G) (y : Fin k → G) (a : Fin (m + k) → ℤ) :
    monomial (Fin.append x y) a =
      monomial x (fun i => a (Fin.castAdd k i)) * monomial y (fun j => a (Fin.natAdd m j)) := by
  simp only [monomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem gamma_zpow_eq_one_iff {γ : GammaU} {c : ℤ} :
    γ ^ c = 1 ↔ c = 0 ∨ γ = 1 := by
  constructor
  · intro h
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hi := congrArg DiamondIntegral.Section8.GammaCells.ι h
      rw [DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_one,
        ← Int.cast_smul_eq_zsmul ℚ] at hi
      have hq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have h0 : DiamondIntegral.Section8.GammaCells.ι γ = 0 :=
        (smul_eq_zero.mp hi).resolve_left hq
      exact DiamondIntegral.Section8.GammaCells.ι_injective
        (h0.trans DiamondIntegral.Section8.GammaCells.ι_one.symm)
  · rintro (rfl | rfl) <;> simp

private theorem monomial_recombine {G : Type*} [CommGroup G] {N M : ℕ}
    (z : Fin M → G) (c : Fin N → Fin M → ℤ) (w : Fin N → ℤ) :
    monomial (fun l => monomial z (c l)) w =
      monomial z (fun a => ∑ l : Fin N, w l * c l a) := by
  simp only [monomial]
  calc
    ∏ l : Fin N, (∏ a : Fin M, z a ^ c l a) ^ w l
        = ∏ l : Fin N, ∏ a : Fin M, z a ^ (w l * c l a) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← Finset.prod_zpow]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← zpow_mul, mul_comm]
    _ = ∏ a : Fin M, ∏ l : Fin N, z a ^ (w l * c l a) := Finset.prod_comm
    _ = ∏ a : Fin M, z a ^ ∑ l : Fin N, w l * c l a := by
          refine Finset.prod_congr rfl fun a _ => (zpow_finset_sum _ _ _).symm

private theorem basis_repr_expand {ι : Type*} [Fintype ι] {N : ℕ}
    (b : Module.Basis ι ℤ (Fin N → ℤ)) (w : Fin N → ℤ) (s : ι) :
    b.repr w s = ∑ l : Fin N, w l * b.repr (Pi.single l 1) s := by
  have hw : w = ∑ l : Fin N, w l • Pi.single l (1 : ℤ) := by
    funext t; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, LinearEquiv.map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]

/-- The monomial coordinate equivalence associated to a `ℤ`-basis `(b, c)` of `ℤ^N`. -/
private def basisEquiv {G : Type*} [CommGroup G] {p k N : ℕ}
    (b : Module.Basis (Fin p ⊕ Fin k) ℤ (Fin N → ℤ)) :
    (Fin N → G) ≃* (Fin p → G) × (Fin k → G) where
  toFun x := (fun i => monomial x (b (.inl i)), fun j => monomial x (b (.inr j)))
  invFun p_u l :=
    monomial p_u.1 (fun i => b.repr (Pi.single l 1) (.inl i)) *
      monomial p_u.2 (fun j => b.repr (Pi.single l 1) (.inr j))
  left_inv x := by
    funext l
    have hsum := (b.sum_repr (Pi.single l (1 : ℤ))).symm
    have h1 := congrArg (monomial x) hsum
    rw [monomial_single] at h1
    rw [h1, Fintype.sum_sum_type, monomial_add, monomial_linearComb, monomial_linearComb]
  right_inv zu := by
    rcases zu with ⟨z, u⟩
    apply Prod.ext
    · funext i
      simp only [monomial_mul_base, monomial_recombine]
      have hL : (fun a => ∑ l : Fin N, b (.inl i) l * b.repr (Pi.single l 1) (.inl a)) =
          fun a => b.repr (b (.inl i)) (.inl a) := funext fun a => (basis_repr_expand b _ _).symm
      have hR : (fun a => ∑ l : Fin N, b (.inl i) l * b.repr (Pi.single l 1) (.inr a)) =
          fun a => b.repr (b (.inl i)) (.inr a) := funext fun a => (basis_repr_expand b _ _).symm
      rw [hL, hR]
      simp [Module.Basis.repr_self, Finsupp.single_apply, monomial]
    · funext j
      simp only [monomial_mul_base, monomial_recombine]
      have hL : (fun a => ∑ l : Fin N, b (.inr j) l * b.repr (Pi.single l 1) (.inl a)) =
          fun a => b.repr (b (.inr j)) (.inl a) := funext fun a => (basis_repr_expand b _ _).symm
      have hR : (fun a => ∑ l : Fin N, b (.inr j) l * b.repr (Pi.single l 1) (.inr a)) =
          fun a => b.repr (b (.inr j)) (.inr a) := funext fun a => (basis_repr_expand b _ _).symm
      rw [hL, hR]
      simp [Module.Basis.repr_self, Finsupp.single_apply, monomial]
  map_mul' x y := by
    apply Prod.ext <;> funext i <;> exact monomial_mul_base x y _

private theorem basisEquiv_coord {G : Type*} [CommGroup G] {p k N : ℕ}
    (b : Module.Basis (Fin p ⊕ Fin k) ℤ (Fin N → ℤ)) (i : Fin N) :
    ∃ (α : Fin p → ℤ) (a : Fin k → ℤ), ∀ x : Fin N → G,
      x i = monomial (fun l => monomial x (b (.inl l))) α *
        monomial (fun l => monomial x (b (.inr l))) a :=
  ⟨fun l => b.repr (Pi.single i 1) (.inl l), fun l => b.repr (Pi.single i 1) (.inr l),
    fun x => (congrFun ((basisEquiv b).symm_apply_apply x) i).symm⟩

private theorem basisEquiv_monomial {G : Type*} [CommGroup G] {p k N : ℕ}
    (b : Module.Basis (Fin p ⊕ Fin k) ℤ (Fin N → ℤ)) (x : Fin N → G) (w : Fin N → ℤ) :
    monomial x w =
      monomial (basisEquiv b x).1 (fun i => b.repr w (.inl i)) *
        monomial (basisEquiv b x).2 (fun j => b.repr w (.inr j)) := by
  have hsum := (b.sum_repr w).symm
  conv_lhs => rw [hsum]
  rw [Fintype.sum_sum_type, monomial_add, monomial_linearComb, monomial_linearComb]
  rfl

private theorem basisEquiv_vrv {p k N : ℕ} (b : Module.Basis (Fin p ⊕ Fin k) ℤ (Fin N → ℤ))
    (x : Fin N → RVU) :
    (rvUnitTupleValues (basisEquiv b x).1, rvUnitTupleValues (basisEquiv b x).2) =
      basisEquiv b (rvUnitTupleValues x) := by
  apply Prod.ext <;> funext i <;> exact monomial_map vrv x _

/-- Extend a saturated sublattice `L ⊆ ℤ^m` to a `ℤ`-basis of `ℤ^m`. -/
private theorem exists_saturated_basis_extension {m : ℕ} (L : Submodule ℤ (Fin m → ℤ))
    (hsat : ∀ (c : ℤ) (v : Fin m → ℤ), c ≠ 0 → c • v ∈ L → v ∈ L) :
    ∃ (d k : ℕ) (b : Module.Basis (Fin d ⊕ Fin k) ℤ (Fin m → ℤ)),
      (∀ i : Fin d, b (.inl i) ∈ L) ∧
      (∀ v ∈ L, ∀ j : Fin k, b.repr v (.inr j) = 0) := by
  obtain ⟨r, F⟩ := L.smithNormalForm (Pi.basisFun ℤ (Fin m))
  have hmem : ∀ i : Fin r, F.bM (F.f i) ∈ L := by
    intro i
    have hN : F.a i • F.bM (F.f i) ∈ L := by
      rw [← F.snf i]
      exact (F.bN i).property
    have ha : F.a i ≠ 0 := by
      intro h0
      apply F.bN.ne_zero i
      apply Subtype.ext
      rw [F.snf i, h0, zero_smul]
      rfl
    exact hsat (F.a i) (F.bM (F.f i)) ha hN
  let C := DiamondIntegral.Section2.zeroFaceChart (Set.range F.f)
  let e : Fin C.zeroArity ⊕ Fin C.freeArity ≃ Fin m := finSumFinEquiv.trans C.coordinates
  let b : Module.Basis (Fin C.zeroArity ⊕ Fin C.freeArity) ℤ (Fin m → ℤ) := F.bM.reindex e.symm
  refine ⟨C.zeroArity, C.freeArity, b, ?_, ?_⟩
  · intro i
    have hb : b (.inl i) = F.bM (C.zeroIndex i) := by
      simp [b, e, DiamondIntegral.Section2.ZeroFaceChart.zeroIndex]
    rw [hb]
    obtain ⟨j, hj⟩ := C.zero_mem i
    change F.f j = C.zeroIndex i at hj
    rw [← hj]
    exact hmem j
  · intro v hv j
    have hrepr : b.repr v (.inr j) = F.bM.repr v (C.freeIndex j) := by
      simp [b, e, DiamondIntegral.Section2.ZeroFaceChart.freeIndex]
    rw [hrepr]
    exact F.repr_eq_zero_of_notMem_range ⟨v, hv⟩ (C.free_not_mem j)

private def prodToSumArrowEquiv (m k : ℕ) :
    ((Fin m → ℤ) × (Fin k → ℤ)) ≃ₗ[ℤ] (Fin m ⊕ Fin k → ℤ) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (f ∘ .inl, f ∘ .inr)
  map_add' p q := by funext i; cases i <;> rfl
  map_smul' c p := by funext i; cases i <;> rfl
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv f := by funext i; cases i <;> rfl

/-- Compose a `ℤ`-basis `b` on `Fin N → ℤ` with a `ℤ`-basis `bL` on the left block `Fin m → ℤ`. -/
private def composeBasisLeft {m k m₁ m₂ N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bL : Module.Basis (Fin m₁ ⊕ Fin m₂) ℤ (Fin m → ℤ)) :
    Module.Basis (Fin m₁ ⊕ Fin (m₂ + k)) ℤ (Fin N → ℤ) :=
  let bProd : Module.Basis ((Fin m₁ ⊕ Fin m₂) ⊕ Fin k) ℤ ((Fin m → ℤ) × (Fin k → ℤ)) :=
    bL.prod (Pi.basisFun ℤ (Fin k))
  let idx : ((Fin m₁ ⊕ Fin m₂) ⊕ Fin k) ≃ (Fin m₁ ⊕ Fin (m₂ + k)) :=
    (Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)
  (bProd.map ((prodToSumArrowEquiv m k).trans b.equivFun.symm)).reindex idx

private theorem composeBasisLeft_inl {m k m₁ m₂ N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bL : Module.Basis (Fin m₁ ⊕ Fin m₂) ℤ (Fin m → ℤ)) (i : Fin m₁) :
    composeBasisLeft b bL (.inl i) = ∑ l : Fin m, bL (.inl i) l • b (.inl l) := by
  simp only [composeBasisLeft, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have hidx : ((Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).symm (.inl i) = .inl (.inl i) := by
    apply ((Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).injective
    simp
  rw [hidx, LinearEquiv.trans_apply, Module.Basis.prod_apply]
  change b.equivFun.symm (Sum.elim (bL (.inl i)) 0) = _
  rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp

private theorem composeBasisLeft_inr_left {m k m₁ m₂ N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bL : Module.Basis (Fin m₁ ⊕ Fin m₂) ℤ (Fin m → ℤ)) (j : Fin m₂) :
    composeBasisLeft b bL (.inr (Fin.castAdd k j)) = ∑ l : Fin m, bL (.inr j) l • b (.inl l) := by
  simp only [composeBasisLeft, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have hidx : ((Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).symm (.inr (Fin.castAdd k j)) =
      .inl (.inr j) := by
    apply ((Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).injective
    simp
  rw [hidx, LinearEquiv.trans_apply, Module.Basis.prod_apply]
  change b.equivFun.symm (Sum.elim (bL (.inr j)) 0) = _
  rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp

private theorem composeBasisLeft_inr_right {m k m₁ m₂ N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bL : Module.Basis (Fin m₁ ⊕ Fin m₂) ℤ (Fin m → ℤ)) (j : Fin k) :
    composeBasisLeft b bL (.inr (Fin.natAdd m₂ j)) = b (.inr j) := by
  simp only [composeBasisLeft, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have hidx : ((Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).symm (.inr (Fin.natAdd m₂ j)) =
      .inr j := by
    apply ((Equiv.sumAssoc (Fin m₁) (Fin m₂) (Fin k)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).injective
    simp
  rw [hidx, LinearEquiv.trans_apply, Module.Basis.prod_apply]
  change b.equivFun.symm (Sum.elim 0 (Pi.basisFun ℤ (Fin k) j)) = _
  rw [Pi.basisFun_apply, Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp [Pi.single_apply]

private theorem basisEquiv_composeBasisLeft {G : Type*} [CommGroup G] {m k m₁ m₂ N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bL : Module.Basis (Fin m₁ ⊕ Fin m₂) ℤ (Fin m → ℤ)) (x : Fin N → G) :
    basisEquiv (composeBasisLeft b bL) x =
      ((basisEquiv bL (basisEquiv b x).1).1,
        Fin.append (basisEquiv bL (basisEquiv b x).1).2 (basisEquiv b x).2) := by
  apply Prod.ext
  · funext i
    change monomial x (composeBasisLeft b bL (.inl i)) = _
    rw [composeBasisLeft_inl, monomial_linearComb]
    rfl
  · funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · change monomial x (composeBasisLeft b bL (.inr (Fin.castAdd k j₁))) =
        Fin.append (basisEquiv bL (basisEquiv b x).1).2 (basisEquiv b x).2 (Fin.castAdd k j₁)
      rw [composeBasisLeft_inr_left, monomial_linearComb, Fin.append_left]
      rfl
    · change monomial x (composeBasisLeft b bL (.inr (Fin.natAdd m₂ j₂))) =
        Fin.append (basisEquiv bL (basisEquiv b x).1).2 (basisEquiv b x).2 (Fin.natAdd m₂ j₂)
      rw [composeBasisLeft_inr_right, Fin.append_right]
      rfl

/-- Compose a `ℤ`-basis `b` on `Fin N → ℤ` with a `ℤ`-basis `bR` on the right block `Fin k → ℤ`. -/
private def composeBasisRight {m k d k' N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bR : Module.Basis (Fin d ⊕ Fin k') ℤ (Fin k → ℤ)) :
    Module.Basis (Fin (m + d) ⊕ Fin k') ℤ (Fin N → ℤ) :=
  let bProd : Module.Basis (Fin m ⊕ (Fin d ⊕ Fin k')) ℤ ((Fin m → ℤ) × (Fin k → ℤ)) :=
    (Pi.basisFun ℤ (Fin m)).prod bR
  let idx : (Fin m ⊕ (Fin d ⊕ Fin k')) ≃ (Fin (m + d) ⊕ Fin k') :=
    (Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  (bProd.map ((prodToSumArrowEquiv m k).trans b.equivFun.symm)).reindex idx

private theorem composeBasisRight_inl_left {m k d k' N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bR : Module.Basis (Fin d ⊕ Fin k') ℤ (Fin k → ℤ)) (i : Fin m) :
    composeBasisRight b bR (.inl (Fin.castAdd d i)) = b (.inl i) := by
  simp only [composeBasisRight, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have hidx : ((Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).symm (.inl (Fin.castAdd d i)) =
      .inl i := by
    apply ((Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).injective
    simp
  rw [hidx, LinearEquiv.trans_apply, Module.Basis.prod_apply]
  change b.equivFun.symm (Sum.elim (Pi.basisFun ℤ (Fin m) i) 0) = _
  rw [Pi.basisFun_apply, Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp [Pi.single_apply]

private theorem composeBasisRight_inl_right {m k d k' N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bR : Module.Basis (Fin d ⊕ Fin k') ℤ (Fin k → ℤ)) (i : Fin d) :
    composeBasisRight b bR (.inl (Fin.natAdd m i)) = ∑ l : Fin k, bR (.inl i) l • b (.inr l) := by
  simp only [composeBasisRight, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have hidx : ((Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).symm (.inl (Fin.natAdd m i)) =
      .inr (.inl i) := by
    apply ((Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).injective
    simp
  rw [hidx, LinearEquiv.trans_apply, Module.Basis.prod_apply]
  change b.equivFun.symm (Sum.elim 0 (bR (.inl i))) = _
  rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp

private theorem composeBasisRight_inr {m k d k' N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bR : Module.Basis (Fin d ⊕ Fin k') ℤ (Fin k → ℤ)) (j : Fin k') :
    composeBasisRight b bR (.inr j) = ∑ l : Fin k, bR (.inr j) l • b (.inr l) := by
  simp only [composeBasisRight, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have hidx : ((Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).symm (.inr j) =
      .inr (.inr j) := by
    apply ((Equiv.sumAssoc (Fin m) (Fin d) (Fin k')).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).injective
    simp
  rw [hidx, LinearEquiv.trans_apply, Module.Basis.prod_apply]
  change b.equivFun.symm (Sum.elim 0 (bR (.inr j))) = _
  rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp

private theorem basisEquiv_composeBasisRight {G : Type*} [CommGroup G] {m k d k' N : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (bR : Module.Basis (Fin d ⊕ Fin k') ℤ (Fin k → ℤ)) (x : Fin N → G) :
    basisEquiv (composeBasisRight b bR) x =
      (Fin.append (basisEquiv b x).1 (basisEquiv bR (basisEquiv b x).2).1,
        (basisEquiv bR (basisEquiv b x).2).2) := by
  apply Prod.ext
  · funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · change monomial x (composeBasisRight b bR (.inl (Fin.castAdd d i₁))) =
        Fin.append (basisEquiv b x).1 (basisEquiv bR (basisEquiv b x).2).1 (Fin.castAdd d i₁)
      rw [composeBasisRight_inl_left, Fin.append_left]
      rfl
    · change monomial x (composeBasisRight b bR (.inl (Fin.natAdd m i₂))) =
        Fin.append (basisEquiv b x).1 (basisEquiv bR (basisEquiv b x).2).1 (Fin.natAdd m i₂)
      rw [composeBasisRight_inl_right, monomial_linearComb, Fin.append_right]
      rfl
  · funext j
    change monomial x (composeBasisRight b bR (.inr j)) = _
    rw [composeBasisRight_inr, monomial_linearComb]
    rfl

/-! ## Private definability and geometric piece-building helpers -/

private theorem gammaGroundDefinable_mono_gamma {B₁ B₂ : Base (M := 𝕌)} {Q : Space LRV 𝕌}
    {A : Set Q.Carrier} (hreal : B₁.real = B₂.real) (hgamma : B₁.gamma ⊆ B₂.gamma)
    (hA : GammaGroundDefinable ambient.hc B₁ Q A) :
    GammaGroundDefinable ambient.hc B₂ Q A := by
  obtain ⟨k, γ, hγ, hdef⟩ := hA
  refine ⟨k, γ, fun i => hgamma (hγ i), ?_⟩
  rwa [← hreal]

private def rvUnitSplitGlobalMap (S : Set 𝕌) (n r : ℕ) :
    Map (DefSet.univ (rawRVUnitSpace (M := 𝕌) (n + r)) S)
      (DefSet.univ ((rawRVUnitSpace (M := 𝕌) n).prod (rawRVUnitSpace (M := 𝕌) r)) S) := by
  let f : (Fin (n + r) → RVU) → (Fin n → RVU) × (Fin r → RVU) :=
    fun y => (fun i => y (Fin.castAdd r i), fun j => y (Fin.natAdd n j))
  let F : (Fin (n + r) → 𝕌) → (Fin n ⊕ Fin r → 𝕌) :=
    fun z => Sum.elim (fun i => z (Fin.castAdd r i)) (fun j => z (Fin.natAdd n j))
  have hFdef : S.DefinableMap LRV F := by
    intro s
    cases s with
    | inl i => exact Set.DefinableFun.proj LRV (i := Fin.castAdd r i)
    | inr j => exact Set.DefinableFun.proj LRV (i := Fin.natAdd n j)
  have hCode (c : (rawRVUnitSpace (M := 𝕌) (n + r)).domain) :
      F c.val = Sum.elim (rvUnitValues (f ((rawRVUnitSpace (n + r)).decode c)).1)
        (rvUnitValues (f ((rawRVUnitSpace (n + r)).decode c)).2) := by
    have hdec := rvUnitValues_decode c
    funext s
    cases s with
    | inl i => exact (congrFun hdec (Fin.castAdd r i)).symm
    | inr j => exact (congrFun hdec (Fin.natAdd n j)).symm
  have hdom (c : (rawRVUnitSpace (M := 𝕌) (n + r)).domain) :
      F c.val ∈ ((rawRVUnitSpace (M := 𝕌) n).prod (rawRVUnitSpace (M := 𝕌) r)).domain := by
    change (F c.val ∘ Sum.inl ∈ (rawRVUnitSpace (M := 𝕌) n).domain) ∧
      (F c.val ∘ Sum.inr ∈ (rawRVUnitSpace (M := 𝕌) r).domain)
    rw [hCode c]
    exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩
  refine Map.ofCodes _ f F hFdef hdom ?_
  intro c
  apply Prod.ext
  · apply rvUnitValues_injective
    exact (rvUnitValues_decode _).trans
      (congrArg (fun z : Fin n ⊕ Fin r → 𝕌 => z ∘ Sum.inl) (hCode c))
  · apply rvUnitValues_injective
    exact (rvUnitValues_decode _).trans
      (congrArg (fun z : Fin n ⊕ Fin r → 𝕌 => z ∘ Sum.inr) (hCode c))

private theorem graphSet_definable {B : Base (M := 𝕌)} {n r : ℕ}
    (U : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc B (rawRVUnitSpace (M := 𝕌) r))) :
    GammaGroundDefinable ambient.hc B (rawRVUnitSpace (M := 𝕌) (n + r)) (graphSet U f) := by
  have hpre := f.graph_definable.preimage (rvUnitSplitGlobalMap B.real n r)
  apply hpre.congr
  intro y
  change (∃ a : U, a.val = (fun i => y (Fin.castAdd r i)) ∧
      (f a).val = (fun j => y (Fin.natAdd n j))) ↔
    ∃ x : U, y = Fin.append x.val (f x).val
  constructor
  · rintro ⟨a, h1, h2⟩
    refine ⟨a, funext fun t => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · rw [Fin.append_left, h1]
    · rw [Fin.append_right, h2]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · funext i; exact (Fin.append_left x.val (f x).val i).symm
    · funext j; exact (Fin.append_right x.val (f x).val j).symm

private def basisGlobalMap {p k N : ℕ}
    (b : Module.Basis (Fin p ⊕ Fin k) ℤ (Fin N → ℤ)) (S : Set 𝕌) :
    Map (DefSet.univ (rawRVUnitSpace (M := 𝕌) N) S)
      (DefSet.univ ((rawRVUnitSpace (M := 𝕌) p).prod (rawRVUnitSpace (M := 𝕌) k)) S) := by
  let f : (Fin N → RVU) → (Fin p → RVU) × (Fin k → RVU) := basisEquiv b
  let F : (Fin N → 𝕌) → (Fin p ⊕ Fin k → 𝕌) := fun z s => (rvIntegerMonomialTerm (b s)).realize z
  have hFdef : S.DefinableMap LRV F :=
    fun s => Set.DefinableFun.of_empty (rvIntegerMonomialTerm (b s)).definableFun_realize
  have hval (x : Fin N → RVU) :
      F (rvUnitValues x) = Sum.elim (rvUnitValues (f x).1) (rvUnitValues (f x).2) := by
    funext s
    have ht := rvIntegerMonomialTerm_realize (b s) (fun j => (x j : CanonicalRV.RVSort 𝕌))
    change (rvIntegerMonomialTerm (b s)).realize (rvUnitValues x) = _
    rw [show rvUnitValues x = rvValues (fun j => (x j : CanonicalRV.RVSort 𝕌)) from rfl, ht]
    cases s with
    | inl i =>
      change (∏ j, (x j : CanonicalRV.RVSort 𝕌) ^ b (.inl i) j).val =
        ((∏ j, x j ^ b (.inl i) j : RVU) : CanonicalRV.RVSort 𝕌).val
      congr 1
      simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
    | inr j =>
      change (∏ l, (x l : CanonicalRV.RVSort 𝕌) ^ b (.inr j) l).val =
        ((∏ l, x l ^ b (.inr j) l : RVU) : CanonicalRV.RVSort 𝕌).val
      congr 1
      simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hCode (c : (rawRVUnitSpace (M := 𝕌) N).domain) :
      F c.val = Sum.elim (rvUnitValues (f ((rawRVUnitSpace N).decode c)).1)
        (rvUnitValues (f ((rawRVUnitSpace N).decode c)).2) := by
    have hh := hval ((rawRVUnitSpace N).decode c)
    rwa [rvUnitValues_decode] at hh
  have hdom (c : (rawRVUnitSpace (M := 𝕌) N).domain) :
      F c.val ∈ ((rawRVUnitSpace (M := 𝕌) p).prod (rawRVUnitSpace (M := 𝕌) k)).domain := by
    change (F c.val ∘ Sum.inl ∈ (rawRVUnitSpace (M := 𝕌) p).domain) ∧
      (F c.val ∘ Sum.inr ∈ (rawRVUnitSpace (M := 𝕌) k).domain)
    rw [hCode c]
    exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩
  refine Map.ofCodes _ f F hFdef hdom ?_
  intro c
  apply Prod.ext
  · apply rvUnitValues_injective
    exact (rvUnitValues_decode _).trans
      (congrArg (fun z : Fin p ⊕ Fin k → 𝕌 => z ∘ Sum.inl) (hCode c))
  · apply rvUnitValues_injective
    exact (rvUnitValues_decode _).trans
      (congrArg (fun z : Fin p ⊕ Fin k → 𝕌 => z ∘ Sum.inr) (hCode c))

private theorem monomial_fullGammaFunction (B : Base (M := 𝕌)) {k : ℕ} (a : Fin k → ℤ) :
    FullGammaFunction (integrationGammaBase B) (fun s : Fin k → GammaU => monomial s a) :=
  FullGammaFunction.prod Finset.univ (fun i s => s i ^ a i)
    (fun i _ => (FullGammaFunction.proj (integrationGammaBase B) i).zpow (a i))

private theorem fullGammaSyntax_finset_forall {B : Base (M := 𝕌)} {k : ℕ} {α : Type*}
    (t : Finset α) (P : α → (Fin k → GammaU) → Prop)
    (hP : ∀ a ∈ t, IntegrationInACVF.Section3ACVF.FullGammaSyntax.Definable (integrationGammaBase B) (P a)) :
    IntegrationInACVF.Section3ACVF.FullGammaSyntax.Definable (integrationGammaBase B)
      (fun s => ∀ a ∈ t, P a s) := by
  induction t using Finset.induction_on with
  | empty =>
    have h1 := (FullGammaFunction.one (α := Fin k) (integrationGammaBase B)).eq
      (FullGammaFunction.one (α := Fin k) (integrationGammaBase B))
    exact h1.congr fun s => by simp
  | insert a t ha ih =>
    have hhead := hP a (Finset.mem_insert_self a t)
    have htail := ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
    exact (hhead.and htail).congr fun s => by simp

private theorem cone_gammaDefinable {k : ℕ} (E I : Finset (Fin k → ℤ)) :
    GammaGroundDefinable ambient.hc C_base ((volumeGammaSpace ambient.hc).power (Fin k))
      {s : Fin k → GammaU | (∀ a ∈ E, monomial s a = 1) ∧ ∀ c ∈ I, 1 < monomial s c} := by
  apply gammaGroundGammaPower_predicate_definable
  refine (fullGammaSyntax_finset_forall E _ fun a _ => ?_).and
    (fullGammaSyntax_finset_forall I _ fun c _ => ?_)
  · exact (monomial_fullGammaFunction C_base a).eq (FullGammaFunction.one _)
  · exact (FullGammaFunction.one _).lt (monomial_fullGammaFunction C_base c)

private theorem polyhedron_gammaDefinable {k : ℕ} (E I : Finset ((Fin k → ℤ) × ℚ)) :
    GammaGroundDefinable ambient.hc S0_base ((volumeGammaSpace ambient.hc).power (Fin k))
      {s : Fin k → GammaU | (∀ a ∈ E, monomial s a.1 = ratVal a.2) ∧
        ∀ c ∈ I, ratVal c.2 < monomial s c.1} := by
  apply gammaGroundGammaPower_predicate_definable
  refine (fullGammaSyntax_finset_forall E _ fun a _ => ?_).and
    (fullGammaSyntax_finset_forall I _ fun c _ => ?_)
  · exact (monomial_fullGammaFunction S0_base a.1).eq
      (FullGammaFunction.constant (ratVal a.2)
        (integrationGammaDefinable (GammaParameters.gamma_name_definable S0_base (ratVal a.2) ⟨a.2, rfl⟩)))
  · exact (FullGammaFunction.constant (ratVal c.2)
        (integrationGammaDefinable (GammaParameters.gamma_name_definable S0_base (ratVal c.2) ⟨c.2, rfl⟩))).lt
      (monomial_fullGammaFunction S0_base c.1)

private def residueTorusDefSet (B : Base (M := 𝕌)) (m : ℕ) :
    GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) m) :=
  let G : GammaGroundDefSet ambient.hc B ((volumeGammaSpace ambient.hc).power (Fin m)) :=
    ⟨{s : Fin m → GammaU | ∀ i : Fin m, s i = 1}, gammaGroundGammaPower_predicate_definable _
      ((fullGammaSyntax_finset_forall (B := B) Finset.univ (fun i (s : Fin m → GammaU) => s i = 1)
        (fun i _ => (FullGammaFunction.proj _ i).eq (FullGammaFunction.one _))).congr
          fun s => by simp)⟩
  ⟨residueTorus m, (gammaGroundRVUnitGammaPreimage G).definable.congr fun z => by
    change (∀ i : Fin m, vrv (z i) = 1) ↔ z ∈ residueTorus m
    rfl⟩

private def mkHomogeneousPiece {B : Base (M := 𝕌)} {N resArity valArity : ℕ}
    (hreal : C_base.real = B.real) (hgamma : C_base.gamma ⊆ B.gamma)
    (basis : Module.Basis (Fin resArity ⊕ Fin valArity) ℤ (Fin N → ℤ))
    (Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) resArity))
    (hZne : Z.carrier.Nonempty) (hZsub : Z.carrier ⊆ residueTorus resArity)
    (D : GammaGroundDefSet ambient.hc B ((volumeGammaSpace ambient.hc).power (Fin valArity)))
    (hDne : D.carrier.Nonempty) (hDspans : SpansCharacters D.carrier) :
    HomogeneousPiece B N := by
  let ZB : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) resArity) :=
    ⟨Z.carrier, gammaGroundDefinable_mono_gamma hreal hgamma Z.definable⟩
  let prodSet := ZB.prod (gammaGroundRVUnitGammaPreimage D)
  let carrier : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) N) :=
    ⟨{x | basisEquiv basis x ∈ prodSet.carrier},
      (prodSet.definable.preimage (basisGlobalMap basis B.real)).congr fun _ => Iff.rfl⟩
  have himg : (fun x : Fin N → RVU =>
      ((fun i => monomial x (basis (.inl i))), (fun j => monomial x (basis (.inr j))))) ''
        carrier.carrier = Z.carrier ×ˢ sharp D.carrier := by
    ext ⟨z, u⟩
    change (∃ x, basisEquiv basis x ∈ Z.carrier ×ˢ sharp D.carrier ∧ basisEquiv basis x = (z, u)) ↔
      (z, u) ∈ Z.carrier ×ˢ sharp D.carrier
    constructor
    · rintro ⟨x, hx, hxe⟩; rwa [← hxe]
    · intro hzu
      exact ⟨(basisEquiv basis).symm (z, u),
        by rwa [(basisEquiv basis).apply_symm_apply], (basisEquiv basis).apply_symm_apply _⟩
  have hne : carrier.carrier.Nonempty := by
    obtain ⟨z, hz⟩ := hZne
    obtain ⟨s, hs⟩ := hDne
    obtain ⟨u, hu⟩ := rvUnitTupleValues_surjective (M := 𝕌) valArity s
    refine ⟨(basisEquiv basis).symm (z, u), ?_⟩
    change basisEquiv basis ((basisEquiv basis).symm (z, u)) ∈ Z.carrier ×ˢ sharp D.carrier
    rw [(basisEquiv basis).apply_symm_apply]
    exact ⟨hz, by change rvUnitTupleValues u ∈ D.carrier; rwa [hu]⟩
  exact
    { carrier := carrier
      nonempty := hne
      resArity := resArity
      valArity := valArity
      basis := basis
      Z := Z
      Z_subset := hZsub
      D := D.carrier
      D_spans := hDspans
      image := himg
      coord := fun i =>
        let ⟨α, a, h⟩ := basisEquiv_coord (G := RVU) basis i
        ⟨α, a, fun x _ => h x⟩ }

private theorem reduceToSpanning_cone {m k N : ℕ}
    (b₀ : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (Z₀ : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m))
    (hZ₀ne : Z₀.carrier.Nonempty) (hZ₀sub : Z₀.carrier ⊆ residueTorus m)
    {D₀ : Set (Fin k → GammaU)} (hD₀ : IsRelOpenRatCone D₀) :
    ∃ P : HomogeneousPiece C_base N,
      IsRelOpenRatCone P.D ∧
      P.carrier.carrier = {x | basisEquiv b₀ x ∈ Z₀.carrier ×ˢ sharp D₀} := by
  obtain ⟨hD₀ne, E, I, hD₀eq⟩ := hD₀
  let L : Submodule ℤ (Fin k → ℤ) :=
    { carrier := {a | ∀ s ∈ D₀, monomial s a = 1}
      add_mem' := fun ha hb s hs => by rw [monomial_add, ha s hs, hb s hs, mul_one]
      zero_mem' := fun s _ => monomial_zero s
      smul_mem' := fun c a ha s hs => by rw [monomial_smul, ha s hs, one_zpow] }
  have hsat : ∀ (c : ℤ) (v : Fin k → ℤ), c ≠ 0 → c • v ∈ L → v ∈ L := by
    intro c v hc hcv s hs
    have h1 : monomial s v ^ c = 1 := by rw [← monomial_smul]; exact hcv s hs
    exact (gamma_zpow_eq_one_iff.mp h1).resolve_left hc
  obtain ⟨d, k', bD, hbL, hbRep⟩ := exists_saturated_basis_extension L hsat
  let D : Set (Fin k' → GammaU) := (fun s => (basisEquiv bD s).2) '' D₀
  have hDmem : ∀ t : Fin k' → GammaU, t ∈ D ↔ (basisEquiv bD).symm (1, t) ∈ D₀ := by
    intro t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 : (basisEquiv bD s).1 = 1 := funext fun i => hbL i s hs
      have heq : ((1 : Fin d → GammaU), (basisEquiv bD s).2) = basisEquiv bD s :=
        Prod.ext h1.symm rfl
      rw [heq, (basisEquiv bD).symm_apply_apply]
      exact hs
    · intro hs
      refine ⟨(basisEquiv bD).symm (1, t), hs, ?_⟩
      dsimp only
      rw [(basisEquiv bD).apply_symm_apply]
  have hDne : D.Nonempty := hD₀ne.image _
  have hDspans : SpansCharacters D := by
    intro a ha
    have hvL : (∑ j : Fin k', a j • bD (.inr j)) ∈ L := by
      intro s hs
      rw [monomial_linearComb]
      exact ha _ ⟨s, hs, rfl⟩
    funext j
    have h0 := hbRep _ hvL j
    rw [map_sum] at h0
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, LinearEquiv.map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h0
    simpa using h0
  let proj : (Fin k → ℤ) → (Fin k' → ℤ) := fun a j => bD.repr a (.inr j)
  have hmon (t : Fin k' → GammaU) (a : Fin k → ℤ) :
      monomial ((basisEquiv bD).symm (1, t)) a = monomial t (proj a) := by
    rw [basisEquiv_monomial bD, (basisEquiv bD).apply_symm_apply]
    simp [monomial, proj]
  have hDeq : D = {t | (∀ a ∈ E.image proj, monomial t a = 1) ∧
      ∀ c ∈ I.image proj, 1 < monomial t c} := by
    ext t
    rw [hDmem, hD₀eq]
    simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hE, hI⟩
      exact ⟨fun a ha => by rw [← hmon]; exact hE a ha,
        fun c hc => by rw [← hmon]; exact hI c hc⟩
    · rintro ⟨hE, hI⟩
      exact ⟨fun a ha => by rw [hmon]; exact hE a ha,
        fun c hc => by rw [hmon]; exact hI c hc⟩
  let Ddef : GammaGroundDefSet ambient.hc C_base ((volumeGammaSpace ambient.hc).power (Fin k')) :=
    ⟨D, by rw [hDeq]; exact cone_gammaDefinable (E.image proj) (I.image proj)⟩
  let Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) (m + d)) :=
    ⟨{z | (fun i => z (Fin.castAdd d i)) ∈ Z₀.carrier ∧
        (fun j => z (Fin.natAdd m j)) ∈ residueTorus d},
      ((Z₀.prod (residueTorusDefSet C_base d)).definable.preimage
        (rvUnitSplitGlobalMap C_base.real m d)).congr fun _ => Iff.rfl⟩
  have hZne : Z.carrier.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hZ₀ne
    refine ⟨Fin.append z₀ (fun _ => 1), ?_, ?_⟩
    · simpa [Fin.append_left] using hz₀
    · intro j; simp [Fin.append_right]
  have hZsub : Z.carrier ⊆ residueTorus (m + d) := by
    intro z ⟨hz₁, hz₂⟩ t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · exact hZ₀sub hz₁ i
    · exact hz₂ j
  let bFinal := composeBasisRight b₀ bD
  let P := mkHomogeneousPiece (B := C_base) rfl subset_rfl bFinal Z hZne hZsub Ddef hDne hDspans
  refine ⟨P, ⟨hDne, E.image proj, I.image proj, hDeq⟩, ?_⟩
  ext x
  change basisEquiv bFinal x ∈ Z.carrier ×ˢ sharp D ↔
    basisEquiv b₀ x ∈ Z₀.carrier ×ˢ sharp D₀
  rw [basisEquiv_composeBasisRight]
  have hsplit : (Fin.append (basisEquiv b₀ x).1 (basisEquiv bD (basisEquiv b₀ x).2).1 ∈ Z.carrier) ↔
      (basisEquiv b₀ x).1 ∈ Z₀.carrier ∧ (basisEquiv bD (basisEquiv b₀ x).2).1 ∈ residueTorus d := by
    change ((fun i => Fin.append _ _ (Fin.castAdd d i)) ∈ Z₀.carrier ∧
        (fun j => Fin.append _ _ (Fin.natAdd m j)) ∈ residueTorus d) ↔ _
    simp only [Fin.append_left, Fin.append_right]
  change (Fin.append (basisEquiv b₀ x).1 (basisEquiv bD (basisEquiv b₀ x).2).1 ∈ Z.carrier ∧
      rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).2 ∈ D) ↔
    (basisEquiv b₀ x).1 ∈ Z₀.carrier ∧ rvUnitTupleValues (basisEquiv b₀ x).2 ∈ D₀
  rw [hsplit, and_assoc]
  refine and_congr Iff.rfl ?_
  have hv := basisEquiv_vrv bD (basisEquiv b₀ x).2
  have hv1 : rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).1 =
      (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).1 := congrArg Prod.fst hv
  have hv2 : rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).2 =
      (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).2 := congrArg Prod.snd hv
  rw [hv2, hDmem]
  constructor
  · rintro ⟨hres, hD0⟩
    have h1 : (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).1 = 1 := by
      rw [← hv1]; funext i; exact hres i
    have heq : ((1 : Fin d → GammaU), (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).2) =
        basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2) := Prod.ext h1.symm rfl
    rw [heq, (basisEquiv bD).symm_apply_apply] at hD0
    exact hD0
  · intro hD0
    have h1 : (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).1 = 1 :=
      funext fun i => hbL i _ hD0
    refine ⟨fun i => ?_, ?_⟩
    · change rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).1 i = 1
      rw [hv1, h1]; rfl
    · have heq : ((1 : Fin d → GammaU), (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).2) =
          basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2) := Prod.ext h1.symm rfl
      rw [heq, (basisEquiv bD).symm_apply_apply]
      exact hD0

private theorem reduceToSpanning_polyhedron {m k N : ℕ}
    (b₀ : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin N → ℤ))
    (Z₀ : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m))
    (hZ₀ne : Z₀.carrier.Nonempty) (hZ₀sub : Z₀.carrier ⊆ residueTorus m)
    {D₀ : Set (Fin k → GammaU)} (hD₀ : IsRelOpenRatPolyhedron D₀) :
    ∃ P : HomogeneousPiece S0_base N,
      IsRelOpenRatPolyhedron P.D ∧
      P.carrier.carrier = {x | basisEquiv b₀ x ∈ Z₀.carrier ×ˢ sharp D₀} := by
  obtain ⟨hD₀ne, E, I, hD₀eq⟩ := hD₀
  let L : Submodule ℤ (Fin k → ℤ) :=
    { carrier := {a | ∀ s ∈ D₀, monomial s a = 1}
      add_mem' := fun ha hb s hs => by rw [monomial_add, ha s hs, hb s hs, mul_one]
      zero_mem' := fun s _ => monomial_zero s
      smul_mem' := fun c a ha s hs => by rw [monomial_smul, ha s hs, one_zpow] }
  have hsat : ∀ (c : ℤ) (v : Fin k → ℤ), c ≠ 0 → c • v ∈ L → v ∈ L := by
    intro c v hc hcv s hs
    have h1 : monomial s v ^ c = 1 := by rw [← monomial_smul]; exact hcv s hs
    exact (gamma_zpow_eq_one_iff.mp h1).resolve_left hc
  obtain ⟨d, k', bD, hbL, hbRep⟩ := exists_saturated_basis_extension L hsat
  let D : Set (Fin k' → GammaU) := (fun s => (basisEquiv bD s).2) '' D₀
  have hDmem : ∀ t : Fin k' → GammaU, t ∈ D ↔ (basisEquiv bD).symm (1, t) ∈ D₀ := by
    intro t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 : (basisEquiv bD s).1 = 1 := funext fun i => hbL i s hs
      have heq : ((1 : Fin d → GammaU), (basisEquiv bD s).2) = basisEquiv bD s :=
        Prod.ext h1.symm rfl
      rw [heq, (basisEquiv bD).symm_apply_apply]
      exact hs
    · intro hs
      refine ⟨(basisEquiv bD).symm (1, t), hs, ?_⟩
      dsimp only
      rw [(basisEquiv bD).apply_symm_apply]
  have hDne : D.Nonempty := hD₀ne.image _
  have hDspans : SpansCharacters D := by
    intro a ha
    have hvL : (∑ j : Fin k', a j • bD (.inr j)) ∈ L := by
      intro s hs
      rw [monomial_linearComb]
      exact ha _ ⟨s, hs, rfl⟩
    funext j
    have h0 := hbRep _ hvL j
    rw [map_sum] at h0
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, LinearEquiv.map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h0
    simpa using h0
  let proj : ((Fin k → ℤ) × ℚ) → ((Fin k' → ℤ) × ℚ) := fun aq => (fun j => bD.repr aq.1 (.inr j), aq.2)
  have hmon (t : Fin k' → GammaU) (a : Fin k → ℤ) :
      monomial ((basisEquiv bD).symm (1, t)) a = monomial t (fun j => bD.repr a (.inr j)) := by
    rw [basisEquiv_monomial bD, (basisEquiv bD).apply_symm_apply]
    simp [monomial]
  have hDeq : D = {t | (∀ a ∈ E.image proj, monomial t a.1 = ratVal a.2) ∧
      ∀ c ∈ I.image proj, ratVal c.2 < monomial t c.1} := by
    ext t
    rw [hDmem, hD₀eq]
    simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hE, hI⟩
      exact ⟨fun a ha => by rw [← hmon]; exact hE a ha,
        fun c hc => by rw [← hmon]; exact hI c hc⟩
    · rintro ⟨hE, hI⟩
      exact ⟨fun a ha => by rw [hmon]; exact hE a ha,
        fun c hc => by rw [hmon]; exact hI c hc⟩
  let Ddef : GammaGroundDefSet ambient.hc S0_base ((volumeGammaSpace ambient.hc).power (Fin k')) :=
    ⟨D, by rw [hDeq]; exact polyhedron_gammaDefinable (E.image proj) (I.image proj)⟩
  let Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) (m + d)) :=
    ⟨{z | (fun i => z (Fin.castAdd d i)) ∈ Z₀.carrier ∧
        (fun j => z (Fin.natAdd m j)) ∈ residueTorus d},
      ((Z₀.prod (residueTorusDefSet C_base d)).definable.preimage
        (rvUnitSplitGlobalMap C_base.real m d)).congr fun _ => Iff.rfl⟩
  have hZne : Z.carrier.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hZ₀ne
    refine ⟨Fin.append z₀ (fun _ => 1), ?_, ?_⟩
    · simpa [Fin.append_left] using hz₀
    · intro j; simp [Fin.append_right]
  have hZsub : Z.carrier ⊆ residueTorus (m + d) := by
    intro z ⟨hz₁, hz₂⟩ t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · exact hZ₀sub hz₁ i
    · exact hz₂ j
  let bFinal := composeBasisRight b₀ bD
  let P := mkHomogeneousPiece (B := S0_base) rfl (Set.empty_subset _) bFinal Z hZne hZsub Ddef hDne hDspans
  refine ⟨P, ⟨hDne, E.image proj, I.image proj, hDeq⟩, ?_⟩
  ext x
  change basisEquiv bFinal x ∈ Z.carrier ×ˢ sharp D ↔
    basisEquiv b₀ x ∈ Z₀.carrier ×ˢ sharp D₀
  rw [basisEquiv_composeBasisRight]
  have hsplit : (Fin.append (basisEquiv b₀ x).1 (basisEquiv bD (basisEquiv b₀ x).2).1 ∈ Z.carrier) ↔
      (basisEquiv b₀ x).1 ∈ Z₀.carrier ∧ (basisEquiv bD (basisEquiv b₀ x).2).1 ∈ residueTorus d := by
    change ((fun i => Fin.append _ _ (Fin.castAdd d i)) ∈ Z₀.carrier ∧
        (fun j => Fin.append _ _ (Fin.natAdd m j)) ∈ residueTorus d) ↔ _
    simp only [Fin.append_left, Fin.append_right]
  change (Fin.append (basisEquiv b₀ x).1 (basisEquiv bD (basisEquiv b₀ x).2).1 ∈ Z.carrier ∧
      rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).2 ∈ D) ↔
    (basisEquiv b₀ x).1 ∈ Z₀.carrier ∧ rvUnitTupleValues (basisEquiv b₀ x).2 ∈ D₀
  rw [hsplit, and_assoc]
  refine and_congr Iff.rfl ?_
  have hv := basisEquiv_vrv bD (basisEquiv b₀ x).2
  have hv1 : rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).1 =
      (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).1 := congrArg Prod.fst hv
  have hv2 : rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).2 =
      (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).2 := congrArg Prod.snd hv
  rw [hv2, hDmem]
  constructor
  · rintro ⟨hres, hD0⟩
    have h1 : (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).1 = 1 := by
      rw [← hv1]; funext i; exact hres i
    have heq : ((1 : Fin d → GammaU), (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).2) =
        basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2) := Prod.ext h1.symm rfl
    rw [heq, (basisEquiv bD).symm_apply_apply] at hD0
    exact hD0
  · intro hD0
    have h1 : (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).1 = 1 :=
      funext fun i => hbL i _ hD0
    refine ⟨fun i => ?_, ?_⟩
    · change rvUnitTupleValues (basisEquiv bD (basisEquiv b₀ x).2).1 i = 1
      rw [hv1, h1]; rfl
    · have heq : ((1 : Fin d → GammaU), (basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2)).2) =
          basisEquiv bD (rvUnitTupleValues (basisEquiv b₀ x).2) := Prod.ext h1.symm rfl
      rw [heq, (basisEquiv bD).symm_apply_apply]
      exact hD0

/-! ## Private model-theoretic, value-group cell, and residue-definability helpers -/

private theorem ratVal_zero : ratVal 0 = 1 := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, zero_smul, DiamondIntegral.Section8.GammaCells.ι_one]

private theorem ratVal_neg (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, DiamondIntegral.Section8.GammaCells.ι_inv,
    DiamondIntegral.Section8.GammaCells.ι_qpow]
  exact neg_smul q (DiamondIntegral.Section8.GammaCells.ι AllExponent.Section2.tVal)

private theorem ratVal_add (q r : ℚ) : ratVal (q + r) = ratVal q * ratVal r := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_mul, DiamondIntegral.Section8.GammaCells.ι_qpow,
    DiamondIntegral.Section8.GammaCells.ι_qpow, DiamondIntegral.Section8.GammaCells.ι_qpow, add_smul]

private theorem ratVal_zpow (q : ℚ) (c : ℤ) : ratVal q ^ c = ratVal (c * q) := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
    DiamondIntegral.Section8.GammaCells.ι_qpow, mul_smul, Int.cast_smul_eq_zsmul]

private theorem ratVal_injective : Function.Injective ratVal := by
  intro q r h
  have hi := congrArg DiamondIntegral.Section8.GammaCells.ι h
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, DiamondIntegral.Section8.GammaCells.ι_qpow] at hi
  have hsub : (q - r) • DiamondIntegral.Section8.GammaCells.ι AllExponent.Section2.tVal = 0 := by
    rw [sub_eq_add_neg, add_smul, neg_smul, hi, add_neg_cancel]
  have ht0 : DiamondIntegral.Section8.GammaCells.ι AllExponent.Section2.tVal ≠ 0 := by
    have hlt := DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient
    have hlt' : (0 : DiamondIntegral.Section8.GammaCells.Hull GammaU) <
        DiamondIntegral.Section8.GammaCells.ι AllExponent.Section2.tVal := by
      rw [← DiamondIntegral.Section8.GammaCells.ι_one,
        DiamondIntegral.Section8.GammaCells.ι_lt_iff]
      exact hlt
    exact hlt'.ne'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right ht0)

private theorem halfspaceBoolean_mono {k : ℕ} {Δ₁ Δ₂ : Set GammaU} (hΔ : Δ₁ ⊆ Δ₂)
    {X : Set (Fin k → GammaU)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean Δ₁ X) :
    DiamondIntegral.Section2.GammaStable.HalfspaceBoolean Δ₂ X := by
  induction hX with
  | halfspace m δ hδ => exact .halfspace m δ (hΔ hδ)
  | compl _ ih => exact .compl ih
  | inter _ _ ih₁ ih₂ => exact .inter ih₁ ih₂
  | univ => exact .univ

private theorem substructureValues_CC :
    ∀ δ ∈ DiamondIntegral.Section2.GammaStable.substructureValues
        (Substructure.closure LRV (Remark815.CC ambient)),
      δ = 1 := by
  have hCC_sub : Remark815.CC ambient ⊆
      (DiamondIntegral.Section5.vfFieldSubstructure ambient.hc (Remark815.EE ambient) : Set 𝕌) := by
    rintro _ ⟨c, rfl⟩
    exact (DiamondIntegral.Section5.vfFieldCarrier_vf (Remark815.EE ambient)
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c)).mpr ⟨c, rfl⟩
  have hcl : Substructure.closure LRV (Remark815.CC ambient) ≤
      DiamondIntegral.Section5.vfFieldSubstructure ambient.hc (Remark815.EE ambient) :=
    Substructure.closure_le.mpr hCC_sub
  rintro δ ⟨c, hcK, hc0, hcδ⟩
  have hcar : c.val ∈ (DiamondIntegral.Section5.vfFieldSubstructure ambient.hc
      (Remark815.EE ambient) : Set 𝕌) := hcl hcK
  obtain ⟨a, ha, hac⟩ := (DiamondIntegral.Section5.vfFieldCarrier_rv _ c).mp hcar
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hc0
    rw [← hac]
    exact (ValuedModelMap.encodedRv_zero (M := 𝕌)).trans (Subtype.ext RVOperations.zero_val.symm)
  have hv := Remark815.EE_value ambient a ha ha0
  apply Subtype.ext
  rw [← hcδ, ← hac]
  exact hv

private theorem definable_puiseuxBase_of_S0 {n : ℕ} (sn : Fin n → SortTag) (A : Set (Fin n → 𝕌))
    (hA : DefinableOverBase S0_base sn A) :
    DefinableOverBase (DiamondIntegral.Section8.PuiseuxValues.base ambient) sn A := by
  have hreal : S0_base.real ⊆ (DiamondIntegral.Section8.PuiseuxValues.base ambient).real :=
    Remark815.CC_sub_real ambient
  have hgamma : ∀ γ ∈ S0_base.gamma,
      GammaDefinableClosureAtBase (DiamondIntegral.Section8.PuiseuxValues.base ambient) γ := by
    rintro γ ⟨q, rfl⟩
    exact AllExponent.Section2.ratVal_definable_S q
  exact hA.eliminate_definable_params
    (fun a ha => (subset_closureBase (DiamondIntegral.Section8.PuiseuxValues.base ambient)).1 (hreal ha))
    hgamma

private theorem definableOverBase_emptyGamma_raw {R : Set 𝕌} {n : ℕ} {sn : Fin n → SortTag}
    {A : Set (Fin n → 𝕌)} (hA : DefinableOverBase ⟨R, ∅⟩ sn A) :
    R.Definable LRV A := by
  obtain ⟨k, γ, hγ, hdef⟩ := hA
  cases k with
  | succ k => exact absurd (hγ 0) (Set.notMem_empty _)
  | zero =>
    have hA' := (GammaParameters.with_zero_iff R γ sn A).mp hdef
    have hraw := ((definableOver_iff_normalized_raw R sn A).mp hA').1
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical ambient.hc] at hraw
    exact hraw

private theorem gammaGroundGammaPower_to_codeSet_definable {B : Base (M := 𝕌)} {k : ℕ}
    {G : Set (Fin k → GammaU)}
    (hG : GammaGroundDefinable ambient.hc B ((volumeGammaSpace ambient.hc).power (Fin k)) G) :
    DefinableOverBase B (fun _ => .rv) (DiamondIntegral.Section2.GammaStable.codeSet G) := by
  have hfull := (gammaGroundDefinable_iff_full_rv_codes
    ((volumeGammaSpace ambient.hc).power (Fin k)) (gammaPower_code_proper ambient.hc) G).mp hG
  have hre : FullRawDefinable (integrationGammaBase B)
      (fun z : Fin k → 𝕌 => z ∈ DiamondIntegral.Section2.GammaStable.codeSet G) := by
    have h1 := FullRawDefinable.reindex hfull
      (fun p : Fin k × Fin 1 => p.1)
    apply h1.congr
    intro z
    change (∃ hz : (fun p : Fin k × Fin 1 => z p.1) ∈ ((volumeGammaSpace ambient.hc).power (Fin k)).domain,
      ((volumeGammaSpace ambient.hc).power (Fin k)).decode ⟨_, hz⟩ ∈ G) ↔
      (GammaSyntax.Proper z ∧ GammaSyntax.decode z ∈ G)
    have hdom : ((fun p : Fin k × Fin 1 => z p.1) ∈
        ((volumeGammaSpace ambient.hc).power (Fin k)).domain) ↔ GammaSyntax.Proper z := Iff.rfl
    constructor
    · rintro ⟨hz, hdec⟩
      refine ⟨hdom.mp hz, ?_⟩
      have he : ((volumeGammaSpace ambient.hc).power (Fin k)).decode ⟨_, hz⟩ =
          GammaSyntax.decode z := by
        funext i
        exact (codeValue_raw ⟨⟨z i, (hz i).1⟩, (hz i).2⟩).symm
      rwa [← he]
    · rintro ⟨hz, hdec⟩
      refine ⟨hdom.mpr hz, ?_⟩
      have he : ((volumeGammaSpace ambient.hc).power (Fin k)).decode ⟨_, hdom.mpr hz⟩ =
          GammaSyntax.decode z := by
        funext i
        exact (codeValue_raw ⟨⟨z i, (hz i).1⟩, (hz i).2⟩).symm
      rwa [he]
  exact (integrationGammaDefinable_iff (fun z hz i => (hz.1 i).1)).mpr hre

private theorem gammaGround_halfspaceBoolean_C {k : ℕ} {G : Set (Fin k → GammaU)}
    (hG : GammaGroundDefinable ambient.hc C_base ((volumeGammaSpace ambient.hc).power (Fin k)) G) :
    DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set GammaU) G := by
  have hdef := definableOverBase_emptyGamma_raw (gammaGroundGammaPower_to_codeSet_definable hG)
  have hsmall : Cardinal.mk (Remark815.CC ambient) < ambient.G.κ :=
    (Cardinal.mk_le_mk_of_subset (Remark815.CC_sub_real ambient)).trans_lt ambient.G.small_real
  have hhb := DiamondIntegral.Section2.GammaStable.gamma_stably_embedded ambient.hc
    ambient.G.uncountable ambient.G.saturated ambient.G.homogeneous
    (Remark815.CC ambient) hsmall G hdef
  exact halfspaceBoolean_mono (fun δ hδ => Set.mem_singleton_iff.mpr (substructureValues_CC δ hδ)) hhb

private theorem gammaGround_halfspaceBoolean_S0 {k : ℕ} {G : Set (Fin k → GammaU)}
    (hG : GammaGroundDefinable ambient.hc S0_base ((volumeGammaSpace ambient.hc).power (Fin k)) G) :
    DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (Set.range ratVal) G := by
  have hdef := definableOverBase_emptyGamma_raw
    (definable_puiseuxBase_of_S0 _ _ (gammaGroundGammaPower_to_codeSet_definable hG))
  have hhb := DiamondIntegral.Section2.GammaStable.gamma_stably_embedded ambient.hc
    ambient.G.uncountable ambient.G.saturated ambient.G.homogeneous
    (ambient.G.real : Set 𝕌) ambient.G.small_real G hdef
  exact halfspaceBoolean_mono (fun δ hδ => by
    obtain ⟨q, rfl⟩ := DiamondIntegral.Section8.PuiseuxValues.substructureValues_rational ambient δ hδ
    exact ⟨q, rfl⟩) hhb

private def gammaSign (x y : GammaU) : Fin 3 :=
  if x = y then 0 else if y < x then 1 else 2

private theorem gammaSign_eq_zero {x y : GammaU} : gammaSign x y = 0 ↔ x = y := by
  unfold gammaSign
  split_ifs with h1 h2 <;> simp [h1]

private theorem gammaSign_eq_one {x y : GammaU} : gammaSign x y = 1 ↔ y < x := by
  unfold gammaSign
  split_ifs with h1 h2
  · subst h1; simp
  · simp [h2]
  · simp [h2]

private theorem gammaSign_eq_two {x y : GammaU} : gammaSign x y = 2 ↔ x < y := by
  unfold gammaSign
  split_ifs with h1 h2
  · subst h1; simp
  · simp [not_lt.mpr h2.le]
  · simp only [true_iff]
    exact lt_of_le_of_ne (not_lt.mp h2) h1

private theorem le_iff_gammaSign_ne_one {x y : GammaU} : x ≤ y ↔ gammaSign x y ≠ 1 := by
  rw [← not_lt, ← gammaSign_eq_one]

private theorem halfspaceBoolean_cone_partition {k : ℕ} {G : Set (Fin k → GammaU)}
    (hG : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set GammaU) G) :
    ∃ (L : ℕ) (C : Fin L → Set (Fin k → GammaU)),
      (∀ l, IsRelOpenRatCone (C l)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (⋃ l, C l) = G := by
  have hfin : ∃ M : Finset (Fin k → ℤ), ∀ s t : Fin k → GammaU,
      (∀ a ∈ M, gammaSign (monomial s a) 1 = gammaSign (monomial t a) 1) → (s ∈ G ↔ t ∈ G) := by
    induction hG with
    | halfspace m δ hδ =>
      have h1 : δ = 1 := Set.mem_singleton_iff.mp hδ
      subst h1
      refine ⟨{m}, fun s t h => ?_⟩
      change monomial s m ≤ 1 ↔ monomial t m ≤ 1
      rw [le_iff_gammaSign_ne_one, le_iff_gammaSign_ne_one, h m (Finset.mem_singleton_self m)]
    | compl _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨M, fun s t h => not_congr (hM s t h)⟩
    | inter _ _ ih₁ ih₂ =>
      obtain ⟨M₁, hM₁⟩ := ih₁
      obtain ⟨M₂, hM₂⟩ := ih₂
      refine ⟨M₁ ∪ M₂, fun s t h => and_congr
        (hM₁ s t fun a ha => h a (Finset.mem_union_left M₂ ha))
        (hM₂ s t fun a ha => h a (Finset.mem_union_right M₁ ha))⟩
    | univ => exact ⟨∅, fun _ _ _ => Iff.rfl⟩
  obtain ⟨M, hM⟩ := hfin
  let cell (σ : M → Fin 3) : Set (Fin k → GammaU) :=
    {s | ∀ a : M, gammaSign (monomial s a.1) 1 = σ a}
  let J := {σ : M → Fin 3 // (cell σ).Nonempty ∧ cell σ ⊆ G}
  let _ : Fintype J := Fintype.ofFinite J
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun l => cell (e l).val, ?_, ?_, ?_⟩
  · intro l
    refine ⟨(e l).property.1, ?_⟩
    let σ := (e l).val
    let E : Finset (Fin k → ℤ) := M.attach.filter (fun a => σ a = 0) |>.image Subtype.val
    let I₁ : Finset (Fin k → ℤ) := M.attach.filter (fun a => σ a = 1) |>.image Subtype.val
    let I₂ : Finset (Fin k → ℤ) := M.attach.filter (fun a => σ a = 2) |>.image (fun a => -a.val)
    refine ⟨E, I₁ ∪ I₂, ?_⟩
    ext s
    simp only [cell, Set.mem_ofPred_eq, Finset.mem_union, E, I₁, I₂, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · intro hs
      refine ⟨?_, ?_⟩
      · rintro a ⟨b, hb, rfl⟩
        exact gammaSign_eq_zero.mp ((hs b).trans hb)
      · rintro c (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact gammaSign_eq_one.mp ((hs b).trans hb)
        · rw [monomial_neg, one_lt_inv']
          exact gammaSign_eq_two.mp ((hs b).trans hb)
    · rintro ⟨hE, hI⟩ a
      change gammaSign (monomial s a.1) 1 = σ a
      have hcases : σ a = 0 ∨ σ a = 1 ∨ σ a = 2 := by
        generalize σ a = t
        fin_cases t <;> simp
      rcases hcases with h0 | h1 | h2
      · rw [h0]; exact gammaSign_eq_zero.mpr (hE a.1 ⟨a, h0, rfl⟩)
      · rw [h1]; exact gammaSign_eq_one.mpr (hI a.1 (Or.inl ⟨a, h1, rfl⟩))
      · rw [h2]
        have hlt := hI (-a.1) (Or.inr ⟨a, h2, rfl⟩)
        rw [monomial_neg, one_lt_inv'] at hlt
        exact gammaSign_eq_two.mpr hlt
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro s hsi hsj
    apply hij
    apply e.injective
    apply Subtype.ext
    funext a
    exact (hsi a).symm.trans (hsj a)
  · ext s
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hsl⟩
      exact (e l).property.2 hsl
    · intro hsG
      let σ : M → Fin 3 := fun a => gammaSign (monomial s a.1) 1
      have hs : s ∈ cell σ := fun _ => rfl
      have hsub : cell σ ⊆ G := fun t ht => (hM s t (fun a ha => (ht ⟨a, ha⟩).symm)).mp hsG
      obtain ⟨l, hl⟩ := e.surjective ⟨σ, ⟨s, hs⟩, hsub⟩
      exact ⟨l, by simpa [hl] using hs⟩

private theorem halfspaceBoolean_polyhedron_partition {k : ℕ} {G : Set (Fin k → GammaU)}
    (hG : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (Set.range ratVal) G) :
    ∃ (L : ℕ) (C : Fin L → Set (Fin k → GammaU)),
      (∀ l, IsRelOpenRatPolyhedron (C l)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (⋃ l, C l) = G := by
  have hfin : ∃ M : Finset ((Fin k → ℤ) × ℚ), ∀ s t : Fin k → GammaU,
      (∀ x ∈ M, gammaSign (monomial s x.1) (ratVal x.2) = gammaSign (monomial t x.1) (ratVal x.2)) →
      (s ∈ G ↔ t ∈ G) := by
    induction hG with
    | halfspace m δ hδ =>
      obtain ⟨q, rfl⟩ := hδ
      refine ⟨{(m, q)}, fun s t h => ?_⟩
      change monomial s m ≤ ratVal q ↔ monomial t m ≤ ratVal q
      rw [le_iff_gammaSign_ne_one, le_iff_gammaSign_ne_one,
        h (m, q) (Finset.mem_singleton_self (m, q))]
    | compl _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨M, fun s t h => not_congr (hM s t h)⟩
    | inter _ _ ih₁ ih₂ =>
      obtain ⟨M₁, hM₁⟩ := ih₁
      obtain ⟨M₂, hM₂⟩ := ih₂
      refine ⟨M₁ ∪ M₂, fun s t h => and_congr
        (hM₁ s t fun x hx => h x (Finset.mem_union_left M₂ hx))
        (hM₂ s t fun x hx => h x (Finset.mem_union_right M₁ hx))⟩
    | univ => exact ⟨∅, fun _ _ _ => Iff.rfl⟩
  obtain ⟨M, hM⟩ := hfin
  let cell (σ : M → Fin 3) : Set (Fin k → GammaU) :=
    {s | ∀ x : M, gammaSign (monomial s x.1.1) (ratVal x.1.2) = σ x}
  let J := {σ : M → Fin 3 // (cell σ).Nonempty ∧ cell σ ⊆ G}
  let _ : Fintype J := Fintype.ofFinite J
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun l => cell (e l).val, ?_, ?_, ?_⟩
  · intro l
    refine ⟨(e l).property.1, ?_⟩
    let σ := (e l).val
    let E : Finset ((Fin k → ℤ) × ℚ) := M.attach.filter (fun x => σ x = 0) |>.image Subtype.val
    let I₁ : Finset ((Fin k → ℤ) × ℚ) := M.attach.filter (fun x => σ x = 1) |>.image Subtype.val
    let I₂ : Finset ((Fin k → ℤ) × ℚ) :=
      M.attach.filter (fun x => σ x = 2) |>.image (fun x => (-x.val.1, -x.val.2))
    refine ⟨E, I₁ ∪ I₂, ?_⟩
    ext s
    simp only [cell, Set.mem_ofPred_eq, Finset.mem_union, E, I₁, I₂, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · intro hs
      refine ⟨?_, ?_⟩
      · rintro a ⟨b, hb, rfl⟩
        exact gammaSign_eq_zero.mp ((hs b).trans hb)
      · rintro c (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact gammaSign_eq_one.mp ((hs b).trans hb)
        · rw [monomial_neg, ratVal_neg, inv_lt_inv_iff]
          exact gammaSign_eq_two.mp ((hs b).trans hb)
    · rintro ⟨hE, hI⟩ x
      change gammaSign (monomial s x.1.1) (ratVal x.1.2) = σ x
      have hcases : σ x = 0 ∨ σ x = 1 ∨ σ x = 2 := by
        generalize σ x = t
        fin_cases t <;> simp
      rcases hcases with h0 | h1 | h2
      · rw [h0]; exact gammaSign_eq_zero.mpr (hE x.1 ⟨x, h0, rfl⟩)
      · rw [h1]; exact gammaSign_eq_one.mpr (hI x.1 (Or.inl ⟨x, h1, rfl⟩))
      · rw [h2]
        have hlt := hI (-x.1.1, -x.1.2) (Or.inr ⟨x, h2, rfl⟩)
        rw [monomial_neg, ratVal_neg, inv_lt_inv_iff] at hlt
        exact gammaSign_eq_two.mpr hlt
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro s hsi hsj
    apply hij
    apply e.injective
    apply Subtype.ext
    funext x
    exact (hsi x).symm.trans (hsj x)
  · ext s
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hsl⟩
      exact (e l).property.2 hsl
    · intro hsG
      let σ : M → Fin 3 := fun x => gammaSign (monomial s x.1.1) (ratVal x.1.2)
      have hs : s ∈ cell σ := fun _ => rfl
      have hsub : cell σ ⊆ G := fun t ht => (hM s t (fun x hx => (ht ⟨x, hx⟩).symm)).mp hsG
      obtain ⟨l, hl⟩ := e.surjective ⟨σ, ⟨s, hs⟩, hsub⟩
      exact ⟨l, by simpa [hl] using hs⟩

private theorem halfspaceBoolean_one_sq_invariant {k : ℕ} {S : Set (Fin k → GammaU)}
    (hS : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set GammaU) S) :
    ∀ s : Fin k → GammaU, (fun i => s i ^ (2 : ℕ)) ∈ S ↔ s ∈ S := by
  induction hS with
  | halfspace m δ hδ =>
    have h1 : δ = 1 := Set.mem_singleton_iff.mp hδ
    subst h1
    intro s
    have hpow : (∏ i, (s i ^ (2 : ℕ)) ^ m i) = (∏ i, s i ^ m i) ^ (2 : ℕ) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast (s i), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    change (∏ i, (s i ^ (2 : ℕ)) ^ m i) ≤ 1 ↔ (∏ i, s i ^ m i) ≤ 1
    rw [hpow]
    constructor
    · intro h
      by_contra hlt
      have hlt' : (1 : GammaU) < ∏ i, s i ^ m i := not_le.mp hlt
      have h2 : (1 : GammaU) < (∏ i, s i ^ m i) ^ (2 : ℕ) := by
        rw [pow_two]; exact one_lt_mul' hlt' hlt'
      exact not_lt_of_ge h h2
    · intro h
      rw [pow_two]; simpa using mul_le_mul' h h
  | compl _ ih => intro s; exact not_congr (ih s)
  | inter _ _ ih₁ ih₂ => intro s; exact and_congr (ih₁ s) (ih₂ s)
  | univ => intro _; exact Iff.rfl

private theorem finite_gamma_C_subset_one {m : ℕ} {S : Set (Fin m → GammaU)}
    (hfin : S.Finite)
    (hS : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set GammaU) S) :
    ∀ s ∈ S, ∀ i : Fin m, s i = 1 := by
  have hiter : ∀ (n : ℕ) (s : Fin m → GammaU), s ∈ S → (fun j => s j ^ (2 ^ n : ℕ)) ∈ S := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hs
    | succ n ih =>
      intro s hs
      have h1 := (halfspaceBoolean_one_sq_invariant hS (fun j => s j ^ (2 ^ n : ℕ))).mpr (ih s hs)
      convert h1 using 1
      funext j
      rw [pow_succ, pow_mul]
  intro s hs i
  by_contra hne
  let f : ℕ → Fin m → GammaU := fun n j => s j ^ (2 ^ n : ℕ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hi : s i ^ (2 ^ a : ℕ) = s i ^ (2 ^ b : ℕ) := congrFun hab i
    have hdiff : s i ^ (((2 ^ a : ℕ) : ℤ) - ((2 ^ b : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, hi, mul_inv_cancel]
    have h0 := (gamma_zpow_eq_one_iff.mp hdiff).resolve_right hne
    have hnat : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast sub_eq_zero.mp h0
    exact Nat.pow_right_injective (by norm_num) hnat
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact hiter n s hs
  exact Set.infinite_range_of_injective hf_inj (hfin.subset hsub)

/-- Build a group homomorphism `Additive ℚ →* (RVResidueField 𝕌)ˣ` sending `1` to `u`. -/
private theorem exists_rat_hom_to_residueUnits (u : (RVResidueField 𝕌)ˣ) :
    ∃ φ : ℚ → (RVResidueField 𝕌)ˣ,
      (∀ q r, φ (q + r) = φ q * φ r) ∧ φ 1 = u := by
  let _ : IsAlgClosed (SpecialTransformations.Milestone0.Transfer.VFType (M := 𝕌)) :=
    VFAlgClosed.isAlgClosed_vfType
  let _ : IsAlgClosed (RVResidueField 𝕌) :=
    ProvedResidueClosure.provedResidueClosure _ _ Values.presentationValuation
  have hroot : ∀ (n : ℕ) (_ : n ≠ 0) (v : (RVResidueField 𝕌)ˣ),
      ∃ w : (RVResidueField 𝕌)ˣ, w ^ n = v := by
    intro n hn v
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (v : RVResidueField 𝕌) (Nat.pos_of_ne_zero hn)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hw
      exact v.ne_zero hw.symm
    exact ⟨Units.mk0 w hw0, Units.ext hw⟩
  let nextRoot (k : ℕ) (v : (RVResidueField 𝕌)ˣ) : (RVResidueField 𝕌)ˣ :=
    Classical.choose (hroot (k + 1) (Nat.succ_ne_zero k) v)
  have hnextRoot (k : ℕ) (v : (RVResidueField 𝕌)ˣ) : (nextRoot k v) ^ (k + 1) = v :=
    Classical.choose_spec (hroot (k + 1) (Nat.succ_ne_zero k) v)
  let seq : ℕ → (RVResidueField 𝕌)ˣ := fun n => Nat.rec u (fun k prev => nextRoot k prev) n
  have hseq_step (k : ℕ) : seq (k + 1) ^ (k + 1) = seq k := hnextRoot k (seq k)
  have hseq_le : ∀ {m n : ℕ}, m ≤ n → seq n ^ (n.factorial / m.factorial) = seq m := by
    intro m n hmn
    induction hmn with
    | refl =>
      rw [Nat.div_self (Nat.factorial_pos m), pow_one]
    | @step n hmn ih =>
      have hdvd : m.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hmn
      have hdiv : (n + 1).factorial / m.factorial = (n + 1) * (n.factorial / m.factorial) := by
        rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
      rw [hdiv, pow_mul, hseq_step, ih]
  let φ : ℚ → (RVResidueField 𝕌)ˣ := fun q => seq q.den ^ (q.num * ((q.den - 1).factorial : ℤ))
  have hscale : ∀ (q : ℚ) (N : ℕ), q.den ≤ N →
      φ q = seq N ^ (q.num * ((N.factorial / q.den : ℕ) : ℤ)) := by
    intro q N hN
    have hd : q.den ≠ 0 := q.den_ne_zero
    have hdvd : q.den.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hN
    have hfac : q.den.factorial = q.den * (q.den - 1).factorial := by
      cases hq : q.den with
      | zero => exact absurd hq hd
      | succ d => simp [Nat.factorial_succ]
    have hmul : (N.factorial / q.den.factorial) * (q.den - 1).factorial = N.factorial / q.den := by
      have h1 : N.factorial / q.den.factorial * q.den.factorial = N.factorial :=
        Nat.div_mul_cancel hdvd
      have h2 : q.den * ((N.factorial / q.den.factorial) * (q.den - 1).factorial) = N.factorial := by
        calc
          q.den * ((N.factorial / q.den.factorial) * (q.den - 1).factorial)
              = (N.factorial / q.den.factorial) * (q.den * (q.den - 1).factorial) := by ring
          _ = (N.factorial / q.den.factorial) * q.den.factorial := by rw [hfac]
          _ = N.factorial := h1
      exact Nat.eq_div_of_mul_eq_right hd h2
    change seq q.den ^ (q.num * ((q.den - 1).factorial : ℤ)) = _
    rw [← hseq_le hN, ← zpow_natCast, ← zpow_mul]
    congr 1
    have hmulZ : ((N.factorial / q.den.factorial : ℕ) : ℤ) * ((q.den - 1).factorial : ℤ) =
        ((N.factorial / q.den : ℕ) : ℤ) := by exact_mod_cast hmul
    calc
      ((N.factorial / q.den.factorial : ℕ) : ℤ) * (q.num * ((q.den - 1).factorial : ℤ))
          = q.num * (((N.factorial / q.den.factorial : ℕ) : ℤ) * ((q.den - 1).factorial : ℤ)) := by ring
      _ = q.num * ((N.factorial / q.den : ℕ) : ℤ) := by rw [hmulZ]
  refine ⟨φ, ?_, ?_⟩
  · intro q r
    let N := max (q + r).den (max q.den r.den)
    have hqr : (q + r).den ≤ N := le_max_left _ _
    have hq : q.den ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hr : r.den ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    rw [hscale (q + r) N hqr, hscale q N hq, hscale r N hr, ← zpow_add]
    congr 1
    have hcast : ∀ (x : ℚ), x.den ≤ N →
        ((x.num * ((N.factorial / x.den : ℕ) : ℤ) : ℤ) : ℚ) = x * (N.factorial : ℚ) := by
      intro x hx
      have hdvd : x.den ∣ N.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero x.den_ne_zero) hx
      have hdiv : ((N.factorial / x.den : ℕ) : ℚ) * (x.den : ℚ) = (N.factorial : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
      have hxq : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
      push_cast
      calc
        (x.num : ℚ) * ((N.factorial / x.den : ℕ) : ℚ)
            = (x * (x.den : ℚ)) * ((N.factorial / x.den : ℕ) : ℚ) := by rw [hxq]
        _ = x * (((N.factorial / x.den : ℕ) : ℚ) * (x.den : ℚ)) := by ring
        _ = x * (N.factorial : ℚ) := by rw [hdiv]
    exact_mod_cast (by
      rw [hcast (q + r) hqr, Int.cast_add, hcast q hq, hcast r hr, add_mul] :
        (((q + r).num * ((N.factorial / (q + r).den : ℕ) : ℤ) : ℤ) : ℚ) =
          ((q.num * ((N.factorial / q.den : ℕ) : ℤ) + r.num * ((N.factorial / r.den : ℕ) : ℤ) : ℤ) : ℚ))
  · have h1 : seq 1 = u := by
      have hs := hseq_step 0
      simpa [seq] using hs
    simp [φ, h1]

private theorem exists_residue_character {m : ℕ} (δ : Fin m → GammaU)
    (hind : ∀ c : Fin m → ℤ, monomial δ c = 1 → c = 0)
    (r : Fin m → (RVResidueField 𝕌)ˣ) :
    ∃ χ : GammaU →* (RVResidueField 𝕌)ˣ, ∀ j : Fin m, χ (δ j) = r j := by
  have hli : LinearIndependent ℚ (fun j : Fin m => DiamondIntegral.Section8.GammaCells.ι (δ j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ j : Fin m, (g j).den
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (g j).den_ne_zero
    have hDmul : ∀ j : Fin m, ∃ c : ℤ, (D : ℚ) * g j = (c : ℚ) := by
      intro j
      have hdvd : (g j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      refine ⟨((D / (g j).den : ℕ) : ℤ) * (g j).num, ?_⟩
      have hdiv : ((D / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden0 : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g j).den_ne_zero
      have hgj : (g j) * ((g j).den : ℚ) = ((g j).num : ℚ) := Rat.mul_den_eq_num (g j)
      push_cast
      calc
        (D : ℚ) * g j = (((D / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ)) * g j := by rw [hdiv]
        _ = ((D / (g j).den : ℕ) : ℚ) * (g j * ((g j).den : ℚ)) := by ring
        _ = ((D / (g j).den : ℕ) : ℚ) * ((g j).num : ℚ) := by rw [hgj]
    choose c hc using hDmul
    have hsum0 : ∑ j : Fin m, c j • DiamondIntegral.Section8.GammaCells.ι (δ j) = 0 := by
      have h1 : (D : ℚ) • ∑ j : Fin m, g j • DiamondIntegral.Section8.GammaCells.ι (δ j) = 0 := by
        rw [hg, smul_zero]
      rw [Finset.smul_sum] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, hc j, Int.cast_smul_eq_zsmul]
    have hmon : monomial δ c = 1 := by
      apply DiamondIntegral.Section8.GammaCells.ι_injective
      rw [monomial, DiamondIntegral.Section8.GammaCells.ι_prod,
        DiamondIntegral.Section8.GammaCells.ι_one]
      simpa only [DiamondIntegral.Section8.GammaCells.ι_zpow] using hsum0
    have hc0 := hind c hmon
    intro j
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
    have hcj : (D : ℚ) * g j = 0 := by rw [hc j, hc0]; simp
    exact (mul_eq_zero.mp hcj).resolve_left hDq
  let f : (Fin m → ℚ) →ₗ[ℚ] DiamondIntegral.Section8.GammaCells.Hull GammaU :=
    Fintype.linearCombination ℚ (fun j : Fin m => DiamondIntegral.Section8.GammaCells.ι (δ j))
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    funext j
    exact Fintype.linearIndependent_iff.mp hli g hg j
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective f hker
  choose φ hφmul hφone using fun j : Fin m => exists_rat_hom_to_residueUnits (r j)
  have hφzero : ∀ j : Fin m, φ j 0 = 1 := by
    intro j
    have h : φ j 0 * φ j 0 = φ j 0 * 1 := by
      rw [← hφmul j 0 0, add_zero, mul_one]
    exact mul_left_cancel h
  let χ : GammaU →* (RVResidueField 𝕌)ˣ :=
    { toFun := fun γ => ∏ j : Fin m, φ j (L (DiamondIntegral.Section8.GammaCells.ι γ) j)
      map_one' := by
        simp [DiamondIntegral.Section8.GammaCells.ι_one, hφzero]
      map_mul' := fun x y => by
        simp [DiamondIntegral.Section8.GammaCells.ι_mul, map_add, hφmul, Finset.prod_mul_distrib] }
  refine ⟨χ, fun j => ?_⟩
  have hLδ : L (DiamondIntegral.Section8.GammaCells.ι (δ j)) = Pi.single j 1 := by
    have hfsingle : f (Pi.single j 1) = DiamondIntegral.Section8.GammaCells.ι (δ j) := by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply]
    rw [← hfsingle]
    exact LinearMap.congr_fun hL (Pi.single j 1)
  change ∏ i : Fin m, φ i (L (DiamondIntegral.Section8.GammaCells.ι (δ j)) i) = r j
  rw [hLδ]
  rw [Finset.prod_eq_single j]
  · simp [hφone]
  · intro i _ hij; simp [hij, hφzero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem gammaGroundDefinableRVValues_C_eq_bot :
    gammaGroundDefinableRVValues C_base = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro γ ⟨c, hc, rfl⟩
  let S : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) 1) :=
    ⟨{fun _ : Fin 1 => c}, by
      rw [gammaGroundRVUnit_definable_iff]
      have h1 : DefinableOverBase C_base (fun _ : Fin 1 => .rv) {z : Fin 1 → 𝕌 | z 0 = c.val.val} :=
        hc
      convert h1 using 1
      ext z
      simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; rfl
      · intro hz; funext i; fin_cases i; exact hz.symm⟩
  let G := DiamondIntegral.Section5.groundRVValueImage S
  have hGcar : G.carrier = {fun _ : Fin 1 => vrv c} := by
    rw [DiamondIntegral.Section5.groundRVValueImage_carrier]
    ext s
    simp only [Set.mem_image, S, Set.mem_singleton_iff, exists_eq_left]
    exact eq_comm
  have hhb := gammaGround_halfspaceBoolean_C G.definable
  rw [hGcar] at hhb
  exact finite_gamma_C_subset_one (Set.finite_singleton _) hhb (fun _ => vrv c) rfl 0

private theorem rvCharacterTwist_S0_by_C
    (χ : (GammaU ⧸ gammaGroundDefinableRVValues C_base) →* (RVResidueField 𝕌)ˣ)
    {n : ℕ} (A : Set (Fin n → 𝕌)) (hA : DefinableOverBase S0_base (fun _ => .rv) A)
    (u : Fin n → CanonicalRV.RVSort 𝕌) :
    (fun i => (u i).val) ∈ A ↔
      (fun i => (rvOriginalGroundCharacterTwistZero C_base χ (u i)).val) ∈ A := by
  obtain ⟨k, γ, _, R, hRA⟩ := hA
  let T : Set (Fin (k + n) → 𝕌) := {z |
    ((fun i => z (Fin.castAdd n i)), (fun i => z (Fin.natAdd k i))) ∈ R.carrier}
  have hd : C_base.real.Definable LRV T := by
    have h := R.definable
    rw [canonical_normalize_eq ambient.hc] at h
    exact h.preimage_comp (finSumFinEquiv : Fin k ⊕ Fin n ≃ Fin (k + n))
  have hp : ∀ z ∈ T, ∀ i, sortEval .rv (z i) := by
    intro z hz i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (R.proper _ hz).1 j |>.1
    · exact (R.proper _ hz).2 j
  have hd' := raw_definableOver_sorted ambient.hc C_base.real (fun _ => .rv) T hd hp
  let c := representatives γ
  let d := fun i => gammaCodeCharacterTwist C_base χ (c i)
  let t : Fin (k + n) → CanonicalRV.RVSort 𝕌 := Fin.append (fun i => (c i).val) u
  have hf := rvCharacterTwist_definableOver C_base χ T hd' t
  have hrow (a : Fin k → CanonicalRV.RVSort 𝕌) (b : Fin n → CanonicalRV.RVSort 𝕌) :
      (fun i => (Fin.append a b i).val) ∈ T ↔
        ((fun i => (a i).val), (fun i => (b i).val)) ∈ R.carrier := by
    change ((fun i => (Fin.append a b (Fin.castAdd n i)).val),
      (fun i => (Fin.append a b (Fin.natAdd k i)).val)) ∈ R.carrier ↔ _
    simp only [Fin.append_left, Fin.append_right]
  have ht : (fun i => rvOriginalGroundCharacterTwistZero C_base χ (t i)) =
      Fin.append (fun i => (d i).val) (fun i => rvOriginalGroundCharacterTwistZero C_base χ (u i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [t, Fin.append_left, d, gammaCodeCharacterTwist]
    · simp only [t, Fin.append_right]
  change (fun i => (t i).val) ∈ T ↔
    (fun i => ((fun j => rvOriginalGroundCharacterTwistZero C_base χ (t j)) i).val) ∈ T at hf
  rw [ht] at hf
  change (fun i => (Fin.append (fun j => (c j).val) u i).val) ∈ T ↔ _ at hf
  rw [hrow, hrow] at hf
  have hcd : values c = values d := by
    funext i
    exact (gammaCodeCharacterTwist_value C_base χ (c i)).symm
  rw [← hRA]
  change (rawTuple c, (fun i => (u i).val)) ∈ R.carrier ↔
    (rawTuple c, (fun i => (rvOriginalGroundCharacterTwistZero C_base χ (u i)).val)) ∈ R.carrier
  exact hf.trans (R.invariant c d hcd _).symm

private theorem gammaGroundDefinableRVValues_S0_eq_bot :
    gammaGroundDefinableRVValues S0_base = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro γ ⟨c, hc, rfl⟩
  by_contra hne
  let _ : CharZero (RVResidueField 𝕌) := rvResidueField_charZero ambient.G.model00
  let twoUnit : (RVResidueField 𝕌)ˣ := Units.mk0 (2 : RVResidueField 𝕌) (by norm_num)
  have htwo_ne : twoUnit ≠ 1 := by
    intro h
    have hv := congrArg Units.val h
    norm_num [twoUnit] at hv
  have hind : ∀ a : Fin 1 → ℤ, monomial (fun _ : Fin 1 => vrv c) a = 1 → a = 0 := by
    intro a ha
    have h1 : vrv c ^ a 0 = 1 := by simpa [monomial] using ha
    funext i; fin_cases i
    exact (gamma_zpow_eq_one_iff.mp h1).resolve_right hne
  obtain ⟨χ₀, hχ₀⟩ := exists_residue_character (fun _ : Fin 1 => vrv c) hind (fun _ => twoUnit)
  let χ : (GammaU ⧸ gammaGroundDefinableRVValues C_base) →* (RVResidueField 𝕌)ˣ :=
    QuotientGroup.lift (gammaGroundDefinableRVValues C_base) χ₀ (by
      intro x hx
      rw [gammaGroundDefinableRVValues_C_eq_bot, Subgroup.mem_bot] at hx
      change χ₀ x = 1
      rw [hx, map_one])
  have hinv := rvCharacterTwist_S0_by_C χ {z : Fin 1 → 𝕌 | z 0 = c.val.val} hc
    (fun _ => (c : CanonicalRV.RVSort 𝕌))
  have hmem : (fun _ : Fin 1 => (c : CanonicalRV.RVSort 𝕌).val) ∈ {z : Fin 1 → 𝕌 | z 0 = c.val.val} := rfl
  have htw : (rvOriginalGroundCharacterTwistZero C_base χ (c : CanonicalRV.RVSort 𝕌)).val = c.val.val :=
    hinv.mp hmem
  have htw_u : rvOriginalGroundCharacterTwist C_base χ c = c := by
    apply Units.ext
    apply Subtype.ext
    rw [← rvOriginalGroundCharacterTwistZero_coe]
    exact htw
  change residueUnitToRV (χ (QuotientGroup.mk (vrv c))) * c = c at htw_u
  have h1 : residueUnitToRV (χ (QuotientGroup.mk (vrv c))) = 1 :=
    mul_right_cancel (htw_u.trans (one_mul c).symm)
  have h2 : χ (QuotientGroup.mk (vrv c)) = 1 := residueUnitToRV_injective (h1.trans (map_one _).symm)
  have h3 : χ₀ (vrv c) = 1 := h2
  exact htwo_ne ((hχ₀ 0).symm.trans h3)

private theorem residueParameterField_ambient_definable_CC
    (a : SpecialTransformations.Section4.ResiduePurity.residueParameterField ambient.G.real) :
    DefinableClosureAt (Remark815.CC ambient) .rv
      (SpecialTransformations.Section4.ResiduePurity.residueRaw a.val) := by
  by_cases ha0 : a.val = 0
  · change DefinableClosureAt (Remark815.CC ambient) .rv
      ((SpecialTransformations.Section4.ResiduePurity.residueRV a.val).val)
    rw [ha0, SpecialTransformations.Section4.ResiduePurity.residueRV_zero, RVOperations.zero_val]
    exact definableClosureAt_function_symbol (Remark815.CC ambient) Fn.rvZero Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0)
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
      apply ratVal_injective
      exact (ratVal_zero.trans hgam).symm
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
    have heq : SpecialTransformations.Section4.ResiduePurity.residueRaw a.val =
        (CanonicalRV.encodedRv (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c)).val := by
      change (SpecialTransformations.Section4.ResiduePurity.residueRV a.val).val = _
      rw [← hxc, DiamondIntegral.Section5.PuiseuxOriginal.ambientPuiseux_rv_val ambient.e f, hrvf]
      exact (DiamondIntegral.Section5.PuiseuxOriginal.ambientPuiseux_rv_val ambient.e
        (DiamondIntegral.Section5.puiseuxConstant c)).symm
    rw [heq]
    have hrv_fn : (CanonicalRV.encodedRv
        (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c)).val =
        Structure.funMap (L := LRV) Fn.rvMap
          ![(DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c).val] := rfl
    rw [hrv_fn]
    exact definableClosureAt_function_symbol (Remark815.CC ambient) Fn.rvMap
      ![(DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c).val]
      (by intro i; fin_cases i; exact (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c).property)
      (by
        intro i; fin_cases i
        exact definableClosureAt_of_mem (Remark815.CC_complex ambient c)
          ((DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e c).property))

/-- **Key Lemma (residue definability over `ℂ`).** Any subset of the residue torus `(𝕂^×)^m`
definable over `𝕊₀ = ℂ ∪ ℚ` is already definable over `ℂ`. -/
private theorem residueTorus_definable_C_base {m : ℕ}
    (Z : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) m))
    (hZ : Z.carrier ⊆ residueTorus m) :
    GammaGroundDefinable ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m) Z.carrier := by
  have hS0 : DefinableOverBase S0_base (fun _ => .rv) (rvUnitValues '' Z.carrier) :=
    (gammaGroundRVUnit_definable_iff Z.carrier).mp Z.definable
  have hPui : DefinableOverBase (DiamondIntegral.Section8.PuiseuxValues.base ambient)
      (fun _ => .rv) (rvUnitValues '' Z.carrier) :=
    definable_puiseuxBase_of_S0 _ _ hS0
  have hraw : (ambient.G.real : Set 𝕌).Definable LRV (rvUnitValues '' Z.carrier) :=
    definableOverBase_emptyGamma_raw hPui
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
    ⟨A_car, by change (ambient.G.real : Set 𝕌).Definable LRV ((rawRVSpace m).preimage A_car); rw [hpre]; exact hraw⟩
  let E := SpecialTransformations.Section4.ResiduePurity.residueParameterField ambient.G.real
  let s : Fin m → CanonicalRV.RVSort 𝕌 := fun _ => 1
  have hs (i : Fin m) : s i ∈
      SpecialTransformations.Section4.ResiduePurity.extendedCoefficients ambient.G.real E := by
    apply SpecialTransformations.Section4.ResiduePurity.extendedCoefficients_base ambient.G.real E
    change (1 : CanonicalRV.RVSort 𝕌).val ∈ ambient.G.real
    rw [RVOperations.one_val]
    exact SubstructureRVGroup.rvOne_mem ambient.G.real
  let A' : DefSet (rawRVSpace (M := 𝕌) m)
      (SpecialTransformations.Section4.ResiduePurity.residueExtendedBase ambient.G.real E) :=
    A.extend Set.subset_union_left
  have hD := SpecialTransformations.Section4.ResiduePurity.normalizedResidueSet_definable
    ambient.hc ambient.G.real E le_rfl A' s hs
  have hIm := SpecialTransformations.Section4.ResiduePurity.residueFieldImage_definable_of_definable_names
    ambient.hc E (Remark815.CC ambient) residueParameterField_ambient_definable_CC _ hD
  have hIm_eq : SpecialTransformations.Section4.ResiduePurity.residueFieldImage
      (SpecialTransformations.Section4.ResiduePurity.normalizedResidueSet A' s) =
      rvUnitValues '' Z.carrier := by
    ext z
    constructor
    · rintro ⟨a, ⟨ha, -⟩, rfl⟩
      obtain ⟨x, hx, hxa⟩ := ha
      refine ⟨x, hx, ?_⟩
      funext i
      have hi := congrFun hxa i
      change (x i : CanonicalRV.RVSort 𝕌) = (1 : CanonicalRV.RVSort 𝕌) *
        SpecialTransformations.Section4.ResiduePurity.residueRV (a i) at hi
      rw [one_mul] at hi
      exact congrArg Subtype.val hi
    · rintro ⟨x, hx, rfl⟩
      have hinK : ∀ i : Fin m, ValuedModelMap.inK (x i : CanonicalRV.RVSort 𝕌) := by
        intro i
        rw [RVOperations.inK_iff]
        right
        have hv1 : vrv (x i) = 1 := hZ hx i
        have hv2 : Values.vrv (x i : CanonicalRV.RVSort 𝕌) = Values.vrv (1 : CanonicalRV.RVSort 𝕌) :=
          congrArg Subtype.val (hv1.trans (map_one vrv).symm)
        have habs := SpecialTransformations.Section4.ResiduePurity.absolute_eq_of_vrv_eq hv2
        rw [map_one] at habs
        exact habs
      let a : Fin m → SpecialTransformations.Section4.ResiduePurity.ModelResidue 𝕌 :=
        fun i => SpecialTransformations.Section4.ResiduePurity.residuePart (x i : CanonicalRV.RVSort 𝕌)
      have ha_eq : ∀ i, SpecialTransformations.Section4.ResiduePurity.residueRV (a i) =
          (x i : CanonicalRV.RVSort 𝕌) := fun i =>
        SpecialTransformations.Section4.ResiduePurity.residueRV_part (hinK i)
      refine ⟨a, ⟨⟨x, hx, funext fun i => by change (x i : CanonicalRV.RVSort 𝕌) = 1 * _; rw [one_mul, ha_eq i]⟩,
        fun i h1 => (one_ne_zero h1).elim⟩, ?_⟩
      funext i
      change (SpecialTransformations.Section4.ResiduePurity.residueRV (a i)).val = (x i : CanonicalRV.RVSort 𝕌).val
      rw [ha_eq i]
  rw [hIm_eq] at hIm
  exact (gammaGroundRVUnit_definable_iff Z.carrier).mpr
    ⟨0, Fin.elim0, fun i => i.elim0, (GammaParameters.with_zero_iff _ _ _ _).mpr hIm⟩

private theorem vrv_eq_one_exists_residueUnit (u : RVU) (hu : vrv u = 1) :
    ∃ r : (RVResidueField 𝕌)ˣ, residueUnitToRV r = u := by
  have hinK : ValuedModelMap.inK (u : CanonicalRV.RVSort 𝕌) := by
    rw [RVOperations.inK_iff]
    right
    have hv2 : Values.vrv (u : CanonicalRV.RVSort 𝕌) = Values.vrv (1 : CanonicalRV.RVSort 𝕌) :=
      congrArg Subtype.val (hu.trans (map_one vrv).symm)
    have habs := SpecialTransformations.Section4.ResiduePurity.absolute_eq_of_vrv_eq hv2
    rwa [map_one] at habs
  let a : SpecialTransformations.Section4.ResiduePurity.ModelResidue 𝕌 :=
    SpecialTransformations.Section4.ResiduePurity.residuePart (u : CanonicalRV.RVSort 𝕌)
  have ha_eq : SpecialTransformations.Section4.ResiduePurity.residueRV a = (u : CanonicalRV.RVSort 𝕌) :=
    SpecialTransformations.Section4.ResiduePurity.residueRV_part hinK
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, SpecialTransformations.Section4.ResiduePurity.residueRV_zero] at ha_eq
    exact u.ne_zero ha_eq.symm
  refine ⟨Units.mk0 a ha0, Units.ext ?_⟩
  exact ha_eq

private theorem rvUnitSet_character_invariant {B : Base (M := 𝕌)} {m : ℕ}
    (χ : (GammaU ⧸ gammaGroundDefinableRVValues B) →* (RVResidueField 𝕌)ˣ)
    (A : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) m)) (w : Fin m → RVU) :
    w ∈ A.carrier ↔ (fun i => rvOriginalGroundCharacterTwist B χ (w i)) ∈ A.carrier := by
  have h := rvCharacterTwist_definableOverBase B χ ambient.hc (rvUnitValues '' A.carrier)
    ((gammaGroundRVUnit_definable_iff A.carrier).mp A.definable)
    (fun i => (w i : CanonicalRV.RVSort 𝕌))
  have h1 : (fun i => ((w i : CanonicalRV.RVSort 𝕌)).val) = rvUnitValues w := rfl
  have h2 : (fun i => (rvOriginalGroundCharacterTwistZero B χ (w i : CanonicalRV.RVSort 𝕌)).val) =
      rvUnitValues (fun i => rvOriginalGroundCharacterTwist B χ (w i)) := by
    funext i
    rw [rvOriginalGroundCharacterTwistZero_coe]
    rfl
  rw [h1, h2] at h
  simpa only [Set.mem_image, rvUnitValues_injective.eq_iff, exists_eq_right] using h

private theorem s0_nontrivialDefinableGamma :
    DiamondIntegral.Section2.NontrivialDefinableGamma S0_base :=
  DiamondIntegral.Section2.nontrivialDefinableGamma_of_names S0_base (ratVal 0) (ratVal 1)
    ⟨0, rfl⟩ ⟨1, rfl⟩ (fun h => zero_ne_one (ratVal_injective h))

private theorem s0_small_real : Cardinal.mk S0_base.real < ambient.G.κ :=
  (Cardinal.mk_le_mk_of_subset (Remark815.CC_sub_real ambient)).trans_lt ambient.G.small_real

private theorem s0_small_gamma : Cardinal.mk S0_base.gamma < ambient.G.κ := by
  have h1 : Cardinal.mk (Set.range ratVal) ≤ Cardinal.mk ℚ := Cardinal.mk_range_le
  have h2 : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  exact (h1.trans h2).trans_lt ambient.G.uncountable

private theorem c_small_real : Cardinal.mk C_base.real < ambient.G.κ := s0_small_real

private theorem angular_basisEquiv_eq {K : ℕ} {A : Set (Fin K → RVU)}
    (E : RVAngularCell A) (split : DiamondIntegral.Section2.ZeroFaceChart (Set.range E.active))
    (x : Fin K → RVU) :
    basisEquiv (E.basis.reindex (finSumFinEquiv.trans split.coordinates).symm) x =
      E.coordinateEquiv split x := by
  apply Prod.ext
  · funext i
    simp only [basisEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Module.Basis.reindex_apply,
      Equiv.symm_symm, Equiv.trans_apply, finSumFinEquiv_apply_left]
    rfl
  · funext j
    simp only [basisEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Module.Basis.reindex_apply,
      Equiv.symm_symm, Equiv.trans_apply, finSumFinEquiv_apply_right]
    rfl

private theorem flatten_pieces {B : Base (M := 𝕌)} {K M : ℕ}
    {PropD : ∀ {k : ℕ}, Set (Fin k → GammaU) → Prop}
    (Y : Fin M → Set (Fin K → RVU)) (X : Set (Fin K → RVU))
    (hYdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hYcov : (⋃ i, Y i) = X)
    (hpiece : ∀ i : Fin M, ∃ (L : ℕ) (P : Fin L → HomogeneousPiece B K),
      (∀ l, PropD (P l).D) ∧
      (∀ a b, a ≠ b → Disjoint (P a).carrier.carrier (P b).carrier.carrier) ∧
      (⋃ l, (P l).carrier.carrier) = Y i) :
    ∃ (N : ℕ) (P : Fin N → HomogeneousPiece B K),
      (∀ j, PropD (P j).D) ∧
      (∀ i j, i ≠ j → Disjoint (P i).carrier.carrier (P j).carrier.carrier) ∧
      (⋃ j, (P j).carrier.carrier) = X := by
  choose L P hPD hPdis hPcov using hpiece
  let J := (i : Fin M) × Fin (L i)
  let _ : Fintype J := Fintype.ofFinite J
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => P (e j).1 (e j).2, ?_, ?_, ?_⟩
  · intro j
    exact hPD (e j).1 (e j).2
  · intro a b hab
    have hne : e a ≠ e b := fun h => hab (e.injective h)
    by_cases h1 : (e a).1 = (e b).1
    · cases ea : e a with
      | mk i l₁ =>
        cases eb : e b with
        | mk i' l₂ =>
          rw [ea, eb] at h1 hne
          dsimp only at h1
          subst h1
          have hl : l₁ ≠ l₂ := fun hl => hne (by subst hl; rfl)
          dsimp only
          rw [ea, eb]
          exact hPdis i l₁ l₂ hl
    · have hsubA : (P (e a).1 (e a).2).carrier.carrier ⊆ Y (e a).1 := by
        rw [← hPcov (e a).1]
        exact Set.subset_iUnion (fun l => (P (e a).1 l).carrier.carrier) (e a).2
      have hsubB : (P (e b).1 (e b).2).carrier.carrier ⊆ Y (e b).1 := by
        rw [← hPcov (e b).1]
        exact Set.subset_iUnion (fun l => (P (e b).1 l).carrier.carrier) (e b).2
      exact (hYdis (e a).1 (e b).1 h1).mono hsubA hsubB
  · ext x
    rw [← hYcov]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨(e j).1, ?_⟩
      rw [← hPcov (e j).1]
      exact Set.mem_iUnion.mpr ⟨(e j).2, hj⟩
    · rintro ⟨i, hi⟩
      rw [← hPcov i, Set.mem_iUnion] at hi
      obtain ⟨l, hl⟩ := hi
      obtain ⟨j, hj⟩ := e.surjective ⟨i, l⟩
      refine ⟨j, ?_⟩
      rw [hj]
      exact hl

private theorem decompose_monomial_piece_rational {K : ℕ}
    {X : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) K)}
    (piece : DiamondIntegral.Section5.GroundMonomialPiece X) :
    ∃ (L : ℕ) (P : Fin L → HomogeneousPiece S0_base K),
      (∀ l, IsRelOpenRatPolyhedron (P l).D) ∧
      (∀ a b, a ≠ b → Disjoint (P a).carrier.carrier (P b).carrier.carrier) ∧
      (⋃ l, (P l).carrier.carrier) = piece.source.carrier := by
  let m := piece.split.zeroArity
  let k := piece.split.freeArity
  let b₀ : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin K → ℤ) :=
    piece.cell.basis.reindex (finSumFinEquiv.trans piece.split.coordinates).symm
  have hb₀ : ∀ x, basisEquiv b₀ x = piece.cell.coordinateEquiv piece.split x :=
    angular_basisEquiv_eq piece.cell piece.split
  have hsrc : piece.source.carrier =
      {x | basisEquiv b₀ x ∈ piece.residue.carrier ×ˢ sharp piece.gamma.carrier} := by
    ext x
    have h1 : basisEquiv b₀ x ∈ basisEquiv b₀ '' piece.source.carrier ↔ x ∈ piece.source.carrier :=
      ⟨fun ⟨y, hy, hxy⟩ => (basisEquiv b₀).injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [← h1]
    have himg : basisEquiv b₀ '' piece.source.carrier =
        piece.residue.carrier ×ˢ sharp piece.gamma.carrier := by
      have he : (basisEquiv b₀ : (Fin K → RVU) → _) = piece.cell.coordinateEquiv piece.split :=
        funext hb₀
      rw [he]
      exact piece.coordinate_image
    rw [himg]
    rfl
  have hβrat : ∀ i : Fin m, ∃ q : ℚ, piece.beta i = ratVal q := by
    intro i
    have hpui : GammaDefinableClosureAtBase (DiamondIntegral.Section8.PuiseuxValues.base ambient)
        (piece.beta i) := by
      have h := definable_puiseuxBase_of_S0 _ _ (piece.beta_definable i)
      exact h
    exact DiamondIntegral.Section8.PuiseuxValues.definable_point_rational ambient hpui
  choose qβ hqβ using hβrat
  let KR : Submodule ℤ (Fin m → ℤ) :=
    { carrier := {a | monomial piece.beta a = 1}
      add_mem' := fun {a b} ha hb => by
        change monomial piece.beta (a + b) = 1
        rw [monomial_add, ha, hb, mul_one]
      zero_mem' := monomial_zero piece.beta
      smul_mem' := fun c {a} ha => by
        change monomial piece.beta (c • a) = 1
        rw [monomial_smul, ha, one_zpow] }
  have hKRsat : ∀ (c : ℤ) (v : Fin m → ℤ), c ≠ 0 → c • v ∈ KR → v ∈ KR := by
    intro c v hc hcv
    have h1 : monomial piece.beta v ^ c = 1 := by rw [← monomial_smul]; exact hcv
    exact (gamma_zpow_eq_one_iff.mp h1).resolve_left hc
  obtain ⟨m₁, m₂, bR, hbK, hbRep⟩ := exists_saturated_basis_extension KR hKRsat
  let δ : Fin m₂ → GammaU := fun j => monomial piece.beta (bR (.inr j))
  let qδ : Fin m₂ → ℚ := fun j => ∑ l : Fin m, (bR (.inr j) l : ℚ) * qβ l
  have hδrat : ∀ j : Fin m₂, δ j = ratVal (qδ j) := by
    intro j
    apply DiamondIntegral.Section8.GammaCells.ι_injective
    rw [DiamondIntegral.Section8.GammaCells.ι_qpow]
    change DiamondIntegral.Section8.GammaCells.ι (∏ l : Fin m, piece.beta l ^ bR (.inr j) l) = _
    rw [DiamondIntegral.Section8.GammaCells.ι_prod, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hqβ l, DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
      mul_smul, Int.cast_smul_eq_zsmul]
  have hδind : ∀ c : Fin m₂ → ℤ, monomial δ c = 1 → c = 0 := by
    intro c hc
    have hmem : (∑ j : Fin m₂, c j • bR (.inr j)) ∈ KR := by
      change monomial piece.beta (∑ j : Fin m₂, c j • bR (.inr j)) = 1
      rw [monomial_linearComb]
      exact hc
    funext j
    have h0 := hbRep _ hmem j
    rw [map_sum] at h0
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, LinearEquiv.map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h0
    simpa using h0
  have hRval : ∀ w ∈ piece.residue.carrier, rvUnitTupleValues w = piece.beta := by
    intro w hw
    have hmem : rvUnitTupleValues w ∈ ({piece.beta} : Set (Fin m → GammaU)) := by
      rw [← piece.residue_values]
      exact ⟨w, hw, rfl⟩
    exact Set.mem_singleton_iff.mp hmem
  let Rimg : GammaGroundDefSet ambient.hc S0_base
      ((rawRVUnitSpace (M := 𝕌) m₁).prod (rawRVUnitSpace (M := 𝕌) m₂)) :=
    ⟨basisEquiv bR '' piece.residue.carrier,
      (piece.residue.definable.image (basisGlobalMap bR S0_base.real)).congr fun zu => Iff.rfl⟩
  let Z₀_S0 : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) m₁) :=
    ⟨Prod.fst '' Rimg.carrier,
      (Rimg.definable.image (universalProductFst (rawRVUnitSpace m₁) (rawRVUnitSpace m₂) S0_base.real)).congr
        fun z => Iff.rfl⟩
  have hZ₀ne : Z₀_S0.carrier.Nonempty := (piece.residue_nonempty.image _).image _
  have hZ₀sub : Z₀_S0.carrier ⊆ residueTorus m₁ := by
    rintro z ⟨⟨z', u'⟩, ⟨w, hw, hwz⟩, rfl⟩ i
    have hz' : z' = (basisEquiv bR w).1 := (congrArg Prod.fst hwz).symm
    rw [hz']
    change vrv (monomial w (bR (.inl i))) = 1
    rw [monomial_map]
    change monomial (rvUnitTupleValues w) (bR (.inl i)) = 1
    rw [hRval w hw]
    exact hbK i
  let Z₀ : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m₁) :=
    ⟨Z₀_S0.carrier, residueTorus_definable_C_base Z₀_S0 hZ₀sub⟩
  have hRprod : basisEquiv bR '' piece.residue.carrier = Z₀.carrier ×ˢ sharp {δ} := by
    ext ⟨z, u⟩
    constructor
    · rintro ⟨w, hw, hwu⟩
      refine ⟨⟨(z, u), ⟨w, hw, hwu⟩, rfl⟩, ?_⟩
      change rvUnitTupleValues u = δ
      have hu : u = (basisEquiv bR w).2 := (congrArg Prod.snd hwu).symm
      rw [hu]
      funext j
      change vrv (monomial w (bR (.inr j))) = monomial piece.beta (bR (.inr j))
      rw [monomial_map]
      change monomial (rvUnitTupleValues w) (bR (.inr j)) = _
      rw [hRval w hw]
    · rintro ⟨⟨⟨z', u'⟩, ⟨w, hw, hwu'⟩, rfl⟩, huδ⟩
      change rvUnitTupleValues u = δ at huδ
      have hz' : (basisEquiv bR w).1 = z' := congrArg Prod.fst hwu'
      have hu' : (basisEquiv bR w).2 = u' := congrArg Prod.snd hwu'
      have hu'δ : rvUnitTupleValues u' = δ := by
        rw [← hu']
        funext j
        change vrv (monomial w (bR (.inr j))) = monomial piece.beta (bR (.inr j))
        rw [monomial_map]
        change monomial (rvUnitTupleValues w) (bR (.inr j)) = _
        rw [hRval w hw]
      have hratio : ∀ j : Fin m₂, ∃ r : (RVResidueField 𝕌)ˣ, residueUnitToRV r = u j * (u' j)⁻¹ := by
        intro j
        apply vrv_eq_one_exists_residueUnit
        rw [map_mul, map_inv]
        change rvUnitTupleValues u j * (rvUnitTupleValues u' j)⁻¹ = 1
        rw [huδ, hu'δ, mul_inv_cancel]
      choose r hr using hratio
      obtain ⟨χ₀, hχ₀⟩ := exists_residue_character δ hδind r
      let χ : (GammaU ⧸ gammaGroundDefinableRVValues S0_base) →* (RVResidueField 𝕌)ˣ :=
        QuotientGroup.lift (gammaGroundDefinableRVValues S0_base) χ₀ (by
          intro x hx
          rw [gammaGroundDefinableRVValues_S0_eq_bot, Subgroup.mem_bot] at hx
          change χ₀ x = 1
          rw [hx, map_one])
      let w2 : Fin m → RVU := fun l => rvOriginalGroundCharacterTwist S0_base χ (w l)
      have hw2 : w2 ∈ piece.residue.carrier := (rvUnitSet_character_invariant χ piece.residue w).mp hw
      refine ⟨w2, hw2, ?_⟩
      apply Prod.ext
      · funext i
        change monomial w2 (bR (.inl i)) = z' i
        have hmap := monomial_map (rvOriginalGroundCharacterTwist S0_base χ).toMonoidHom w (bR (.inl i))
        change rvOriginalGroundCharacterTwist S0_base χ ((basisEquiv bR w).1 i) =
          monomial w2 (bR (.inl i)) at hmap
        rw [← hmap, hz']
        have hv1 : vrv (z' i) = 1 := hZ₀sub ⟨(z', u'), ⟨w, hw, hwu'⟩, rfl⟩ i
        change residueUnitToRV (χ (QuotientGroup.mk (vrv (z' i)))) * z' i = z' i
        rw [hv1]
        change residueUnitToRV (χ₀ 1) * z' i = z' i
        rw [map_one, map_one, one_mul]
      · funext j
        change monomial w2 (bR (.inr j)) = u j
        have hmap := monomial_map (rvOriginalGroundCharacterTwist S0_base χ).toMonoidHom w (bR (.inr j))
        change rvOriginalGroundCharacterTwist S0_base χ ((basisEquiv bR w).2 j) =
          monomial w2 (bR (.inr j)) at hmap
        rw [← hmap, hu']
        change residueUnitToRV (χ (QuotientGroup.mk (vrv (u' j)))) * u' j = u j
        have hvj : vrv (u' j) = δ j := congrFun hu'δ j
        rw [hvj]
        change residueUnitToRV (χ₀ (δ j)) * u' j = u j
        rw [hχ₀ j, hr j, inv_mul_cancel_right]
  obtain ⟨L, G, hGpoly, hGdis, hGcov⟩ :=
    halfspaceBoolean_polyhedron_partition (gammaGround_halfspaceBoolean_S0 piece.gamma.definable)
  let D₁ : Fin L → Set (Fin (m₂ + k) → GammaU) := fun l =>
    {s | (fun j => s (Fin.castAdd k j)) = δ ∧ (fun j => s (Fin.natAdd m₂ j)) ∈ G l}
  have hD₁poly : ∀ l : Fin L, IsRelOpenRatPolyhedron (D₁ l) := by
    intro l
    obtain ⟨⟨t₀, ht₀⟩, E, I, hGeq⟩ := hGpoly l
    refine ⟨⟨Fin.append δ t₀, ?_, ?_⟩, ?_⟩
    · funext j; exact Fin.append_left δ t₀ j
    · simpa only [Fin.append_right] using ht₀
    let liftR : (Fin k → ℤ) → (Fin (m₂ + k) → ℤ) := fun a => Fin.append 0 a
    have hliftR (s : Fin (m₂ + k) → GammaU) (a : Fin k → ℤ) :
        monomial s (liftR a) = monomial (fun j => s (Fin.natAdd m₂ j)) a := by
      simp only [monomial, liftR, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
        Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
    let Eδ : Finset ((Fin (m₂ + k) → ℤ) × ℚ) :=
      Finset.univ.image (fun j : Fin m₂ => (Pi.single (Fin.castAdd k j) (1 : ℤ), qδ j))
    let EG : Finset ((Fin (m₂ + k) → ℤ) × ℚ) := E.image (fun aq => (liftR aq.1, aq.2))
    let IG : Finset ((Fin (m₂ + k) → ℤ) × ℚ) := I.image (fun cq => (liftR cq.1, cq.2))
    refine ⟨Eδ ∪ EG, IG, ?_⟩
    ext s
    simp only [D₁, hGeq, Set.mem_ofPred_eq, Finset.mem_union, Eδ, EG, IG, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hsδ, hsE, hsI⟩
      refine ⟨?_, ?_⟩
      · rintro a (⟨j, rfl⟩ | ⟨b, hb, rfl⟩)
        · rw [monomial_single, ← hδrat j]
          exact congrFun hsδ j
        · rw [hliftR]
          exact hsE b hb
      · intro b hb
        rw [hliftR]
        exact hsI b hb
    · rintro ⟨hE', hI'⟩
      refine ⟨funext fun j => ?_, fun a ha => ?_, fun c hc => ?_⟩
      · have h := hE' _ (Or.inl ⟨j, rfl⟩)
        rw [monomial_single, ← hδrat j] at h
        exact h
      · have h := hE' _ (Or.inr ⟨a, ha, rfl⟩)
        rwa [hliftR] at h
      · have h := hI' c hc
        rwa [hliftR] at h
  let b₁ : Module.Basis (Fin m₁ ⊕ Fin (m₂ + k)) ℤ (Fin K → ℤ) := composeBasisLeft b₀ bR
  choose P hPpoly hPcar using fun l : Fin L =>
    reduceToSpanning_polyhedron b₁ Z₀ hZ₀ne hZ₀sub (hD₁poly l)
  have hPmem : ∀ (l : Fin L) (x : Fin K → RVU),
      x ∈ (P l).carrier.carrier ↔
        (basisEquiv b₀ x).1 ∈ piece.residue.carrier ∧ rvUnitTupleValues (basisEquiv b₀ x).2 ∈ G l := by
    intro l x
    rw [hPcar l]
    change basisEquiv b₁ x ∈ Z₀.carrier ×ˢ sharp (D₁ l) ↔ _
    rw [basisEquiv_composeBasisLeft]
    change ((basisEquiv bR (basisEquiv b₀ x).1).1 ∈ Z₀.carrier ∧
        rvUnitTupleValues (Fin.append (basisEquiv bR (basisEquiv b₀ x).1).2 (basisEquiv b₀ x).2) ∈ D₁ l) ↔ _
    have hD1 : (rvUnitTupleValues (Fin.append (basisEquiv bR (basisEquiv b₀ x).1).2 (basisEquiv b₀ x).2) ∈ D₁ l) ↔
        rvUnitTupleValues (basisEquiv bR (basisEquiv b₀ x).1).2 = δ ∧
          rvUnitTupleValues (basisEquiv b₀ x).2 ∈ G l := by
      change ((fun j => vrv (Fin.append _ _ (Fin.castAdd k j))) = δ ∧
          (fun j => vrv (Fin.append _ _ (Fin.natAdd m₂ j))) ∈ G l) ↔ _
      simp only [Fin.append_left, Fin.append_right]
      rfl
    rw [hD1, ← and_assoc]
    refine and_congr ?_ Iff.rfl
    have hprod : ((basisEquiv bR (basisEquiv b₀ x).1).1 ∈ Z₀.carrier ∧
        rvUnitTupleValues (basisEquiv bR (basisEquiv b₀ x).1).2 = δ) ↔
        basisEquiv bR (basisEquiv b₀ x).1 ∈ Z₀.carrier ×ˢ sharp {δ} := Iff.rfl
    rw [hprod, ← hRprod]
    exact ⟨fun ⟨y, hy, hye⟩ => (basisEquiv bR).injective hye ▸ hy, fun hx => ⟨_, hx, rfl⟩⟩
  refine ⟨L, P, hPpoly, ?_, ?_⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    rw [hPmem a] at hxa
    rw [hPmem b] at hxb
    exact Set.disjoint_left.mp (hGdis a b hab) hxa.2 hxb.2
  · ext x
    rw [hsrc, Set.mem_iUnion]
    change (∃ l, x ∈ (P l).carrier.carrier) ↔
      (basisEquiv b₀ x).1 ∈ piece.residue.carrier ∧ rvUnitTupleValues (basisEquiv b₀ x).2 ∈ piece.gamma.carrier
    simp_rw [hPmem]
    rw [← hGcov, Set.mem_iUnion]
    constructor
    · rintro ⟨l, h1, h2⟩; exact ⟨h1, l, h2⟩
    · rintro ⟨h1, l, h2⟩; exact ⟨l, h1, h2⟩

private theorem decompose_angular_piece_C {K : ℕ}
    (Y : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) K))
    (E : RVAngularCell Y.carrier) :
    ∃ (L : ℕ) (P : Fin L → HomogeneousPiece C_base K),
      (∀ l, IsRelOpenRatCone (P l).D) ∧
      (∀ a b, a ≠ b → Disjoint (P a).carrier.carrier (P b).carrier.carrier) ∧
      (⋃ l, (P l).carrier.carrier) = Y.carrier := by
  let split := DiamondIntegral.Section2.zeroFaceChart (Set.range E.active)
  let m := split.zeroArity
  let k := split.freeArity
  let b₀ : Module.Basis (Fin m ⊕ Fin k) ℤ (Fin K → ℤ) :=
    E.basis.reindex (finSumFinEquiv.trans split.coordinates).symm
  have hb₀ : ∀ x, basisEquiv b₀ x = E.coordinateEquiv split x := angular_basisEquiv_eq E split
  let T := gammaGroundRVAngularMixedDomain Y E split
  let A := gammaGroundRVAngularResidueDomain Y E split
  have hAfin : (rvUnitTupleValues '' A.carrier).Finite :=
    gammaGroundRVAngularResidueDomain_finite_values Y E split
  have hAsub : A.carrier ⊆ residueTorus m := by
    let AG := DiamondIntegral.Section5.groundRVValueImage A
    have hAGcar : AG.carrier = rvUnitTupleValues '' A.carrier :=
      DiamondIntegral.Section5.groundRVValueImage_carrier A
    have hhb := gammaGround_halfspaceBoolean_C AG.definable
    rw [hAGcar] at hhb
    intro z hz i
    exact finite_gamma_C_subset_one hAfin hhb (rvUnitTupleValues z) ⟨z, hz, rfl⟩ i
  have hTsub : ∀ r γ, (r, γ) ∈ T.carrier → r ∈ A.carrier :=
    fun r γ h => ⟨⟨(r, γ), h⟩, rfl⟩
  have hT_iff : ∀ x : Fin K → RVU,
      ((basisEquiv b₀ x).1, rvUnitTupleValues (basisEquiv b₀ x).2) ∈ T.carrier ↔ x ∈ Y.carrier := by
    intro x
    rw [hb₀ x]
    have hh := Set.ext_iff.mp (gammaGroundRVAngularMixedDomain_full_preimage Y E split)
      (E.coordinateEquiv split x)
    change (((E.coordinateEquiv split x).1, rvUnitTupleValues (E.coordinateEquiv split x).2) ∈ T.carrier) ↔ _ at hh
    rw [gammaGroundRVAngularCoordinateMap_image] at hh
    exact hh.trans ⟨fun ⟨y, hy, he⟩ => (E.coordinateEquiv split).injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  let T_S0 : GammaGroundDefSet ambient.hc S0_base
      ((rawRVUnitSpace (M := 𝕌) m).prod ((volumeGammaSpace ambient.hc).power (Fin k))) :=
    ⟨T.carrier, gammaGroundDefinable_mono_gamma (B₁ := C_base) (B₂ := S0_base) rfl
      (Set.empty_subset _) T.definable⟩
  let A_S0 : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) m) :=
    ⟨A.carrier, gammaGroundDefinable_mono_gamma (B₁ := C_base) (B₂ := S0_base) rfl
      (Set.empty_subset _) A.definable⟩
  obtain ⟨N₁, R, G_S0, _, hRdis, hTcov⟩ :=
    gammaGroundRVUnitMixed_definable_products ambient.G.uncountable.le ambient.G.saturated
      ambient.G.model00 s0_small_real s0_small_gamma s0_nontrivialDefinableGamma
      T_S0 A_S0 hAfin hTsub
  let W_S0 : Fin N₁ → GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) m) :=
    fun j => (R j).inter A_S0
  have hWsub : ∀ j, (W_S0 j).carrier ⊆ residueTorus m :=
    fun j z hz => hAsub hz.2
  let W : Fin N₁ → GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m) :=
    fun j => ⟨(W_S0 j).carrier, residueTorus_definable_C_base (W_S0 j) (hWsub j)⟩
  let J₁ := {j : Fin N₁ // (W j).carrier.Nonempty}
  let _ : Fintype J₁ := Fintype.ofFinite J₁
  let e₁ : Fin (Fintype.card J₁) ≃ J₁ := (Fintype.equivFin J₁).symm
  let Y₁ : Fin (Fintype.card J₁) → Set (Fin K → RVU) := fun i =>
    {x | (basisEquiv b₀ x).1 ∈ (W (e₁ i).val).carrier ∧
      rvUnitTupleValues (basisEquiv b₀ x).2 ∈ (G_S0 (e₁ i).val).carrier}
  have hY₁dis : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Y₁ i₁) (Y₁ i₂) := by
    intro i₁ i₂ hne
    apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    have hne' : (e₁ i₁).val ≠ (e₁ i₂).val := fun h => hne (e₁.injective (Subtype.ext h))
    exact Set.disjoint_left.mp (hRdis _ _ hne') hx₁.1.1 hx₂.1.1
  have hY₁cov : (⋃ i, Y₁ i) = Y.carrier := by
    ext x
    rw [← hT_iff x, Set.mem_iUnion]
    change (∃ i, (basisEquiv b₀ x).1 ∈ (W (e₁ i).val).carrier ∧
        rvUnitTupleValues (basisEquiv b₀ x).2 ∈ (G_S0 (e₁ i).val).carrier) ↔
      ((basisEquiv b₀ x).1, rvUnitTupleValues (basisEquiv b₀ x).2) ∈ T.carrier
    constructor
    · rintro ⟨i, hW, hG⟩
      exact (hTcov _ _).mpr ⟨(e₁ i).val, hW.1, hG⟩
    · intro hT
      have hA_mem : (basisEquiv b₀ x).1 ∈ A.carrier := hTsub _ _ hT
      obtain ⟨j, hRj, hGj⟩ := (hTcov _ _).mp hT
      have hWj : (basisEquiv b₀ x).1 ∈ (W j).carrier := ⟨hRj, hA_mem⟩
      obtain ⟨i, hi⟩ := e₁.surjective ⟨j, ⟨_, hWj⟩⟩
      refine ⟨i, ?_, ?_⟩
      · simpa [hi] using hWj
      · simpa [hi] using hGj
  apply flatten_pieces (PropD := fun D => IsRelOpenRatCone D) Y₁ Y.carrier hY₁dis hY₁cov
  intro i
  let j := (e₁ i).val
  have hWne : (W j).carrier.Nonempty := (e₁ i).property
  let G_C : GammaGroundDefSet ambient.hc C_base ((volumeGammaSpace ambient.hc).power (Fin k)) :=
    ⟨Prod.snd '' (T.inter ((W j).prod (GammaGroundDefSet.univ ambient.hc C_base
        ((volumeGammaSpace ambient.hc).power (Fin k))))).carrier,
      ((T.inter ((W j).prod (GammaGroundDefSet.univ ambient.hc C_base
        ((volumeGammaSpace ambient.hc).power (Fin k))))).definable.image
          (universalProductSnd (rawRVUnitSpace m) ((volumeGammaSpace ambient.hc).power (Fin k)) C_base.real)).congr
        fun γ => Iff.rfl⟩
  have hGCeq : G_C.carrier = (G_S0 j).carrier := by
    ext γ
    change (∃ p, (p ∈ T.carrier ∧ p.1 ∈ (W j).carrier ∧ p.2 ∈ Set.univ) ∧ p.2 = γ) ↔
      γ ∈ (G_S0 j).carrier
    constructor
    · rintro ⟨⟨r, γ'⟩, ⟨hT, hW, -⟩, rfl⟩
      obtain ⟨l, hRl, hGl⟩ := (hTcov r γ').mp hT
      have hlj : l = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hRdis l j hne) hRl hW.1
      rwa [← hlj]
    · intro hG
      obtain ⟨r₀, hr₀⟩ := hWne
      refine ⟨(r₀, γ), ⟨(hTcov r₀ γ).mpr ⟨j, hr₀.1, hG⟩, hr₀, trivial⟩, rfl⟩
  have hGhb := gammaGround_halfspaceBoolean_C G_C.definable
  rw [hGCeq] at hGhb
  obtain ⟨L, C, hCcone, hCdis, hCcov⟩ := halfspaceBoolean_cone_partition hGhb
  choose P hPcone hPcar using fun l : Fin L =>
    reduceToSpanning_cone b₀ (W j) hWne (hWsub j) (hCcone l)
  refine ⟨L, P, hPcone, ?_, ?_⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    rw [hPcar a] at hxa
    rw [hPcar b] at hxb
    exact Set.disjoint_left.mp (hCdis a b hab) hxa.2 hxb.2
  · ext x
    simp only [Set.mem_iUnion, hPcar]
    change (∃ l, (basisEquiv b₀ x).1 ∈ (W j).carrier ∧
        rvUnitTupleValues (basisEquiv b₀ x).2 ∈ C l) ↔
      (basisEquiv b₀ x).1 ∈ (W j).carrier ∧
        rvUnitTupleValues (basisEquiv b₀ x).2 ∈ (G_S0 j).carrier
    rw [← hCcov, Set.mem_iUnion]
    constructor
    · rintro ⟨l, h1, h2⟩; exact ⟨h1, l, h2⟩
    · rintro ⟨h1, l, h2⟩; exact ⟨l, h1, h2⟩

/-- **Lemma 3.3 (homogeneous decomposition).** Let `U ⊆ (RV^×)^n` be a set definable over `ℂ`,
and `f = (f_1, …, f_r) : U → (RV^×)^r` maps definable over `ℂ`. Then, after adjoining their graphs,
`U` admits a finite partition into nonempty definable pieces such that, for each piece, after an
integral unimodular monomial change of the `RV`-coordinates,

* (a) the piece is of the form `Z × D^♯`, where `Z` is a subset of a residue torus `(𝕂^×)^{n'}`
  defined over `ℂ` and `D ⊆ Γ^k` is a relatively open rational polyhedral cone;
* (b) each original coordinate and each of the given maps is of the form `h(z) u^a`, where `h` is a
  nonvanishing function on `Z` defined over `ℂ` and `a ∈ ℤ^k`.

Moreover `D` spans `ℚ^k` (the remark after the lemma). -/
theorem lemma_3_3 {n r : ℕ} (U : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc C_base (rawRVUnitSpace (M := 𝕌) r))) :
    ∃ (N : ℕ) (P : Fin N → HomogeneousPiece C_base (n + r)),
      (∀ j, IsRelOpenRatCone (P j).D) ∧
      (∀ i j, i ≠ j → Disjoint (P i).carrier.carrier (P j).carrier.carrier) ∧
      (⋃ j, (P j).carrier.carrier) = graphSet U f := by
  let X : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) (n + r)) :=
    ⟨graphSet U f, graphSet_definable U f⟩
  obtain ⟨M, Y, D, hE, hYcut, hDdis, hDcov⟩ :=
    DiamondIntegral.Section5.ground_global_angular_value_partition ambient.G.uncountable.le
      ambient.G.saturated ambient.G.model00 c_small_real X
  have hYdis : ∀ i j, i ≠ j → Disjoint (Y i).carrier (Y j).carrier := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rw [hYcut i] at hxi
    rw [hYcut j] at hxj
    exact Set.disjoint_left.mp (hDdis i j hij) hxi.2 hxj.2
  have hYcov : (⋃ i, (Y i).carrier) = graphSet U f := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hxi⟩
      rw [hYcut i] at hxi
      exact hxi.1
    · intro hx
      obtain ⟨i, hi⟩ := (hDcov (rvUnitTupleValues x)).mp ⟨x, hx, rfl⟩
      exact ⟨i, (hYcut i).symm ▸ ⟨hx, hi⟩⟩
  exact flatten_pieces (PropD := fun D => IsRelOpenRatCone D)
    (fun i => (Y i).carrier) (graphSet U f) hYdis hYcov
    (fun i => decompose_angular_piece_C (Y i) (Classical.choice (hE i)))

/-- **Lemma 3.3 with rational value parameters.** For `U` and `f` definable over `𝕊₀ = ℂ ∪ ℚ`, the
same holds with relatively open rational polyhedra in place of cones. -/
theorem lemma_3_3_rational {n r : ℕ}
    (U : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) r))) :
    ∃ (N : ℕ) (P : Fin N → HomogeneousPiece S0_base (n + r)),
      (∀ j, IsRelOpenRatPolyhedron (P j).D) ∧
      (∀ i j, i ≠ j → Disjoint (P i).carrier.carrier (P j).carrier.carrier) ∧
      (⋃ j, (P j).carrier.carrier) = graphSet U f := by
  let X : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) (n + r)) :=
    ⟨graphSet U f, graphSet_definable U f⟩
  obtain ⟨M, C, hCdis, hCcov⟩ :=
    DiamondIntegral.Section5.ground_global_monomial_decomposition ambient.G.uncountable.le
      ambient.G.saturated ambient.G.model00 s0_small_real s0_small_gamma
      s0_nontrivialDefinableGamma X
  have hYdis : ∀ i j, i ≠ j → Disjoint (C i).source.carrier (C j).source.carrier := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rw [(C i).source_cut] at hxi
    rw [(C j).source_cut] at hxj
    exact Set.disjoint_left.mp (hCdis i j hij) hxi.2 hxj.2
  have hYcov : (⋃ i, (C i).source.carrier) = graphSet U f := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hxi⟩
      rw [(C i).source_cut] at hxi
      exact hxi.1
    · intro hx
      obtain ⟨i, hi⟩ := (hCcov (rvUnitTupleValues x)).mp ⟨x, hx, rfl⟩
      exact ⟨i, (C i).source_cut.symm ▸ ⟨hx, hi⟩⟩
  exact flatten_pieces (PropD := fun D => IsRelOpenRatPolyhedron D)
    (fun i => (C i).source.carrier) (graphSet U f) hYdis hYcov
    (fun i => decompose_monomial_piece_rational (C i))

/-- **The remark after Lemma 3.3.** On a piece of a homogeneous decomposition, a function
`h(z) u^a`, with `h` of value `0` on `Z`, whose value is `0` on the whole piece has `a = 0`, so it is
a function of `z` alone. -/
theorem lemma_3_3_value_zero {B : Base (M := 𝕌)} {N : ℕ} (P : HomogeneousPiece B N)
    (h : (Fin P.resArity → RVU) → RVU) (hh : ∀ z ∈ P.Z.carrier, vrv (h z) = 1)
    (a : Fin P.valArity → ℤ)
    (hval : ∀ x ∈ P.carrier.carrier,
      vrv (h (fun l => monomial x (P.basis (.inl l))) *
        monomial (fun l => monomial x (P.basis (.inr l))) a) = 1) :
    a = 0 := by
  apply P.D_spans a
  intro s hs
  obtain ⟨x₀, hx₀⟩ := P.nonempty
  have hz₀ : (fun l => monomial x₀ (P.basis (.inl l))) ∈ P.Z.carrier := by
    have him : ((fun l => monomial x₀ (P.basis (.inl l))),
        (fun l => monomial x₀ (P.basis (.inr l)))) ∈ P.Z.carrier ×ˢ sharp P.D := by
      rw [← P.image]
      exact ⟨x₀, hx₀, rfl⟩
    exact him.1
  obtain ⟨u, hu⟩ := rvUnitTupleValues_surjective (M := 𝕌) P.valArity s
  have huD : u ∈ sharp P.D := by
    change rvUnitTupleValues u ∈ P.D
    rwa [hu]
  have hmem : ((fun l => monomial x₀ (P.basis (.inl l))), u) ∈ P.Z.carrier ×ˢ sharp P.D :=
    ⟨hz₀, huD⟩
  rw [← P.image] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  have h1 : (fun i => monomial x (P.basis (.inl i))) = fun l => monomial x₀ (P.basis (.inl l)) :=
    congrArg Prod.fst hxe
  have h2 : (fun j => monomial x (P.basis (.inr j))) = u := congrArg Prod.snd hxe
  have hv := hval x hx
  rw [h1, h2, map_mul, hh _ hz₀, one_mul, monomial_map] at hv
  change monomial (rvUnitTupleValues u) a = 1 at hv
  rwa [hu] at hv

end AllExponent.Section3
