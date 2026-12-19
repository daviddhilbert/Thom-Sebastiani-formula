import AllExponentSection5.OrthantChi
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundEqualizers
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundEmptyBijections
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions

/-! # Section 5.1: Remark 5.2 (walls from an embedded resolution)

Remark 5.2 of the paper: if an embedded resolution of `gf` is available, with orders `(a_i, b_i)` of
`g`, `f` along the exceptional components, then the tube computation on the normal tori of the strata
above `o` gives formulas of the same shape as (5.2), and shows that the walls lie in the set
`{b_i / a_i : a_i b_i > 0}`. The components to be counted are all the components of the total
transform of `gf` that meet the fiber above `o`: when `g` and `f` have a common factor through `o`,
strict transforms with `a_i b_i > 0` give walls too. For `g = x(x + y)`, `f = x³(x + y)` on `𝔸²`, `gf`
is already normal crossings at `o`, so the identity is an embedded resolution with no exceptional
component, while the walls of `A_g` are `1` and `3` (the slopes of the components `x = 0` and
`x + y = 0`).

Embedded resolutions are not available in the Lean libraries this formalization builds on. The
remark is stated for the definable data that the tube computation takes from a resolution
(`NormalCrossingsTubes`): the components `E_i` (`i < K`) of the total transform of `gf` that meet the
fiber above `o` (exceptional components and strict transforms), with the orders `a_i`, `b_i`; for
each stratum `ν` above `o`, the components through it (`comp ν`), a set `Z_ν` (the points of the
stratum, lifted), and the tube `Z_ν × (𝔐 ∖ 0)^{k_ν}` (`tube ν`: the normal tori, with the normal
coordinates `y_j`); a partition of `A ∩ {gf ≠ 0}` into parts in definable bijection with the tubes,
under which

  `rv(g) = rv(γ_ν(z)) ∏_j rv(y_j)^{a_{comp ν j}}`, `rv(f) = rv(φ_ν(z)) ∏_j rv(y_j)^{b_{comp ν j}}`,

with units `γ_ν`, `φ_ν` (`v(γ_ν) = v(φ_ν) = 0`). For an embedded resolution `h : Y → X` of `gf`, the
parts are the images under `h` of the points of `Y(𝒪)` with reduction in a stratum of `h⁻¹(o)` (and
`gf ∘ h ≠ 0`); `γ_ν` and `φ_ν` are the units in the normal crossings forms of `g ∘ h` and `f ∘ h`.
That an embedded resolution yields these data is not formalized.

* `remark_5_2_formula`: the formulas of the same shape as (5.2):
  `A_g(s) = ∑_ν χ_b{t ∈ Γ_{>0}^{k_ν} : a·t = 1, b·t = s} E^g_ν` and
  `A_f(s) = ∑_ν χ_b{t ∈ Γ_{>0}^{k_ν} : a·t = 1/s, b·t = 1} E^f_ν`, with classes independent of `s`.
* `remark_5_2`: the walls lie in `{b_i / a_i : a_i b_i > 0}`: this set is a set `W_sl` of
  Proposition 5.1 (a). -/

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

/-- The first `m` coordinates `z` of a point `(z, y)` of `VF^{m + k}`. -/
def tubeZ {m k : ℕ} (p : (Fin (m + k) → VFU) × (Fin 0 → RV0U)) : (Fin m → VFU) × (Fin 0 → RV0U) :=
  (fun i => p.1 (Fin.castAdd k i), p.2)

/-- The last `k` coordinates `y` (the normal coordinates) of a point `(z, y)` of `VF^{m + k}`. -/
def tubeY {m k : ℕ} (p : (Fin (m + k) → VFU) × (Fin 0 → RV0U)) : Fin k → VFU :=
  fun j => p.1 (Fin.natAdd m j)

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))

/-- The definable data that the tube computation on the normal tori of the strata above `o` takes
from an embedded resolution `h` of `gf`, with orders `(a_i, b_i)` of `g ∘ h`, `f ∘ h` along the
components `E_i` of the total transform of `gf` that meet the fiber above `o` (the exceptional
components and the strict transforms). Assumed: a partition of `A ∩ {gf ≠ 0}` into finitely many parts,
each in definable bijection with a tube `Z_ν × (𝔐 ∖ 0)^{k_ν}` (the normal tori of a stratum `ν`), under
which `rv(g)` and `rv(f)` have normal crossings forms with units of value `0` on all of `Z_ν`. That an
embedded resolution yields these data is not formalized. All the data are definable over `𝕊₀`. -/
structure NormalCrossingsTubes where
  /-- The number of components `E_i` of the total transform of `gf` that meet the fiber above
  `o`. -/
  K : ℕ
  /-- The orders `a_i` of `g` along `E_i`. -/
  a : Fin K → ℕ
  /-- The orders `b_i` of `f` along `E_i`. -/
  b : Fin K → ℕ
  /-- The number of strata above `o`. -/
  N : ℕ
  /-- The number of coordinates of the points of the stratum `ν`. -/
  m : Fin N → ℕ
  /-- The number of components through the stratum `ν` (the normal coordinates). -/
  k : Fin N → ℕ
  /-- The components through the stratum `ν`. -/
  comp : ∀ ν, Fin (k ν) ↪ Fin K
  /-- The points of the stratum `ν`. -/
  Z : ∀ ν, GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) (m ν) 0)
  /-- The unit in the normal crossings form of `g`. -/
  γ : ∀ ν, GammaGroundMap (Z ν) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))
  /-- The unit in the normal crossings form of `f`. -/
  φ : ∀ ν, GammaGroundMap (Z ν) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))
  γ_unit : ∀ ν (z : Z ν), Values.vfValueHom ((γ ν z).val 0) = 1
  φ_unit : ∀ ν (z : Z ν), Values.vfValueHom ((φ ν z).val 0) = 1
  /-- The tube `Z_ν × (𝔐 ∖ 0)^{k_ν}` of the normal tori. -/
  tube : ∀ ν, GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) (m ν + k ν) 0)
  mem_tube : ∀ ν p, p ∈ (tube ν).carrier ↔
    tubeZ p ∈ (Z ν).carrier ∧ ∀ j, tubeY p j ≠ 0 ∧ 1 < Values.vfValueHom (tubeY p j)
  /-- The parts of `A ∩ {gf ≠ 0}`. -/
  part : Fin N → GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
  part_subset : ∀ ν, (part ν).carrier ⊆ A.carrier
  disjoint : ∀ ν μ, ν ≠ μ → Disjoint (part ν).carrier (part μ).carrier
  cover : (⋃ ν, (part ν).carrier) = {x | ∃ p : A, p.val = x ∧ (g p).val 0 ≠ 0 ∧ (f p).val 0 ≠ 0}
  /-- The bijections of the parts with the tubes. -/
  bij : ∀ ν, GammaGroundBijection (part ν) (tube ν)
  /-- The normal crossings form of `g`. -/
  g_eq : ∀ ν (x : part ν) (hz : tubeZ ((bij ν).map x).val ∈ (Z ν).carrier),
    rvU ((g ⟨x.val, part_subset ν x.property⟩).val 0) =
      rvU ((γ ν ⟨_, hz⟩).val 0) * ∏ j, rvU (tubeY ((bij ν).map x).val j) ^ a (comp ν j)
  /-- The normal crossings form of `f`. -/
  f_eq : ∀ ν (x : part ν) (hz : tubeZ ((bij ν).map x).val ∈ (Z ν).carrier),
    rvU ((f ⟨x.val, part_subset ν x.property⟩).val 0) =
      rvU ((φ ν ⟨_, hz⟩).val 0) * ∏ j, rvU (tubeY ((bij ν).map x).val j) ^ b (comp ν j)

variable {A g f}

/-- The set `{b_i / a_i : a_i b_i > 0}`. -/
def NormalCrossingsTubes.walls (D : NormalCrossingsTubes A g f) : Finset ℚ :=
  (Finset.univ.filter (fun i => 0 < D.a i * D.b i)).image (fun i => (D.b i : ℚ) / D.a i)

section ResolutionWallsHelpers

open CategoryTheory
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section8
open DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open AllExponent.Section3 (monomial)

/-! ### Grothendieck ring and volume helpers -/

private theorem rwVfClass_bijection {U V : VFStarObject S_base}
    (e : GammaGroundBijection U.domain V.domain) :
    vfClass U = vfClass V := by
  unfold vfClass
  congr 1
  exact gammaGroundVFSemiringClass_iso (asIso (show U ⟶ V from e))

private theorem rwVfClass_of_empty (U : VFStarObject S_base) (hU : U.domain.carrier = ∅) :
    vfClass U = 0 := by
  have he : GammaGroundBijection U.domain
      (GammaGroundFiniteVFObject.empty ambient.hc S_base).domain :=
    GammaGroundBijection.ofEmpty hU rfl
  rw [rwVfClass_bijection he]
  unfold vfClass
  rw [gammaGroundVFSemiringClass_empty, map_zero]

private theorem rwVfClass_partition (U : VFStarObject S_base)
    (A B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) U.vfArity U.rvArity))
    (hA : A.carrier ⊆ U.domain.carrier) (hB : B.carrier ⊆ U.domain.carrier)
    (hdis : Disjoint A.carrier B.carrier) (hcov : (A.union B).carrier = U.domain.carrier) :
    vfClass (U.restrict A hA) + vfClass (U.restrict B hB) = vfClass U := by
  have hsc := gammaGroundFiniteVFClass_scissor U A hA
  have hsc' := congrArg (Algebra.GrothendieckAddGroup.of ∘ gammaGroundFiniteVFKPlusToSemiring) hsc
  simp only [Function.comp_apply, map_add, gammaGroundFiniteVFKPlusToSemiring_class] at hsc'
  have hsdiff : (U.domain.sdiff A).carrier = B.carrier := by
    ext x
    change (x ∈ U.domain.carrier ∧ x ∉ A.carrier) ↔ x ∈ B.carrier
    rw [← hcov]
    constructor
    · rintro ⟨hxA | hxB, hnotA⟩
      · exact False.elim (hnotA hxA)
      · exact hxB
    · intro hxB
      exact ⟨Or.inr hxB, fun hxA => Set.disjoint_left.mp hdis hxA hxB⟩
  have hB_eq : vfClass (U.restrict (U.domain.sdiff A) (fun _ h => h.1)) =
      vfClass (U.restrict B hB) :=
    rwVfClass_bijection (GammaGroundBijection.ofCarrierEq hsdiff)
  change vfClass (U.restrict A hA) +
      vfClass (U.restrict (U.domain.sdiff A) (fun _ h => h.1)) = vfClass U at hsc'
  rwa [hB_eq] at hsc'

private theorem rwVfClass_finiteUnion {ι : Type} (U : VFStarObject S_base)
    (A : ι → GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) U.vfArity U.rvArity))
    (hA : ∀ i, (A i).carrier ⊆ U.domain.carrier)
    (hd : ∀ i j, i ≠ j → Disjoint (A i).carrier (A j).carrier) (T : Finset ι) :
    vfClass (U.restrict (gammaGroundDefSetFiniteUnion T A)
      (by rintro x ⟨i, _hi, hx⟩; exact hA i hx)) =
      ∑ i ∈ T, vfClass (U.restrict (A i) (hA i)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply rwVfClass_of_empty
    ext x
    simp [GammaGroundFiniteVFObject.restrict, gammaGroundDefSetFiniteUnion]
  | @insert i T hit ih =>
    let V := gammaGroundDefSetFiniteUnion T A
    let W := U.restrict (gammaGroundDefSetFiniteUnion (insert i T) A)
      (by rintro x ⟨j, _hj, hx⟩; exact hA j hx)
    have hiW : (A i).carrier ⊆ W.domain.carrier := fun x hx => ⟨i, Finset.mem_insert_self i T, hx⟩
    have htW : V.carrier ⊆ W.domain.carrier := by
      rintro x ⟨j, hj, hx⟩
      exact ⟨j, Finset.mem_insert_of_mem hj, hx⟩
    have hdis : Disjoint (A i).carrier V.carrier := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨j, hj, hy⟩
      exact Set.disjoint_left.mp (hd i j (fun he => hit (he.symm ▸ hj))) hx hy
    have he : ((A i).union V).carrier = W.domain.carrier := by
      ext x
      change (x ∈ (A i).carrier ∨ ∃ j ∈ T, x ∈ (A j).carrier) ↔
        ∃ j ∈ insert i T, x ∈ (A j).carrier
      simp only [Finset.mem_insert, exists_eq_or_imp]
    have hp := rwVfClass_partition W (A i) V hiW htW hdis he
    have hiEq : vfClass (W.restrict (A i) hiW) = vfClass (U.restrict (A i) (hA i)) :=
      rwVfClass_bijection (GammaGroundBijection.id (A i))
    have htEq : vfClass (W.restrict V htW) =
        vfClass (U.restrict V (by rintro x ⟨j, _hj, hx⟩; exact hA j hx)) :=
      rwVfClass_bijection (GammaGroundBijection.id V)
    rw [hiEq, htEq, ih] at hp
    rw [Finset.sum_insert hit, hp]

private theorem rwVfClass_finite_partition {ι : Type} [Fintype ι] (U : VFStarObject S_base)
    (A : ι → GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) U.vfArity U.rvArity))
    (hd : ∀ i j, i ≠ j → Disjoint (A i).carrier (A j).carrier)
    (hcov : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (A i).carrier) :
    vfClass U = ∑ i, vfClass (U.restrict (A i) (fun x hx => (hcov x).mpr ⟨i, hx⟩)) := by
  have hA : ∀ i, (A i).carrier ⊆ U.domain.carrier := fun i x hx => (hcov x).mpr ⟨i, hx⟩
  have he : U.domain.carrier = (gammaGroundDefSetFiniteUnion Finset.univ A).carrier := by
    ext x
    simpa only [gammaGroundDefSetFiniteUnion, Set.mem_ofPred_eq, Finset.mem_univ, true_and] using
      hcov x
  have hbij : GammaGroundBijection U.domain
      (U.restrict (gammaGroundDefSetFiniteUnion Finset.univ A)
        (by rintro x ⟨i, _hi, hx⟩; exact hA i hx)).domain :=
    GammaGroundBijection.ofCarrierEq he
  rw [rwVfClass_bijection hbij]
  exact rwVfClass_finiteUnion U A hA hd Finset.univ

private theorem rwVfClass_product (U V : VFStarObject S_base) :
    vfClass (U.product V) = vfClass U * vfClass V := by
  unfold vfClass
  rw [gammaGroundVFSemiringClass_product, Algebra.GrothendieckAddGroup.of_mul_of]

private theorem rwVolObj_bijection {U V : VFStarObject S_base}
    (e : GammaGroundBijection U.domain V.domain) :
    VolObj U = VolObj V :=
  congrArg Vol (rwVfClass_bijection e)

private theorem rwVolObj_of_empty (U : VFStarObject S_base) (hU : U.domain.carrier = ∅) :
    VolObj U = 0 := by
  unfold VolObj
  rw [rwVfClass_of_empty U hU, map_zero]

private theorem rwVolObj_product (U V : VFStarObject S_base) :
    VolObj (U.product V) = VolObj U * VolObj V := by
  unfold VolObj
  rw [rwVfClass_product, map_mul]

private theorem rwTransferredMixedBijection_val {a b c d : ℕ}
    {X : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) a b)}
    {Y : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) c d)}
    (f : GammaGroundBijection X Y) (x : mixedToS X) :
    ((sortedTransferMixedBijection definable_S_of_S0 f).map x).val =
      (f.map ⟨x.val, x.property⟩).val := by
  change ((nativeMixedDomainEquiv (mixedToS Y)).symm
    (nativeMixedDomainEquiv Y (f.map ((nativeMixedDomainEquiv X).symm
      (nativeMixedDomainEquiv (mixedToS X) x))))).val = _
  rw [show nativeMixedDomainEquiv (mixedToS X) x =
    nativeMixedDomainEquiv X ⟨x.val, x.property⟩ from rfl, Equiv.symm_apply_apply]
  change ((nativeMixedDomainEquiv (mixedToS Y)).symm
    ((nativeMixedDomainEquiv (mixedToS Y)) ⟨_, (f.map ⟨x.val, x.property⟩).property⟩)).val = _
  rw [Equiv.symm_apply_apply]

private theorem rwGammaGroundMixedUnpack_val {a b c d : ℕ}
    (X : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) a b))
    (Y : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) c d))
    (p : gammaGroundMixedProductDomain X Y) :
    (gammaGroundMixedUnpack X Y p).val =
      ((p.val.1 ∘ Fin.castAdd c, p.val.2 ∘ Fin.castAdd d),
       (p.val.1 ∘ Fin.natAdd a, p.val.2 ∘ Fin.natAdd b)) := by
  have hpack : ((gammaGroundMixedPack X Y).toImage (gammaGroundMixedUnpack X Y p)).val = p.val :=
    congrArg Subtype.val
      (GammaGroundMap.apply_inverse _
        ((gammaGroundMixedPack X Y).toImage_bijective (gammaGroundMixedPack_injective X Y)) p)
  change (vfAppend (gammaGroundMixedUnpack X Y p).val.1.1 (gammaGroundMixedUnpack X Y p).val.2.1,
    rvAppend (gammaGroundMixedUnpack X Y p).val.1.2 (gammaGroundMixedUnpack X Y p).val.2.2) =
    p.val at hpack
  rw [← hpack]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    funext i <;> simp [vfAppend, rvAppend]

/-! ### Valuations, VF monomials, and `Γ`-definability helpers -/

private theorem rwVfValueHom_ne_zero {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro h
  have h0 : Values.vrv (rvU x) = Values.infinity := h
  have hrv : (rvU x).val = iRVZero := (Values.vrv_eq_infinity_iff (rvU x)).mp h0
  exact ((RVOperations.rv_ne_zero x).not.mp
    (not_not.mpr (Subtype.ext (hrv.trans RVOperations.zero_val.symm)))) hx

private def rwVfValGamma (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, rwVfValueHom_ne_zero hx⟩

private theorem rwVfValGamma_zpow {x : VFU} (hx : x ≠ 0) (c : ℤ) :
    rwVfValGamma (x ^ c) (zpow_ne_zero c hx) = (rwVfValGamma x hx) ^ c := by
  apply Subtype.ext
  change Values.vfValueHom (x ^ c) = ((rwVfValGamma x hx) ^ c).val
  rw [map_zpow₀ Values.vfValueHom x c]
  exact (map_zpow Values.gammaValHom (rwVfValGamma x hx) c).symm

private theorem rwZpow_sum₀ {ι : Type*} (s : Finset ι) {x : VFU} (hx : x ≠ 0) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

private theorem rwZpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (x : G)
    (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

private def rwVfMatMap {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (y : Fin k → VFU) : Fin k → VFU :=
  fun i => ∏ j : Fin k, y j ^ M i j

private theorem rwVfMatMap_ne_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    {y : Fin k → VFU} (hy : ∀ j, y j ≠ 0) (i : Fin k) :
    rwVfMatMap M y i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero (M i j) (hy j)

private theorem rwVfMatMap_mul {k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin k) ℤ)
    {y : Fin k → VFU} (hy : ∀ j, y j ≠ 0) :
    rwVfMatMap M₁ (rwVfMatMap M₂ y) = rwVfMatMap (M₁ * M₂) y := by
  funext i
  simp only [rwVfMatMap, Matrix.mul_apply]
  calc
    ∏ l : Fin k, (∏ j : Fin k, y j ^ M₂ l j) ^ M₁ i l
        = ∏ l : Fin k, ∏ j : Fin k, (y j ^ M₂ l j) ^ M₁ i l :=
          Finset.prod_congr rfl fun l _ => (Finset.prod_zpow _ _ _).symm
    _ = ∏ j : Fin k, ∏ l : Fin k, y j ^ (M₁ i l * M₂ l j) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_mul, mul_comm]
    _ = ∏ j : Fin k, y j ^ (∑ l : Fin k, M₁ i l * M₂ l j) :=
          Finset.prod_congr rfl fun j _ => (rwZpow_sum₀ _ (hy j) _).symm

private theorem rwVfMatMap_one {k : ℕ} (y : Fin k → VFU) :
    rwVfMatMap (1 : Matrix (Fin k) (Fin k) ℤ) y = y := by
  funext i
  simp [rwVfMatMap, Matrix.one_apply]

private theorem rwVfValueHom_prod {ι : Type*} (s : Finset ι) (f : ι → VFU) :
    Values.vfValueHom (∏ i ∈ s, f i) = ∏ i ∈ s, Values.vfValueHom (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]

private theorem rwGammaValHom_prod {ι : Type*} (s : Finset ι) (f : ι → GammaU) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Values.gamma_val_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Values.gamma_val_mul, ih]

private theorem rwGammaVal_pow (x : GammaU) (n : ℕ) : (x ^ n).val = x.val ^ n :=
  map_pow Values.gammaValHom x n

private theorem rwVfValGamma_vfMatMap {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    {y : Fin k → VFU} (hy : ∀ j, y j ≠ 0) (i : Fin k) :
    rwVfValGamma (rwVfMatMap M y i) (rwVfMatMap_ne_zero M hy i) =
      monomial (fun j => rwVfValGamma (y j) (hy j)) (M i) := by
  apply Subtype.ext
  change Values.vfValueHom (∏ j : Fin k, y j ^ M i j) =
    (∏ j : Fin k, (rwVfValGamma (y j) (hy j)) ^ M i j).val
  rw [rwVfValueHom_prod, rwGammaValHom_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg Subtype.val (rwVfValGamma_zpow (hy j) (M i j))

private theorem rwMonomial_mat {G : Type*} [CommGroup G] {k : ℕ}
    (M₁ M₂ : Matrix (Fin k) (Fin k) ℤ) (t : Fin k → G) (i : Fin k) :
    monomial (fun l => monomial t (M₂ l)) (M₁ i) = monomial t ((M₁ * M₂) i) := by
  simp only [monomial, Matrix.mul_apply]
  calc
    ∏ l : Fin k, (∏ j : Fin k, t j ^ M₂ l j) ^ M₁ i l
        = ∏ l : Fin k, ∏ j : Fin k, (t j ^ M₂ l j) ^ M₁ i l :=
          Finset.prod_congr rfl fun l _ => (Finset.prod_zpow _ _ _).symm
    _ = ∏ j : Fin k, ∏ l : Fin k, t j ^ (M₁ i l * M₂ l j) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_mul, mul_comm]
    _ = ∏ j : Fin k, t j ^ (∑ l : Fin k, M₁ i l * M₂ l j) :=
          Finset.prod_congr rfl fun j _ => (rwZpow_sum _ (t j) _).symm

private theorem rwMonomial_one {G : Type*} [CommGroup G] {k : ℕ} (t : Fin k → G) (i : Fin k) :
    monomial t ((1 : Matrix (Fin k) (Fin k) ℤ) i) = t i := by
  simp [monomial, Matrix.one_apply]

private theorem rwProd_pow_single {N : ℕ} (x : Fin N → VFU) (a : Fin N) (d : ℕ) :
    ∏ l : Fin N, x l ^ (Finsupp.single a d l) = x a ^ d := by
  rw [Finset.prod_eq_single a]
  · rw [Finsupp.single_eq_same]
  · intro l _ hne
    rw [Finsupp.single_apply, ite_eq_right hne.symm, pow_zero]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private theorem rwProd_pow_add {N : ℕ} (x : Fin N → VFU) (s₁ s₂ : Fin N →₀ ℕ) :
    ∏ l : Fin N, x l ^ ((s₁ + s₂) l) =
      (∏ l : Fin N, x l ^ (s₁ l)) * (∏ l : Fin N, x l ^ (s₂ l)) := by
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem rwProd_pow_sum_single {N : ℕ} {ι : Type*} (s : Finset ι)
    (x : Fin N → VFU) (f : ι → Fin N) (d : ι → ℕ) :
    ∏ l : Fin N, x l ^ ((∑ j ∈ s, Finsupp.single (f j) (d j)) l) =
      ∏ j ∈ s, x (f j) ^ d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, rwProd_pow_add, rwProd_pow_single, ih]

private def rwVfMonomialMap {n m : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (exp : Fin m → Fin n →₀ ℕ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)) :=
  nativeVFPolynomialMap D (fun i => MvPolynomial.monomial (exp i) (1 : VFU)) (fun i d => by
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · have h1 : (1 : VFU) = cVF 1 := (map_one _).symm
      rw [h1]
      exact Remark815.CC_sub_real ambient (Remark815.CC_complex ambient 1)
    · exact Milnor.zero_mem ambient)

private theorem rwVfMonomialMap_apply {n m : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (exp : Fin m → Fin n →₀ ℕ) (a : D) (i : Fin m) :
    (rwVfMonomialMap D exp a).val.1 i = ∏ j : Fin n, a.val.1 j ^ (exp i j) := by
  change MvPolynomial.eval a.val.1 (MvPolynomial.monomial (exp i) (1 : VFU)) = _
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype]
  intro j
  exact pow_zero _

private theorem rwZpow_mul_negPart {x : VFU} (hx : x ≠ 0) (c : ℤ) :
    x ^ c * x ^ ((-c).toNat) = x ^ (c.toNat) := by
  rw [← zpow_natCast x ((-c).toNat), ← zpow_natCast x (c.toNat), ← zpow_add₀ hx]
  congr 1
  omega

private theorem rwGamma_zpow_injective {c : ℤ} (hc : c ≠ 0) {a b : GammaU}
    (h : a ^ c = b ^ c) : a = b := by
  apply GammaCells.ι_injective
  have hι := congrArg GammaCells.ι h
  rw [GammaCells.ι_zpow, GammaCells.ι_zpow] at hι
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hι
  exact smul_right_injective _ hcQ hι

private theorem rwRatVal_zpow (q : ℚ) (c : ℤ) : ratVal q ^ c = ratVal (c * q) := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_zpow, GammaCells.ι_qpow, GammaCells.ι_qpow, mul_smul, Int.cast_smul_eq_zsmul]

private theorem rwGammaProd_map_definable (B : Base (M := 𝕌)) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin n → GammaU) → GammaU)
    (hf : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (f a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := n) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem rwMonomial_map_definable (B : Base (M := 𝕌)) {n : ℕ} (a : Fin n → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin n → GammaU => monomial s a) :=
  rwGammaProd_map_definable B Finset.univ (fun i s => s i ^ a i) fun i _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B i) (a i)

private theorem rwGraphOn_monomialTuple_definable (B : Base (M := 𝕌)) {m n : ℕ}
    (I : Set (Fin m → GammaU)) (hI : GammaOrderLogic.GammaDefinable B I)
    (v : Fin n → Fin m → ℤ) :
    GammaOrderLogic.GammaDefinable B
      (GammaBijectiveRelations.graphOn I (fun s j => monomial s (v j))) := by
  have hG : GammaBijectiveRelations.graphOn I (fun s j => monomial s (v j)) =
      {z : Fin (n + m) → GammaU | z ∘ FiniteTupleBlocks.headIndex n m ∈ I} ∩
      ⋂ j : Fin n, {z : Fin (n + m) → GammaU |
        monomial (z ∘ FiniteTupleBlocks.headIndex n m) (v j) =
          z (FiniteTupleBlocks.tailIndex n m j)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hG]
  refine GammaRelationLogic.inter_definable_base B _ _
    (GammaRelationLogic.preimage_definable_base B I hI (FiniteTupleBlocks.headIndex n m)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base B _ fun j => ?_
  exact GammaDefinableMaps.equal_maps_definable B _ _
    (GammaDefinableMaps.reindex_definable B _ (rwMonomial_map_definable B (v j))
      (FiniteTupleBlocks.headIndex n m))
    (GammaDefinableMaps.projection_definable B (FiniteTupleBlocks.tailIndex n m j))

private theorem rwRatVal_definable_S (q : ℚ) : GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

private theorem rwOrthantSlice_definable {k : ℕ} (α β : Fin k → ℤ) (x y : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (orthantSlice α β x y) := by
  have hset : orthantSlice α β x y =
      (⋂ j : Fin k, {t : Fin k → GammaU | 1 < t j}) ∩
        ({t : Fin k → GammaU | monomial t α = ratVal x} ∩
          {t : Fin k → GammaU | monomial t β = ratVal y}) := by
    ext t
    simp [orthantSlice]
  rw [hset]
  refine GammaRelationLogic.inter_definable_base S_base _ _ ?_
    (GammaRelationLogic.inter_definable_base S_base _ _ ?_ ?_)
  · exact GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun j =>
      GammaMapOrder.lt_maps_definable S_base _ _
        (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
          (GammaGroupNames.one_definable_base S_base))
        (GammaDefinableMaps.projection_definable S_base j)
  · exact GammaDefinableMaps.equal_maps_definable S_base _ _
      (rwMonomial_map_definable S_base α)
      (GammaDefinableMaps.constant_definable S_base (ratVal x) (rwRatVal_definable_S x))
  · exact GammaDefinableMaps.equal_maps_definable S_base _ _
      (rwMonomial_map_definable S_base β)
      (GammaDefinableMaps.constant_definable S_base (ratVal y) (rwRatVal_definable_S y))

/-! ### Primitive vector and `GL(k' + 1, ℤ)` matrix extension -/

private theorem rwExists_saturated_basis_extension {m : ℕ} (L : Submodule ℤ (Fin m → ℤ))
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

private theorem rwExists_primitive_matrix {k' : ℕ} (a : Fin (k' + 1) → ℕ)
    (hne : ∃ j₀, a j₀ ≠ 0) :
    ∃ (e : ℕ) (M N : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ),
      0 < e ∧ M * N = 1 ∧ N * M = 1 ∧
      ∀ j, (a j : ℤ) = (e : ℤ) * M 0 j ∧ 0 ≤ M 0 j := by
  let e : ℕ := Finset.univ.gcd a
  have he_pos : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro h0
    obtain ⟨j₀, hj₀⟩ := hne
    exact hj₀ ((Finset.gcd_eq_zero_iff.mp h0) j₀ (Finset.mem_univ j₀))
  let a₀Nat : Fin (k' + 1) → ℕ := fun j => a j / e
  let a₀ : Fin (k' + 1) → ℤ := fun j => (a₀Nat j : ℤ)
  have ha_mul : ∀ j, e * a₀Nat j = a j :=
    fun j => Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ j))
  have ha_Z : ∀ j, (a j : ℤ) = (e : ℤ) * a₀ j := by
    intro j
    dsimp only [a₀]
    exact_mod_cast (ha_mul j).symm
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    obtain ⟨j₀, hj₀⟩ := hne
    have h1 := congrFun h0 j₀
    have h2 := ha_Z j₀
    rw [h1, Pi.zero_apply, mul_zero] at h2
    exact hj₀ (Int.ofNat_eq_zero.mp h2)
  have ha₀_prim : ∀ (d : ℤ) (w : Fin (k' + 1) → ℤ), a₀ = d • w → d = 1 ∨ d = -1 := by
    intro d w hdw
    have hdvd_nat : ∀ j, d.natAbs ∣ a₀Nat j := by
      intro j
      have hj := congrArg Int.natAbs (congrFun hdw j)
      simp only [a₀, Pi.smul_apply, smul_eq_mul, Int.natAbs_natCast, Int.natAbs_mul] at hj
      exact ⟨(w j).natAbs, hj⟩
    have hdvd_e : e * d.natAbs ∣ e := by
      apply Finset.dvd_gcd
      intro j _
      rw [← ha_mul j]
      exact mul_dvd_mul_left e (hdvd_nat j)
    have hdvd_1 : d.natAbs ∣ 1 := by
      have : e * d.natAbs ∣ e * 1 := by simpa using hdvd_e
      exact (Nat.mul_dvd_mul_iff_left he_pos).mp this
    exact Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one hdvd_1)
  let L : Submodule ℤ (Fin (k' + 1) → ℤ) := Submodule.span ℤ {a₀}
  have hsat : ∀ (c : ℤ) (v : Fin (k' + 1) → ℤ), c ≠ 0 → c • v ∈ L → v ∈ L := by
    intro c v hc hcv
    rw [Submodule.mem_span_singleton] at hcv ⊢
    obtain ⟨d, hd⟩ := hcv
    let g : ℕ := Int.gcd c d
    have hg_ne : (g : ℤ) ≠ 0 := by
      exact_mod_cast Int.gcd_ne_zero_left hc
    have hgc : (g : ℤ) ∣ c := Int.gcd_dvd_left c d
    have hgd : (g : ℤ) ∣ d := Int.gcd_dvd_right c d
    let c' : ℤ := c / (g : ℤ)
    let d' : ℤ := d / (g : ℤ)
    have hc_eq : c = (g : ℤ) * c' := (Int.mul_ediv_cancel' hgc).symm
    have hd_eq : d = (g : ℤ) * d' := (Int.mul_ediv_cancel' hgd).symm
    have hcop : IsCoprime c' d' := by
      have h1 : Int.gcd c' d' = 1 := by
        have hmul : Int.gcd ((g : ℤ) * c') ((g : ℤ) * d') = g * Int.gcd c' d' := by
          rw [Int.gcd_mul_left, Int.natAbs_natCast]
        rw [← hc_eq, ← hd_eq] at hmul
        have hg_pos : 0 < g := Nat.pos_of_ne_zero (by exact_mod_cast hg_ne)
        exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.symm.trans (mul_one g).symm)
      exact Int.isCoprime_iff_gcd_eq_one.mpr h1
    have hcv' : c' • v = d' • a₀ := by
      funext j
      have hj := congrFun hd j
      simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [hc_eq, hd_eq, mul_assoc, mul_assoc] at hj
      exact mul_left_cancel₀ hg_ne hj.symm
    have hdvd_a₀ : ∀ j, c' ∣ a₀ j := fun j =>
      hcop.dvd_of_dvd_mul_left ⟨v j, (congrFun hcv' j).symm⟩
    have ha₀_eq : a₀ = c' • (fun j => a₀ j / c') := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hdvd_a₀ j)).symm
    have hc'_unit : c' * c' = 1 := by
      rcases ha₀_prim c' _ ha₀_eq with h1 | h1 <;> simp [h1]
    refine ⟨c' * d', ?_⟩
    calc
      (c' * d') • a₀ = c' • (d' • a₀) := mul_smul c' d' a₀
      _ = c' • (c' • v) := by rw [← hcv']
      _ = (c' * c') • v := (mul_smul c' c' v).symm
      _ = v := by rw [hc'_unit, one_smul]
  obtain ⟨κ, r, b₀, hmem, hrepr⟩ := rwExists_saturated_basis_extension L hsat
  have hb₀_span : Submodule.span ℤ (Set.range (b₀ ∘ Sum.inl)) = L := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hmem i
    · intro v hv
      rw [← b₀.sum_repr v, Fintype.sum_sum_type]
      have hright : ∑ j : Fin r, b₀.repr v (.inr j) • b₀ (.inr j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hrepr v hv j, zero_smul]
      rw [hright, add_zero]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hκ_pos : 0 < κ := by
    by_contra h0
    have hκ0 : κ = 0 := by omega
    subst hκ0
    have ha₀_mem : a₀ ∈ Submodule.span ℤ (Set.range (b₀ ∘ Sum.inl)) := by
      rw [hb₀_span]
      exact Submodule.subset_span (Set.mem_singleton a₀)
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at ha₀_mem
    exact ha₀_ne ha₀_mem
  have hκ_le : κ ≤ 1 := by
    by_contra hgt
    have hi0 : (⟨0, by omega⟩ : Fin κ) ≠ ⟨1, by omega⟩ := by simp
    have h0mem : b₀ (.inl ⟨0, by omega⟩) ∈ L := hmem ⟨0, by omega⟩
    have h1mem : b₀ (.inl ⟨1, by omega⟩) ∈ L := hmem ⟨1, by omega⟩
    rw [Submodule.mem_span_singleton] at h0mem h1mem
    obtain ⟨c₀, hc₀⟩ := h0mem
    obtain ⟨c₁, hc₁⟩ := h1mem
    have hc₁_ne : c₁ ≠ 0 := by
      intro h
      rw [h, zero_smul] at hc₁
      exact b₀.ne_zero (.inl ⟨1, by omega⟩) hc₁.symm
    have hlin : c₁ • b₀ (.inl ⟨0, by omega⟩) + (-c₀) • b₀ (.inl ⟨1, by omega⟩) = 0 := by
      rw [← hc₀, ← hc₁, smul_smul, smul_smul, ← add_smul]
      have : c₁ * c₀ + -c₀ * c₁ = 0 := by ring
      rw [this, zero_smul]
    have hrep := congrArg (fun v => b₀.repr v (.inl ⟨0, by omega⟩)) hlin
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hrep
    have hne' : (Sum.inl (⟨0, by omega⟩ : Fin κ) : Fin κ ⊕ Fin r) ≠ Sum.inl ⟨1, by omega⟩ :=
      fun h => hi0 (Sum.inl.inj h)
    rw [Finsupp.single_eq_of_ne hne', mul_zero, add_zero, mul_one] at hrep
    exact hc₁_ne hrep
  have hκ : κ = 1 := by omega
  have hdim : κ + r = k' + 1 := by
    have h1 := Module.finrank_eq_card_basis b₀
    have h2 := Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin (k' + 1)))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    rw [Fintype.card_fin] at h2
    omega
  have hr : r = k' := by omega
  let e_sum : Fin 1 ⊕ Fin k' ≃ Fin (k' + 1) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun x => by
          rcases x with i | j
          · fin_cases i; rfl
          · simp
        right_inv := fun i => by
          refine Fin.cases ?_ ?_ i <;> simp }
  let e_idx : Fin κ ⊕ Fin r ≃ Fin (k' + 1) :=
    (Equiv.sumCongr (finCongr hκ) (finCongr hr)).trans e_sum
  let b₁ : Module.Basis (Fin (k' + 1)) ℤ (Fin (k' + 1) → ℤ) := b₀.reindex e_idx
  have hb₁0_mem : b₁ 0 ∈ L := by
    have h0 : e_idx.symm 0 = Sum.inl ⟨0, by omega⟩ := by
      simp only [e_idx, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
      have hes : e_sum.symm 0 = Sum.inl 0 := rfl
      rw [hes]
      simp only [Sum.map_inl]
      congr 1
    rw [Module.Basis.reindex_apply, h0]
    exact hmem ⟨0, by omega⟩
  rw [Submodule.mem_span_singleton] at hb₁0_mem
  obtain ⟨c, hc⟩ := hb₁0_mem
  have ha₀_eq_c : b₁.repr a₀ 0 * c = 1 := by
    have ha₀L : a₀ ∈ L := Submodule.subset_span (Set.mem_singleton a₀)
    have hsum := (b₁.sum_repr a₀).symm
    rw [Fin.sum_univ_succ] at hsum
    have htail : ∑ j : Fin k', b₁.repr a₀ (Fin.succ j) • b₁ (Fin.succ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsj : e_idx.symm (Fin.succ j) = Sum.inr (j.cast hr.symm) := by
        simp only [e_idx, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
        have hes : e_sum.symm (Fin.succ j) = Sum.inr j := by
          simp [e_sum]
        rw [hes]
        simp only [Sum.map_inr]
        congr 1
      have hr0 : b₁.repr a₀ (Fin.succ j) = 0 := by
        change b₀.repr a₀ (e_idx.symm (Fin.succ j)) = 0
        rw [hsj]
        exact hrepr a₀ ha₀L _
      rw [hr0, zero_smul]
    rw [htail, add_zero, ← hc, smul_smul] at hsum
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, a₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact ha₀_ne (funext h)
    have hj := congrFun hsum j₀
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_right_cancel₀ hj₀ (hj.symm.trans (one_mul _).symm)
  have hc_unit : c * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ha₀_eq_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  let P : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := (Pi.basisFun ℤ (Fin (k' + 1))).toMatrix b₁
  let Q : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := b₁.toMatrix (Pi.basisFun ℤ (Fin (k' + 1)))
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin (k' + 1))) b₁
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₁ (Pi.basisFun ℤ (Fin (k' + 1)))
  let M₀ : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := P.transpose
  let N₀ : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := Q.transpose
  have hM₀N₀ : M₀ * N₀ = 1 := by
    rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hN₀M₀ : N₀ * M₀ = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  let dvec : Fin (k' + 1) → ℤ := Fin.cons (α := fun _ => ℤ) c (fun _ => 1)
  let S : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := Matrix.diagonal dvec
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin (k' + 1) => dvec i * dvec i) = fun _ => 1 := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simpa [dvec] using hc_unit
      · simp [dvec]
    rw [hdiag, Matrix.diagonal_one]
  refine ⟨e, S * M₀, N₀ * S, he_pos, ?_, ?_, ?_⟩
  · calc (S * M₀) * (N₀ * S) = S * (M₀ * N₀) * S := by simp [Matrix.mul_assoc]
      _ = S * S := by rw [hM₀N₀, Matrix.mul_one]
      _ = 1 := hSS
  · calc (N₀ * S) * (S * M₀) = N₀ * (S * S) * M₀ := by simp [Matrix.mul_assoc]
      _ = N₀ * M₀ := by rw [hSS, Matrix.mul_one]
      _ = 1 := hN₀M₀
  · intro j
    have hSM : (S * M₀) 0 j = a₀ j := by
      simp only [S, Matrix.diagonal_mul, dvec, Fin.cons_zero, M₀, Matrix.transpose_apply, P,
        Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have h0j : b₁ 0 j = c * a₀ j := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hc j).symm
      rw [h0j, ← mul_assoc, hc_unit, one_mul]
    rw [hSM]
    exact ⟨ha_Z j, Int.natCast_nonneg _⟩

/-! ### Volume of a pure-VF value preimage -/

private def rwVfValueLiftProj {ℓ : ℕ}
    (U : GammaGroundRVObject ambient.hc S_base ℓ) :
    GammaGroundMap (liftRV U).domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) ℓ 0)) :=
  let fst : GammaGroundMap (liftRV U).domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) ℓ)) :=
    GammaGroundMap.ofGlobal _ _
      (universalProductFst (rawVFSpace (M := 𝕌) ℓ) (rawRVSpace (M := 𝕌) U.arity) S_base.real)
      (fun _ => Set.mem_univ _)
  let snd : GammaGroundMap (liftRV U).domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) U.arity)) :=
    GammaGroundMap.ofGlobal _ _
      (universalProductSnd (rawVFSpace (M := 𝕌) ℓ) (rawRVSpace (M := 𝕌) U.arity) S_base.real)
      (fun _ => Set.mem_univ _)
  let rv0 : GammaGroundMap (liftRV U).domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 0)) :=
    (GammaGroundMap.ofGlobal _ _
      (rvSelectCoordinates (k := U.arity) Fin.elim0
        (DefSet.univ (rawRVSpace (M := 𝕌) U.arity) S_base.real))
      (fun _ => Set.mem_univ _)).comp snd
  (fst.pair rv0).toUniv

private def rwVfValueLiftSet {ℓ : ℕ} (I : Set (Fin ℓ → GammaU))
    (hI : GammaOrderLogic.GammaDefinable S_base I) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) ℓ 0) :=
  let Idef := Section3GammaCodeBridge.native ambient.hc I hI
  let U := gammaGroundGammaRVCodeLift Idef
  (rwVfValueLiftProj U).image

private theorem rwMem_vfValueLiftSet {ℓ : ℕ} (I : Set (Fin ℓ → GammaU))
    (hI : GammaOrderLogic.GammaDefinable S_base I)
    (p : (rawMixedSpace (M := 𝕌) ℓ 0).Carrier) :
    p ∈ (rwVfValueLiftSet I hI).carrier ↔
      ∃ δ ∈ I, ∀ i : Fin ℓ, (δ i).val = Values.vfValueHom (p.1 i) := by
  let Idef := Section3GammaCodeBridge.native ambient.hc I hI
  let U := gammaGroundGammaRVCodeLift Idef
  change (∃ q : (liftRV U).domain, (q.val.1, fun i : Fin 0 => q.val.2 (Fin.elim0 i)) = p) ↔ _
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨u, hu, hvol⟩ := (mem_gammaGroundObjectLift U q.val).mp q.property
    have ht : Section2.tupleRV 𝕌 p.1 ∈ U.domain.carrier := by
      have hp1 : q.val.1 = p.1 := congrArg Prod.fst hq
      have htu : u.val = Section2.tupleRV 𝕌 p.1 := by
        rw [← hp1]
        exact hvol
      rw [← htu]
      exact u.property
    obtain ⟨δ, hδ, hval⟩ := (gammaGroundGammaRVCodeLift_mem Idef (Section2.tupleRV 𝕌 p.1)).mp ht
    exact ⟨δ, hδ, hval⟩
  · rintro ⟨δ, hδ, hval⟩
    have ht : Section2.tupleRV 𝕌 p.1 ∈ U.domain.carrier :=
      (gammaGroundGammaRVCodeLift_mem Idef (Section2.tupleRV 𝕌 p.1)).mpr ⟨δ, hδ, hval⟩
    let q : (liftRV U).domain :=
      ⟨(p.1, Section2.tupleRV 𝕌 p.1), ⟨⟨Section2.tupleRV 𝕌 p.1, ht⟩, rfl, rfl⟩⟩
    refine ⟨q, Prod.ext rfl ?_⟩
    funext i
    exact i.elim0

private theorem rwVolObj_vfValueLiftSet {ℓ : ℕ} (I : Set (Fin ℓ → GammaU))
    (hI : GammaOrderLogic.GammaDefinable S_base I) :
    VolObj (vfSetObject (rwVfValueLiftSet I hI)) = chiOf S_base I • torusVar ^ ℓ := by
  let Idef := Section3GammaCodeBridge.native ambient.hc I hI
  let U := gammaGroundGammaRVCodeLift Idef
  have hinj : Function.Injective (rwVfValueLiftProj U) := by
    intro q₁ q₂ hq
    have h1 : q₁.val.1 = q₂.val.1 := congrArg (fun z => z.val.1) hq
    obtain ⟨u₁, hu₁, hv₁⟩ := (mem_gammaGroundObjectLift U q₁.val).mp q₁.property
    obtain ⟨u₂, hu₂, hv₂⟩ := (mem_gammaGroundObjectLift U q₂.val).mp q₂.property
    have h2 : q₁.val.2 = q₂.val.2 := by
      rw [← hu₁, ← hu₂]
      exact (show u₁.val = Section2.tupleRV 𝕌 q₁.val.1 from hv₁).trans
        ((congrArg (Section2.tupleRV 𝕌) h1).trans
          (show u₂.val = Section2.tupleRV 𝕌 q₂.val.1 from hv₂).symm)
    exact Subtype.ext (Prod.ext h1 h2)
  let e : GammaGroundBijection (liftRV U).domain (vfSetObject (rwVfValueLiftSet I hI)).domain :=
    ⟨(rwVfValueLiftProj U).toImage, (rwVfValueLiftProj U).toImage_bijective hinj⟩
  rw [← rwVolObj_bijection e, VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply,
    hkIntegral_lift S_context U]
  have heb : Eb S_context (rvModPClass U) =
      (chiOf S_base I : KRESReduced S_base) * torusRES S_base ^ ℓ := by
    change nativeGroundRVEvaluation S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
      S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
      (Section3RVClassCuts.ordinaryClass U) = _
    rw [← nativeUnitRVSetValue_object S_context.model00 Section5.GammaQE.gamma_piecewise_rational_affine
      S_context.uncountable.le S_context.saturated ambient.hc S_base S_context.small_real
      S_context.small_gamma S_context.nontrivial_definable_gamma EulerKind.bounded
      (gammaGroundRVUnitGammaPreimage Idef) U (gammaGroundRVUnitGammaCodeBijection Idef)]
    rw [nativeUnitRVSetValue_gamma, chiOf_S I hI]
    rfl
  rw [heb, map_mul, map_intCast, map_pow]
  change (chiOf S_base I : KMuHatVar) * ThetaEquiv (torusRES S_base) ^ ℓ = _
  rw [Theta_torus, zsmul_eq_mul]

private theorem rwRvU_zero : rvU 0 = 0 := RVOperations.rv_zero

private theorem rwRvU_one : rvU 1 = 1 := RVOperations.rv_one

private theorem rwRvU_mul (x y : VFU) : rvU (x * y) = rvU x * rvU y := RVOperations.rv_mul x y

private theorem rwRvU_prod {ι : Type*} (s : Finset ι) (f : ι → VFU) :
    rvU (∏ i ∈ s, f i) = ∏ i ∈ s, rvU (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact rwRvU_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, rwRvU_mul, ih]

private theorem rwRvU_pow (x : VFU) (n : ℕ) : rvU (x ^ n) = rvU x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact rwRvU_one
  | succ n ih => rw [pow_succ, pow_succ, rwRvU_mul, ih]

private theorem rwVrv_prod {ι : Type*} (s : Finset ι) (f : ι → RV0U) :
    Values.vrv (∏ i ∈ s, f i) = ∏ i ∈ s, Values.vrv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact RVOperations.vrv_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, RVOperations.vrv_mul, ih]

private theorem rwVrv_pow (x : RV0U) (n : ℕ) : Values.vrv (x ^ n) = Values.vrv x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact RVOperations.vrv_one
  | succ n ih => rw [pow_succ, pow_succ, RVOperations.vrv_mul, ih]

private theorem rwVfValueHom_tElem : Values.vfValueHom tElem = (ratVal 1).val := by
  rw [Milnor.value_tN ambient, ratVal_one]

private theorem rwOne_ne_ratVal_one : (1 : Values.GammaTop (M := 𝕌)) ≠ (ratVal 1).val := by
  intro h
  have h1 : (1 : GammaU) = ratVal 1 := Subtype.ext h
  rw [ratVal_one] at h1
  exact (one_lt_uniformizerValue ambient).ne h1

/-! ### Single-stratum tube computation -/

private def rwProdYIdx (m k' : ℕ) (i : Fin (k' + 1)) : Fin ((m + 1) + k') :=
  Fin.cases (Fin.castAdd k' (Fin.natAdd m 0)) (fun j => Fin.natAdd (m + 1) j) i

private theorem rwProd_ext_vf {m k' : ℕ} {q₁ q₂ : Fin ((m + 1) + k') → VFU}
    (hz : ∀ i : Fin m, q₁ (Fin.castAdd k' (Fin.castAdd 1 i)) =
      q₂ (Fin.castAdd k' (Fin.castAdd 1 i)))
    (hy : ∀ i : Fin (k' + 1), q₁ (rwProdYIdx m k' i) = q₂ (rwProdYIdx m k' i)) :
    q₁ = q₂ := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun j => ?_) l
  · refine Fin.addCases (fun i => hz i) (fun b => ?_) a
    have hb : b = 0 := Subsingleton.elim b 0
    subst hb
    exact hy 0
  · exact hy (Fin.succ j)

private theorem rwTubeStratumFormula {m k : ℕ}
    (Z : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) m 0))
    (γ : GammaGroundMap Z (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hγ_unit : ∀ z : Z, Values.vfValueHom ((γ z).val 0) = 1)
    (a b : Fin k → ℕ)
    (T : ℚ → GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (m + k) 0))
    (hT : ∀ s : ℚ, 0 < s → ∀ p, p ∈ (T s).carrier ↔
      ∃ hz : tubeZ p ∈ Z.carrier,
        (∀ j, tubeY p j ≠ 0 ∧ 1 < Values.vfValueHom (tubeY p j)) ∧
        rvU ((γ ⟨_, hz⟩).val 0) * ∏ j, rvU (tubeY p j) ^ a j = rvU tElem ∧
        (∏ j, Values.vfValueHom (tubeY p j) ^ b j) = (ratVal s).val) :
    ∃ E : KMuHatVar, ∀ s : ℚ, 0 < s →
      VolObj (vfSetObject (T s)) =
        chiOf S_base (orthantSlice (fun j => (a j : ℤ)) (fun j => (b j : ℤ)) 1 s) • E := by
  by_cases hzero : ∀ j : Fin k, a j = 0
  · refine ⟨0, fun s hs => ?_⟩
    rw [smul_zero]
    apply rwVolObj_of_empty
    ext p
    simp only [vfSetObject, Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨hz, _, hrv, _⟩ := (hT s hs p).mp hp
    have hprod1 : (∏ j : Fin k, rvU (tubeY p j) ^ a j) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [hzero j, pow_zero]
    rw [hprod1, mul_one] at hrv
    have hval := congrArg Values.vrv hrv
    change Values.vfValueHom ((γ ⟨_, hz⟩).val 0) = Values.vfValueHom tElem at hval
    rw [hγ_unit, rwVfValueHom_tElem] at hval
    exact rwOne_ne_ratVal_one hval
  · push Not at hzero
    obtain ⟨j₀, hj₀⟩ := hzero
    cases k with
    | zero => exact j₀.elim0
    | succ k' =>
      obtain ⟨e, M, N, he_pos, hMN, hNM, hM0⟩ := rwExists_primitive_matrix a ⟨j₀, hj₀⟩
      let aZ : Fin (k' + 1) → ℤ := fun j => (a j : ℤ)
      let bZ : Fin (k' + 1) → ℤ := fun j => (b j : ℤ)
      let a₀Nat : Fin (k' + 1) → ℕ := fun j => (M 0 j).toNat
      have ha₀_cast : ∀ j, (a₀Nat j : ℤ) = M 0 j := fun j => Int.toNat_of_nonneg (hM0 j).2
      have ha_nat : ∀ j, e * a₀Nat j = a j := by
        intro j
        have h := (hM0 j).1
        rw [← ha₀_cast j] at h
        exact_mod_cast h.symm
      have heZ_ne : (e : ℤ) ≠ 0 := by omega
      have heQ_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let q0 : ℚ := 1 / (e : ℚ)
      have hq0_pow : (ratVal q0) ^ (e : ℤ) = ratVal 1 := by
        rw [rwRatVal_zpow]
        congr 1
        simp only [q0, Int.cast_natCast, mul_one_div, div_self heQ_ne]
      -- Construct `V ⊆ VF^{m + 1}` independent of `s`.
      let ZS := mixedToS Z
      let U1 := GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0)
      let P := gammaGroundMixedProductDomain ZS U1
      let unp := gammaGroundMixedUnpack ZS U1
      let toZ : GammaGroundMap P ZS := (GammaGroundMap.prodFst ZS U1).comp unp
      let toY1 : GammaGroundMap P U1 := (GammaGroundMap.prodSnd ZS U1).comp unp
      let γVF : GammaGroundMap P
          (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)) :=
        (vfMapToS γ).comp toZ
      let y1VF : GammaGroundMap P
          (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)) :=
        (GammaGroundMap.ofGlobal _ _
          (universalProductFst (rawVFSpace (M := 𝕌) 1) (rawRVSpace (M := 𝕌) 0) S_base.real)
          (fun _ => Set.mem_univ _)).comp toY1
      let bothVF : GammaGroundMap P
          (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 2)) :=
        (GammaGroundMap.ofGlobal _ _ (vfAppendMap S_base.real 1 1)
          (fun _ => Set.mem_univ _)).comp (γVF.pair y1VF)
      let rv0 : GammaGroundMap P
          (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 0)) :=
        GammaGroundMap.ofGlobal _ _
          (universalProductSnd (rawVFSpace (M := 𝕌) (m + 1)) (rawRVSpace (M := 𝕌) 0) S_base.real)
          (fun _ => Set.mem_univ _)
      let bothMixed : GammaGroundMap P
          (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 2 0)) :=
        (bothVF.pair rv0).toUniv
      let U2 := GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 2 0)
      let expH : Fin 1 → Fin 2 →₀ ℕ := fun _ => Finsupp.single 0 1 + Finsupp.single 1 e
      let H_mixed := (rwVfMonomialMap U2 expH).comp bothMixed
      let H : GammaGroundMap P
          (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)) :=
        (GammaGroundMap.ofGlobal _ _
          (universalProductFst (rawVFSpace (M := 𝕌) 1) (rawRVSpace (M := 𝕌) 0) S_base.real)
          (fun _ => Set.mem_univ _)).comp H_mixed
      let V : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (m + 1) 0) :=
        milnorSlice P H
      have hH_val : ∀ (p : P) (hz : (p.val.1 ∘ Fin.castAdd 1, p.val.2) ∈ Z.carrier),
          (H p).val 0 = (γ ⟨_, hz⟩).val 0 * (p.val.1 (Fin.natAdd m 0)) ^ e := by
        intro p hz
        have hunp := rwGammaGroundMixedUnpack_val ZS U1 p
        have htoZ : (toZ p).val = (p.val.1 ∘ Fin.castAdd 1, p.val.2) := by
          change (unp p).val.1 = _
          rw [hunp]
          exact Prod.ext rfl (funext fun i => i.elim0)
        have htoY1 : (toY1 p).val.1 0 = p.val.1 (Fin.natAdd m 0) := by
          change (unp p).val.2.1 0 = _
          rw [hunp]
          rfl
        have h0 : (bothMixed p).val.1 0 = (γ ⟨_, hz⟩).val 0 := by
          change vfAppend (γVF p).val (y1VF p).val 0 = _
          have hidx : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
          rw [hidx, vfAppend, Fin.append_left]
          change (γ ⟨(toZ p).val, (toZ p).property⟩).val 0 = _
          have hsub : (⟨(toZ p).val, (toZ p).property⟩ : Z) = ⟨_, hz⟩ := Subtype.ext htoZ
          rw [hsub]
        have h1 : (bothMixed p).val.1 1 = p.val.1 (Fin.natAdd m 0) := by
          change vfAppend (γVF p).val (y1VF p).val 1 = _
          have hidx : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
          rw [hidx, vfAppend, Fin.append_right]
          exact htoY1
        have hHp : (H p).val 0 = (rwVfMonomialMap U2 expH (bothMixed p)).val.1 0 := rfl
        rw [hHp, rwVfMonomialMap_apply U2 expH (bothMixed p) 0]
        dsimp only [expH]
        rw [rwProd_pow_add, rwProd_pow_single, rwProd_pow_single, pow_one, h0, h1]
      have hV_mem : ∀ v, v ∈ V.carrier ↔
          ∃ hz : (v.1 ∘ Fin.castAdd 1, v.2) ∈ Z.carrier,
            rvU ((γ ⟨_, hz⟩).val 0) * rvU (v.1 (Fin.natAdd m 0)) ^ e = rvU tElem := by
        intro v
        constructor
        · rintro ⟨p, rfl, hrv⟩
          have hz : (p.val.1 ∘ Fin.castAdd 1, p.val.2) ∈ Z.carrier := by
            have hp := ((mem_gammaGroundMixedProductDomain ZS U1 p.val).mp p.property).1
            have heq : (p.val.1 ∘ Fin.castAdd 1, p.val.2 ∘ Fin.castAdd 0) =
                (p.val.1 ∘ Fin.castAdd 1, p.val.2) := Prod.ext rfl (funext fun i => i.elim0)
            rwa [heq] at hp
          refine ⟨hz, ?_⟩
          have hrv' : rvU ((H p).val 0) = rvU tElem := hrv
          rw [hH_val p hz, rwRvU_mul, rwRvU_pow] at hrv'
          exact hrv'
        · rintro ⟨hz, hrv⟩
          have hpP : v ∈ P.carrier := by
            rw [mem_gammaGroundMixedProductDomain]
            refine ⟨?_, Set.mem_univ _⟩
            have heq : (v.1 ∘ Fin.castAdd 1, v.2 ∘ Fin.castAdd 0) =
                (v.1 ∘ Fin.castAdd 1, v.2) := Prod.ext rfl (funext fun i => i.elim0)
            rw [heq]
            exact hz
          refine ⟨⟨v, hpP⟩, rfl, ?_⟩
          change rvU ((H ⟨v, hpP⟩).val 0) = rvU tElem
          rw [hH_val ⟨v, hpP⟩ hz, rwRvU_mul, rwRvU_pow]
          exact hrv
      have hV_val : ∀ v ∈ V.carrier,
          ∃ hy1 : v.1 (Fin.natAdd m 0) ≠ 0,
            rwVfValGamma (v.1 (Fin.natAdd m 0)) hy1 = ratVal q0 := by
        intro v hv
        obtain ⟨hz, hrv⟩ := (hV_mem v).mp hv
        have hval := congrArg Values.vrv hrv
        rw [RVOperations.vrv_mul, rwVrv_pow] at hval
        change Values.vfValueHom ((γ ⟨_, hz⟩).val 0) *
            Values.vfValueHom (v.1 (Fin.natAdd m 0)) ^ e = Values.vfValueHom tElem at hval
        rw [hγ_unit, one_mul, rwVfValueHom_tElem] at hval
        have hy1 : v.1 (Fin.natAdd m 0) ≠ 0 := by
          intro h0
          rw [h0, map_zero, zero_pow (by omega : e ≠ 0)] at hval
          exact (ratVal 1).property (hval.symm.trans Values.infinity_eq_zero.symm)
        refine ⟨hy1, rwGamma_zpow_injective heZ_ne ?_⟩
        rw [hq0_pow]
        apply Subtype.ext
        rw [zpow_natCast, rwGammaVal_pow]
        exact hval
      -- Define the s-independent coefficient `E`.
      refine ⟨VolObj (vfSetObject V) * torusVar ^ k', fun s hs => ?_⟩
      -- Define `E''` and show it is `S_base`-definable with the same `χ_b` as `orthantSlice`.
      let Ψ : (Fin k' → GammaU) → (Fin (k' + 1) → GammaU) :=
        fun τ'' j => monomial (Fin.cons (ratVal q0) τ'') (N j)
      let Φ : (Fin (k' + 1) → GammaU) → (Fin k' → GammaU) :=
        fun t l => monomial t (M (Fin.succ l))
      let E'' : Set (Fin k' → GammaU) := {τ'' | Ψ τ'' ∈ orthantSlice aZ bZ 1 s}
      have hΨ_def : ∀ j : Fin (k' + 1), GammaDefinableMaps.MapDefinable S_base (fun τ'' => Ψ τ'' j) := by
        intro j
        have heq : (fun τ'' => Ψ τ'' j) =
            fun τ'' => ratVal (N j 0 * q0) * monomial τ'' (fun l => N j (Fin.succ l)) := by
          funext τ''
          simp only [Ψ, monomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, rwRatVal_zpow]
        rw [heq]
        exact GammaDefinableMaps.mul_definable S_base _ _
          (GammaDefinableMaps.constant_definable S_base _ (rwRatVal_definable_S _))
          (rwMonomial_map_definable S_base _)
      have hE''_def : GammaOrderLogic.GammaDefinable S_base E'' := by
        have hset : E'' =
            (⋂ j : Fin (k' + 1), {τ'' : Fin k' → GammaU | 1 < Ψ τ'' j}) ∩
              ({τ'' : Fin k' → GammaU | monomial (Ψ τ'') aZ = ratVal 1} ∩
                {τ'' : Fin k' → GammaU | monomial (Ψ τ'') bZ = ratVal s}) := by
          ext τ''
          simp [E'', orthantSlice]
        rw [hset]
        refine GammaRelationLogic.inter_definable_base S_base _ _ ?_
          (GammaRelationLogic.inter_definable_base S_base _ _ ?_ ?_)
        · exact GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun j =>
            GammaMapOrder.lt_maps_definable S_base _ _
              (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
                (GammaGroupNames.one_definable_base S_base))
              (hΨ_def j)
        · exact GammaDefinableMaps.equal_maps_definable S_base _ _
            (rwGammaProd_map_definable S_base Finset.univ (fun j τ'' => (Ψ τ'' j) ^ aZ j)
              fun j _ => GammaDefinableMaps.int_power_definable S_base _ (hΨ_def j) (aZ j))
            (GammaDefinableMaps.constant_definable S_base (ratVal 1) (rwRatVal_definable_S 1))
        · exact GammaDefinableMaps.equal_maps_definable S_base _ _
            (rwGammaProd_map_definable S_base Finset.univ (fun j τ'' => (Ψ τ'' j) ^ bZ j)
              fun j _ => GammaDefinableMaps.int_power_definable S_base _ (hΨ_def j) (bZ j))
            (GammaDefinableMaps.constant_definable S_base (ratVal s) (rwRatVal_definable_S s))
      have hO_def : GammaOrderLogic.GammaDefinable S_base (orthantSlice aZ bZ 1 s) :=
        rwOrthantSlice_definable aZ bZ 1 s
      have hM0_val : ∀ t : Fin (k' + 1) → GammaU,
          monomial t aZ = (monomial t (M 0)) ^ (e : ℤ) := by
        intro t
        rw [monomial, monomial, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm, ← (hM0 j).1]
      have hΨΦ : ∀ t ∈ orthantSlice aZ bZ 1 s, Ψ (Φ t) = t := by
        intro t ht
        have hm0 : monomial t (M 0) = ratVal q0 := by
          apply rwGamma_zpow_injective heZ_ne
          rw [← hM0_val t, hq0_pow]
          exact ht.2.1
        have hcons : Fin.cons (ratVal q0) (Φ t) = fun i => monomial t (M i) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using hm0.symm
          · intro l; rfl
        funext j
        simp only [Ψ, hcons, rwMonomial_mat, hNM, rwMonomial_one]
      have hΦΨ : ∀ τ'' : Fin k' → GammaU, Φ (Ψ τ'') = τ'' := by
        intro τ''
        funext l
        simp only [Φ, Ψ, rwMonomial_mat, hMN, rwMonomial_one, Fin.cons_succ]
      have hΦ_bij : Set.BijOn Φ (orthantSlice aZ bZ 1 s) E'' := by
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          change Ψ (Φ t) ∈ orthantSlice aZ bZ 1 s
          rwa [hΨΦ t ht]
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [← hΨΦ t₁ ht₁, ← hΨΦ t₂ ht₂, heq]
        · intro τ'' hτ''
          exact ⟨Ψ τ'', hτ'', hΦΨ τ''⟩
      have hchi : chiOf S_base E'' = chiOf S_base (orthantSlice aZ bZ 1 s) := by
        rw [chiOf_S E'' hE''_def, chiOf_S (orthantSlice aZ bZ 1 s) hO_def]
        exact (chi_b_definable_bijection S_context (orthantSlice aZ bZ 1 s) hO_def E'' hE''_def Φ
          (rwGraphOn_monomialTuple_definable S_base _ hO_def (fun l => M (Fin.succ l)))
          hΦ_bij).symm
      -- Lift `E''` to `Y ⊆ VF^{k'}` and form the product `P' = V × Y`.
      let Y := rwVfValueLiftSet E'' hE''_def
      let P' := gammaGroundMixedProductDomain V Y
      have hVolProd : VolObj (vfSetObject P') =
          chiOf S_base (orthantSlice aZ bZ 1 s) • (VolObj (vfSetObject V) * torusVar ^ k') := by
        have hEqObj : VolObj (vfSetObject P') =
            VolObj ((vfSetObject V).product (vfSetObject Y)) :=
          rwVolObj_bijection (GammaGroundBijection.id P')
        rw [hEqObj, rwVolObj_product, rwVolObj_vfValueLiftSet E'' hE''_def, hchi,
          zsmul_eq_mul, zsmul_eq_mul]
        ring
      -- Build the definable bijection `T s → P'` induced by `M`.
      let mapVal (p : (Fin (m + (k' + 1)) → VFU) × (Fin 0 → RV0U)) :
          (Fin ((m + 1) + k') → VFU) × (Fin 0 → RV0U) :=
        let z : Fin m → VFU := fun i => p.1 (Fin.castAdd (k' + 1) i)
        let y' : Fin (k' + 1) → VFU := rwVfMatMap M (tubeY p)
        (Fin.append (Fin.append z (fun _ : Fin 1 => y' 0)) (fun j : Fin k' => y' (Fin.succ j)),
          Fin.elim0)
      have hmap_z : ∀ p (i : Fin m),
          (mapVal p).1 (Fin.castAdd k' (Fin.castAdd 1 i)) = p.1 (Fin.castAdd (k' + 1) i) := by
        intro p i
        simp [mapVal]
      have hmap_y : ∀ p (i : Fin (k' + 1)),
          (mapVal p).1 (rwProdYIdx m k' i) = rwVfMatMap M (tubeY p) i := by
        intro p i
        refine Fin.cases ?_ ?_ i
        · simp [mapVal, rwProdYIdx]
        · intro j
          simp [mapVal, rwProdYIdx]
      have hrv_y0 : ∀ (y : Fin (k' + 1) → VFU),
          rvU (rwVfMatMap M y 0) ^ e = ∏ j, rvU (y j) ^ a j := by
        intro y
        have hy0 : rwVfMatMap M y 0 = ∏ j, y j ^ a₀Nat j := by
          simp only [rwVfMatMap]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← ha₀_cast j, zpow_natCast]
        rw [hy0, ← rwRvU_pow, ← Finset.prod_pow, rwRvU_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_mul, mul_comm (a₀Nat j) e, ha_nat j, rwRvU_pow]
      have hmap_mem : ∀ p ∈ (T s).carrier, mapVal p ∈ P'.carrier := by
        intro p hp
        obtain ⟨hz, hy_gt, hrv, hval_b⟩ := (hT s hs p).mp hp
        have hy_ne : ∀ j, tubeY p j ≠ 0 := fun j => (hy_gt j).1
        let y' := rwVfMatMap M (tubeY p)
        have hy'_ne : ∀ i, y' i ≠ 0 := rwVfMatMap_ne_zero M hy_ne
        rw [mem_gammaGroundMixedProductDomain]
        have hv_in : ((mapVal p).1 ∘ Fin.castAdd k', (mapVal p).2 ∘ Fin.castAdd 0) ∈ V.carrier := by
          rw [hV_mem]
          have hz' : (((mapVal p).1 ∘ Fin.castAdd k') ∘ Fin.castAdd 1,
              (mapVal p).2 ∘ Fin.castAdd 0) = tubeZ p := by
            refine Prod.ext (funext fun i => hmap_z p i) (funext fun i => i.elim0)
          have hzV : (((mapVal p).1 ∘ Fin.castAdd k') ∘ Fin.castAdd 1,
              (mapVal p).2 ∘ Fin.castAdd 0) ∈ Z.carrier := hz'.symm ▸ hz
          refine ⟨hzV, ?_⟩
          have hsub : (⟨_, hzV⟩ : Z) = ⟨_, hz⟩ := Subtype.ext hz'
          have hy0 : ((mapVal p).1 ∘ Fin.castAdd k') (Fin.natAdd m 0) = y' 0 := hmap_y p 0
          dsimp only
          rw [hsub, hy0, hrv_y0]
          exact hrv
        refine ⟨hv_in, ?_⟩
        rw [rwMem_vfValueLiftSet]
        obtain ⟨hy0_ne, hy0_val⟩ := hV_val _ hv_in
        let t : Fin (k' + 1) → GammaU := fun j => rwVfValGamma (tubeY p j) (hy_ne j)
        let τ : Fin (k' + 1) → GammaU := fun i => rwVfValGamma (y' i) (hy'_ne i)
        let τ'' : Fin k' → GammaU := fun j => τ (Fin.succ j)
        have hτ0 : τ 0 = ratVal q0 := by
          have h0 : ((mapVal p).1 ∘ Fin.castAdd k') (Fin.natAdd m 0) = y' 0 := hmap_y p 0
          have heq : τ 0 = rwVfValGamma (((mapVal p).1 ∘ Fin.castAdd k') (Fin.natAdd m 0)) hy0_ne := by
            apply Subtype.ext
            exact congrArg Values.vfValueHom h0.symm
          rw [heq, hy0_val]
        have hτ_cons : Fin.cons (ratVal q0) τ'' = τ := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using hτ0.symm
          · intro j; rfl
        have hτ_mon : τ = fun i => monomial t (M i) := funext fun i => rwVfValGamma_vfMatMap M hy_ne i
        have hΨ_eq : Ψ τ'' = t := by
          funext j
          dsimp only [Ψ]
          rw [hτ_cons, hτ_mon, rwMonomial_mat, hNM, rwMonomial_one]
        refine ⟨τ'', ?_, fun j => ?_⟩
        · change Ψ τ'' ∈ orthantSlice aZ bZ 1 s
          rw [hΨ_eq]
          refine ⟨fun j => (hy_gt j).2, ?_, ?_⟩
          · rw [hM0_val t, ← congrFun hτ_mon 0, hτ0, hq0_pow]
          · apply Subtype.ext
            rw [monomial, rwGammaValHom_prod]
            have hprod : (∏ j : Fin (k' + 1), (t j ^ bZ j).val) =
                ∏ j : Fin (k' + 1), Values.vfValueHom (tubeY p j) ^ b j := by
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [bZ, zpow_natCast, rwGammaVal_pow]
              rfl
            rw [hprod, hval_b]
        · simp only [τ'', τ, rwVfValGamma, mapVal, Function.comp_apply, Fin.append_right]
          rfl
      -- Show the graph of `mapVal` on `T s → P'` is definable via `rwVfMonomialMap` + `equalizer`.
      let N₁ := m + (k' + 1)
      let N₂ := (m + 1) + k'
      let Ntot := N₁ + N₂
      let pack := gammaGroundMixedPack (T s) P'
      let expL : Fin (m + (k' + 1)) → Fin Ntot →₀ ℕ :=
        Fin.addCases
          (fun i => Finsupp.single (Fin.natAdd N₁ (Fin.castAdd k' (Fin.castAdd 1 i))) 1)
          (fun i => Finsupp.single (Fin.natAdd N₁ (rwProdYIdx m k' i)) 1 +
            ∑ j : Fin (k' + 1), Finsupp.single (Fin.castAdd N₂ (Fin.natAdd m j)) ((-M i j).toNat))
      let expR : Fin (m + (k' + 1)) → Fin Ntot →₀ ℕ :=
        Fin.addCases
          (fun i => Finsupp.single (Fin.castAdd N₂ (Fin.castAdd (k' + 1) i)) 1)
          (fun i => ∑ j : Fin (k' + 1), Finsupp.single (Fin.castAdd N₂ (Fin.natAdd m j)) ((M i j).toNat))
      let Lmap := (rwVfMonomialMap
        (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) Ntot 0)) expL).comp pack
      let Rmap := (rwVfMonomialMap
        (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) Ntot 0)) expR).comp pack
      have hL_z : ∀ (u : (T s).prod P') (i : Fin m),
          (Lmap u).val.1 (Fin.castAdd (k' + 1) i) =
            u.val.2.1 (Fin.castAdd k' (Fin.castAdd 1 i)) := by
        intro u i
        change (rwVfMonomialMap _ expL (pack u)).val.1 (Fin.castAdd (k' + 1) i) = _
        rw [rwVfMonomialMap_apply]
        simp only [expL, Fin.addCases_left, rwProd_pow_single, pow_one]
        change vfAppend u.val.1.1 u.val.2.1 (Fin.natAdd N₁ _) = _
        simp [vfAppend, N₁]
      have hR_z : ∀ (u : (T s).prod P') (i : Fin m),
          (Rmap u).val.1 (Fin.castAdd (k' + 1) i) = u.val.1.1 (Fin.castAdd (k' + 1) i) := by
        intro u i
        change (rwVfMonomialMap _ expR (pack u)).val.1 (Fin.castAdd (k' + 1) i) = _
        rw [rwVfMonomialMap_apply]
        simp only [expR, Fin.addCases_left, rwProd_pow_single, pow_one]
        change vfAppend u.val.1.1 u.val.2.1 (Fin.castAdd N₂ _) = _
        simp [vfAppend, N₂]
      have hL_y : ∀ (u : (T s).prod P') (i : Fin (k' + 1)),
          (Lmap u).val.1 (Fin.natAdd m i) =
            u.val.2.1 (rwProdYIdx m k' i) *
              ∏ j : Fin (k' + 1), tubeY u.val.1 j ^ ((-M i j).toNat) := by
        intro u i
        change (rwVfMonomialMap _ expL (pack u)).val.1 (Fin.natAdd m i) = _
        rw [rwVfMonomialMap_apply]
        simp only [expL, Fin.addCases_right, rwProd_pow_add, rwProd_pow_single, pow_one,
          rwProd_pow_sum_single]
        change vfAppend u.val.1.1 u.val.2.1 (Fin.natAdd N₁ _) *
            ∏ j, vfAppend u.val.1.1 u.val.2.1 (Fin.castAdd N₂ (Fin.natAdd m j)) ^ _ = _
        simp [vfAppend, N₁, N₂, tubeY]
      have hR_y : ∀ (u : (T s).prod P') (i : Fin (k' + 1)),
          (Rmap u).val.1 (Fin.natAdd m i) =
            ∏ j : Fin (k' + 1), tubeY u.val.1 j ^ ((M i j).toNat) := by
        intro u i
        change (rwVfMonomialMap _ expR (pack u)).val.1 (Fin.natAdd m i) = _
        rw [rwVfMonomialMap_apply]
        simp only [expR, Fin.addCases_right, rwProd_pow_sum_single]
        change ∏ j, vfAppend u.val.1.1 u.val.2.1 (Fin.castAdd N₂ (Fin.natAdd m j)) ^ _ = _
        simp [vfAppend, N₂, tubeY]
      let fMap : GammaGroundMap (T s) P' :=
        { toFun := fun a => ⟨mapVal a.val, hmap_mem a.val a.property⟩
          graph_definable := by
            apply (Lmap.equalizer Rmap).definable.congr
            intro z
            constructor
            · rintro ⟨u, rfl, heq⟩
              have hz1 : u.val.1 ∈ (T s).carrier := u.property.1
              have hy_ne : ∀ j, tubeY u.val.1 j ≠ 0 :=
                fun j => ((hT s hs u.val.1).mp hz1).choose_spec.1 j |>.1
              refine ⟨⟨u.val.1, hz1⟩, rfl, ?_⟩
              refine Prod.ext (rwProd_ext_vf (fun i => ?_) (fun i => ?_)) (funext fun i => i.elim0)
              · rw [hmap_z]
                have hi := congrFun (congrArg Prod.fst heq) (Fin.castAdd (k' + 1) i)
                rw [hL_z, hR_z] at hi
                exact hi.symm
              · rw [hmap_y]
                have hi := congrFun (congrArg Prod.fst heq) (Fin.natAdd m i)
                rw [hL_y, hR_y] at hi
                have hneg_ne : (∏ j : Fin (k' + 1), tubeY u.val.1 j ^ ((-M i j).toNat)) ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hy_ne j)
                have hpos : (∏ j : Fin (k' + 1), tubeY u.val.1 j ^ ((M i j).toNat)) =
                    rwVfMatMap M (tubeY u.val.1) i *
                      ∏ j : Fin (k' + 1), tubeY u.val.1 j ^ ((-M i j).toNat) := by
                  rw [rwVfMatMap, ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun j _ => (rwZpow_mul_negPart (hy_ne j) (M i j)).symm
                rw [hpos] at hi
                exact (mul_right_cancel₀ hneg_ne hi).symm
            · rintro ⟨a, ha, hq⟩
              have hmem : z ∈ ((T s).prod P').carrier :=
                ⟨ha ▸ a.property, hq ▸ hmap_mem a.val a.property⟩
              let u : (T s).prod P' := ⟨z, hmem⟩
              refine ⟨u, rfl, Prod.ext (funext fun l => ?_) (funext fun i => i.elim0)⟩
              have hy_ne : ∀ j, tubeY u.val.1 j ≠ 0 :=
                fun j => ((hT s hs u.val.1).mp u.property.1).choose_spec.1 j |>.1
              have hq' : u.val.2 = mapVal u.val.1 := by
                change z.2 = mapVal z.1
                rw [← ha, ← hq]
              refine Fin.addCases (fun i => ?_) (fun i => ?_) l
              · rw [hL_z, hR_z, hq', hmap_z]
              · rw [hL_y, hR_y, hq', hmap_y, rwVfMatMap, ← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun j _ => rwZpow_mul_negPart (hy_ne j) (M i j) }
      -- Construct explicit inverse `invVal` on `P' → T s` using `N`.
      let invVal (q : (Fin ((m + 1) + k') → VFU) × (Fin 0 → RV0U)) :
          (Fin (m + (k' + 1)) → VFU) × (Fin 0 → RV0U) :=
        let z : Fin m → VFU := fun i => q.1 (Fin.castAdd k' (Fin.castAdd 1 i))
        let y' : Fin (k' + 1) → VFU := fun i => q.1 (rwProdYIdx m k' i)
        (Fin.append z (rwVfMatMap N y'), Fin.elim0)
      have hinv_mem : ∀ q ∈ P'.carrier, invVal q ∈ (T s).carrier := by
        intro q hq
        obtain ⟨hv, hw⟩ := (mem_gammaGroundMixedProductDomain V Y q).mp hq
        obtain ⟨hz, hrv_v⟩ := (hV_mem _).mp hv
        obtain ⟨hy0_ne, hy0_val⟩ := hV_val _ hv
        obtain ⟨τ'', hτ''_in, hτ''_val⟩ := (rwMem_vfValueLiftSet E'' hE''_def _).mp hw
        let y' : Fin (k' + 1) → VFU := fun i => q.1 (rwProdYIdx m k' i)
        have hy'_ne : ∀ i, y' i ≠ 0 := by
          intro i
          refine Fin.cases ?_ ?_ i
          · exact hy0_ne
          · intro j h0
            have hj := hτ''_val j
            change (τ'' j).val = Values.vfValueHom (y' (Fin.succ j)) at hj
            rw [h0, map_zero] at hj
            exact (τ'' j).property (hj.trans Values.infinity_eq_zero.symm)
        let y : Fin (k' + 1) → VFU := rwVfMatMap N y'
        have hy_ne : ∀ j, y j ≠ 0 := rwVfMatMap_ne_zero N hy'_ne
        have hMy : rwVfMatMap M y = y' := by
          rw [rwVfMatMap_mul M N hy'_ne, hMN, rwVfMatMap_one]
        have hτ_eq : (fun i => rwVfValGamma (y' i) (hy'_ne i)) = Fin.cons (ratVal q0) τ'' := by
          funext i
          refine Fin.cases ?_ ?_ i
          · apply Subtype.ext
            simpa [y', rwProdYIdx, rwVfValGamma] using congrArg Subtype.val hy0_val
          · intro j
            apply Subtype.ext
            simpa [y', rwProdYIdx, rwVfValGamma] using (hτ''_val j).symm
        have ht_eq : (fun j => rwVfValGamma (y j) (hy_ne j)) = Ψ τ'' := by
          funext j
          rw [rwVfValGamma_vfMatMap N hy'_ne j, hτ_eq]
        have ht_orth : Ψ τ'' ∈ orthantSlice aZ bZ 1 s := hτ''_in
        rw [hT s hs]
        have hz_eq : tubeZ (invVal q) = ((q.1 ∘ Fin.castAdd k') ∘ Fin.castAdd 1,
            q.2 ∘ Fin.castAdd 0) :=
          Prod.ext (funext fun i => by simp [tubeZ, invVal]) (funext fun i => i.elim0)
        have hz_in : tubeZ (invVal q) ∈ Z.carrier := hz_eq.symm ▸ hz
        refine ⟨hz_in, ?_, ?_, ?_⟩
        · intro j
          have hyj : tubeY (invVal q) j = y j := by simp [tubeY, invVal, y, y']
          rw [hyj]
          refine ⟨hy_ne j, ?_⟩
          have h1 : 1 < (Ψ τ'') j := ht_orth.1 j
          rw [← ht_eq] at h1
          exact h1
        · have hsub : (⟨_, hz_in⟩ : Z) = ⟨_, hz⟩ := Subtype.ext hz_eq
          have hy_eq : tubeY (invVal q) = y := funext fun j => by simp [tubeY, invVal, y, y']
          rw [hsub, hy_eq, ← hrv_y0 y, hMy]
          exact hrv_v
        · have hy_eq : tubeY (invVal q) = y := funext fun j => by simp [tubeY, invVal, y, y']
          rw [hy_eq]
          have hmb : monomial (Ψ τ'') bZ = ratVal s := ht_orth.2.2
          rw [← ht_eq] at hmb
          have hv := congrArg Subtype.val hmb
          rw [monomial, rwGammaValHom_prod] at hv
          rw [← hv]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [bZ, zpow_natCast, rwGammaVal_pow]
          rfl
      have hf_bij : Function.Bijective fMap := by
        refine Function.bijective_iff_has_inverse.mpr ⟨fun b => ⟨invVal b.val, hinv_mem b.val b.property⟩, ?_, ?_⟩
        · intro a
          apply Subtype.ext
          have hy_ne : ∀ j, tubeY a.val j ≠ 0 :=
            fun j => ((hT s hs a.val).mp a.property).choose_spec.1 j |>.1
          refine Prod.ext (funext fun l => ?_) (funext fun i => i.elim0)
          refine Fin.addCases (fun i => ?_) (fun j => ?_) l
          · simp [invVal, fMap, hmap_z]
          · simp only [invVal, fMap, Fin.append_right]
            have hmy : (fun i => (mapVal a.val).1 (rwProdYIdx m k' i)) =
                rwVfMatMap M (tubeY a.val) := funext (hmap_y a.val)
            rw [hmy, rwVfMatMap_mul N M hy_ne, hNM, rwVfMatMap_one]
            rfl
        · intro b
          apply Subtype.ext
          obtain ⟨hv, hw⟩ := (mem_gammaGroundMixedProductDomain V Y b.val).mp b.property
          obtain ⟨hy0_ne, _⟩ := hV_val _ hv
          obtain ⟨τ'', _, hτ''_val⟩ := (rwMem_vfValueLiftSet E'' hE''_def _).mp hw
          have hy'_ne : ∀ i, b.val.1 (rwProdYIdx m k' i) ≠ 0 := by
            intro i
            refine Fin.cases ?_ ?_ i
            · exact hy0_ne
            · intro j h0
              have hj := hτ''_val j
              change (τ'' j).val = Values.vfValueHom (b.val.1 (rwProdYIdx m k' (Fin.succ j))) at hj
              rw [h0, map_zero] at hj
              exact (τ'' j).property (hj.trans Values.infinity_eq_zero.symm)
          refine Prod.ext (rwProd_ext_vf (fun i => ?_) (fun i => ?_)) (funext fun i => i.elim0)
          · simp [fMap, hmap_z, invVal]
          · simp only [fMap, hmap_y]
            have hty : tubeY (invVal b.val) =
                rwVfMatMap N (fun l => b.val.1 (rwProdYIdx m k' l)) :=
              funext fun j => by simp [tubeY, invVal]
            rw [hty, rwVfMatMap_mul M N hy'_ne, hMN, rwVfMatMap_one]
      let bijTP : GammaGroundBijection (vfSetObject (T s)).domain (vfSetObject P').domain :=
        ⟨fMap, hf_bij⟩
      rw [rwVolObj_bijection bijTP, hVolProd]

/-! ### Formula for `A_g` and symmetry swap for `A_f` -/

private theorem rwRemark52FormulaLeft (D : NormalCrossingsTubes A g f) :
    ∃ E : Fin D.N → KMuHatVar, ∀ s : ℚ, 0 < s →
      sliceG A g f s = ∑ ν, chiOf S_base (orthantSlice (fun j => (D.a (D.comp ν j) : ℤ))
        (fun j => (D.b (D.comp ν j) : ℤ)) 1 s) • E ν := by
  let Ms (s : ℚ) :=
    milnorSlice (mixedToS (valueRestrict A f (ratPoint s) (isRationalPolyhedralSet_ratPoint s)))
      ((vfMapToS g).restrict (valueRestrict_subset A f (ratPoint s)
        (isRationalPolyhedralSet_ratPoint s)))
  have hMs_mem : ∀ s x, x ∈ (Ms s).carrier ↔
      ∃ a : A, a.val = x ∧ Values.vfValueHom ((f a).val 0) = (ratVal s).val ∧
        rvU ((g a).val 0) = rvU tElem := by
    intro s x
    constructor
    · rintro ⟨⟨y, a, rfl, t, ht, hvt⟩, rfl, hrv⟩
      have hts : t 0 = ratVal s := ht
      rw [hts] at hvt
      exact ⟨a, rfl, hvt.symm, hrv⟩
    · rintro ⟨a, rfl, hvf, hrv⟩
      have ha_vr : a.val ∈ (mixedToS (valueRestrict A f (ratPoint s)
          (isRationalPolyhedralSet_ratPoint s))).carrier :=
        ⟨a, rfl, fun _ => ratVal s, rfl, hvf.symm⟩
      exact ⟨⟨a.val, ha_vr⟩, rfl, hrv⟩
  let S (ν : Fin D.N) (s : ℚ) := (Ms s).inter (mixedToS (D.part ν))
  let bijS (ν : Fin D.N) := sortedTransferMixedBijection definable_S_of_S0 (D.bij ν)
  let T (ν : Fin D.N) (s : ℚ) := (bijS ν).symm.inverseImage (S ν s)
  have hT_mem : ∀ ν s, 0 < s → ∀ p, p ∈ (T ν s).carrier ↔
      ∃ hz : tubeZ p ∈ (D.Z ν).carrier,
        (∀ j, tubeY p j ≠ 0 ∧ 1 < Values.vfValueHom (tubeY p j)) ∧
        rvU ((D.γ ν ⟨_, hz⟩).val 0) * ∏ j, rvU (tubeY p j) ^ D.a (D.comp ν j) = rvU tElem ∧
        (∏ j, Values.vfValueHom (tubeY p j) ^ D.b (D.comp ν j)) = (ratVal s).val := by
    intro ν s _hs p
    constructor
    · rintro ⟨q, rfl, hqS⟩
      have htube : q.val ∈ (D.tube ν).carrier := q.property
      obtain ⟨hz, hy_gt⟩ := (D.mem_tube ν q.val).mp htube
      let x : mixedToS (D.part ν) := (bijS ν).symm.map q
      have hx_bij : ((D.bij ν).map ⟨x.val, x.property⟩).val = q.val := by
        have h1 := rwTransferredMixedBijection_val (D.bij ν) x
        have h2 : ((bijS ν).map x).val = q.val :=
          congrArg Subtype.val ((bijS ν).map.apply_inverse (bijS ν).bijective q)
        exact h1.symm.trans h2
      obtain ⟨a, ha_eq, hvf, hrv⟩ := (hMs_mem s x.val).mp hqS.1
      have ha_sub : a = ⟨x.val, D.part_subset ν x.property⟩ := Subtype.ext ha_eq
      subst ha_sub
      have hz' : tubeZ ((D.bij ν).map ⟨x.val, x.property⟩).val ∈ (D.Z ν).carrier :=
        hx_bij.symm ▸ hz
      have hgeq := D.g_eq ν ⟨x.val, x.property⟩ hz'
      have hfeq := D.f_eq ν ⟨x.val, x.property⟩ hz'
      have hval_f : Values.vfValueHom ((f ⟨x.val, D.part_subset ν x.property⟩).val 0) =
          ∏ j, Values.vfValueHom (tubeY q.val j) ^ D.b (D.comp ν j) := by
        have hv := congrArg Values.vrv hfeq
        rw [RVOperations.vrv_mul, rwVrv_prod] at hv
        change Values.vfValueHom _ = Values.vfValueHom ((D.φ ν ⟨_, hz'⟩).val 0) *
            ∏ j, Values.vrv (rvU (tubeY ((D.bij ν).map ⟨x.val, x.property⟩).val j) ^
              D.b (D.comp ν j)) at hv
        rw [D.φ_unit, one_mul] at hv
        rw [hv, hx_bij]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [rwVrv_pow]
        rfl
      refine ⟨hz, hy_gt, ?_, hval_f.symm.trans hvf⟩
      rw [← hrv, hgeq]
      have hsub : (⟨_, hz'⟩ : D.Z ν) = ⟨_, hz⟩ := Subtype.ext (congrArg tubeZ hx_bij)
      rw [hsub, hx_bij]
    · rintro ⟨hz, hy_gt, hrv, hval_b⟩
      have htube : p ∈ (D.tube ν).carrier := (D.mem_tube ν p).mpr ⟨hz, hy_gt⟩
      let q : mixedToS (D.tube ν) := ⟨p, htube⟩
      let x : mixedToS (D.part ν) := (bijS ν).symm.map q
      have hx_bij : ((D.bij ν).map ⟨x.val, x.property⟩).val = p := by
        have h1 := rwTransferredMixedBijection_val (D.bij ν) x
        have h2 : ((bijS ν).map x).val = p :=
          congrArg Subtype.val ((bijS ν).map.apply_inverse (bijS ν).bijective q)
        exact h1.symm.trans h2
      have hz' : tubeZ ((D.bij ν).map ⟨x.val, x.property⟩).val ∈ (D.Z ν).carrier :=
        hx_bij.symm ▸ hz
      have hsub : (⟨_, hz'⟩ : D.Z ν) = ⟨_, hz⟩ := Subtype.ext (congrArg tubeZ hx_bij)
      have hgeq := D.g_eq ν ⟨x.val, x.property⟩ hz'
      have hfeq := D.f_eq ν ⟨x.val, x.property⟩ hz'
      have hrv_x : rvU ((g ⟨x.val, D.part_subset ν x.property⟩).val 0) = rvU tElem := by
        rw [hgeq, hsub, hx_bij]
        exact hrv
      have hvf_x : Values.vfValueHom ((f ⟨x.val, D.part_subset ν x.property⟩).val 0) =
          (ratVal s).val := by
        have hv := congrArg Values.vrv hfeq
        rw [RVOperations.vrv_mul, rwVrv_prod] at hv
        change Values.vfValueHom _ = Values.vfValueHom ((D.φ ν ⟨_, hz'⟩).val 0) *
            ∏ j, Values.vrv (rvU (tubeY ((D.bij ν).map ⟨x.val, x.property⟩).val j) ^
              D.b (D.comp ν j)) at hv
        rw [D.φ_unit, one_mul, hx_bij] at hv
        rw [hv, ← hval_b]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [rwVrv_pow]
        rfl
      refine ⟨q, rfl, ?_, x.property⟩
      exact (hMs_mem s x.val).mpr ⟨⟨x.val, D.part_subset ν x.property⟩, rfl, hvf_x, hrv_x⟩
  have hstratum : ∀ ν : Fin D.N, ∃ Eν : KMuHatVar, ∀ s : ℚ, 0 < s →
      VolObj (vfSetObject (T ν s)) =
        chiOf S_base (orthantSlice (fun j => (D.a (D.comp ν j) : ℤ))
          (fun j => (D.b (D.comp ν j) : ℤ)) 1 s) • Eν := fun ν =>
    rwTubeStratumFormula (D.Z ν) (D.γ ν) (D.γ_unit ν)
      (fun j => D.a (D.comp ν j)) (fun j => D.b (D.comp ν j)) (T ν) (hT_mem ν)
  choose E hE using hstratum
  refine ⟨E, fun s hs => ?_⟩
  have hdisj : ∀ ν μ : Fin D.N, ν ≠ μ → Disjoint (S ν s).carrier (S μ s).carrier :=
    fun ν μ hne => Set.disjoint_left.mpr fun x hν hμ =>
      Set.disjoint_left.mp (D.disjoint ν μ hne) hν.2 hμ.2
  have hcov : ∀ x, x ∈ (Ms s).carrier ↔ ∃ ν : Fin D.N, x ∈ (S ν s).carrier := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, rfl, hvf, hrv⟩ := (hMs_mem s x).mp hx
      have hgnz : (g a).val 0 ≠ 0 := by
        intro h0
        rw [h0, rwRvU_zero] at hrv
        have hv := congrArg Values.vrv hrv
        rw [RVOperations.vrv_zero] at hv
        change 0 = Values.vfValueHom tElem at hv
        rw [rwVfValueHom_tElem] at hv
        exact (ratVal 1).property (hv.symm.trans Values.infinity_eq_zero.symm)
      have hfnz : (f a).val 0 ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hvf
        exact (ratVal s).property (hvf.symm.trans Values.infinity_eq_zero.symm)
      have hmemU : a.val ∈ ⋃ ν : Fin D.N, (D.part ν).carrier := by
        rw [D.cover]
        exact ⟨a, rfl, hgnz, hfnz⟩
      obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hmemU
      exact ⟨ν, hx, hν⟩
    · rintro ⟨ν, hν⟩
      exact hν.1
  have hsum : sliceG A g f s = ∑ ν : Fin D.N, VolObj (vfSetObject (S ν s)) := by
    change VolObj (vfSetObject (Ms s)) = _
    unfold VolObj
    rw [rwVfClass_finite_partition (vfSetObject (Ms s)) (fun ν => S ν s) hdisj hcov, map_sum]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hsub : (S ν s).carrier ⊆ (mixedToS (D.part ν)).carrier := fun _ h => h.2
  have hbij : GammaGroundBijection (vfSetObject (T ν s)).domain (vfSetObject (S ν s)).domain :=
    (bijS ν).symm.restrictTarget (S ν s) hsub
  rw [← rwVolObj_bijection hbij]
  exact hE ν s hs

private def rwSwapTubes (D : NormalCrossingsTubes A g f) : NormalCrossingsTubes A f g where
  K := D.K
  a := D.b
  b := D.a
  N := D.N
  m := D.m
  k := D.k
  comp := D.comp
  Z := D.Z
  γ := D.φ
  φ := D.γ
  γ_unit := D.φ_unit
  φ_unit := D.γ_unit
  tube := D.tube
  mem_tube := D.mem_tube
  part := D.part
  part_subset := D.part_subset
  disjoint := D.disjoint
  cover := by
    rw [D.cover]
    ext x
    simp only [Set.mem_ofPred_eq, and_comm]
  bij := D.bij
  g_eq := D.f_eq
  f_eq := D.g_eq

private theorem rwConstantOffWalls_mono {X : Type*} {W₁ W₂ : Finset ℚ} (hsub : W₁ ⊆ W₂)
    {F : ℚ → X} (hF : ConstantOffWalls W₁ F) : ConstantOffWalls W₂ F :=
  fun s s' hs hs' hsW hs'W hord =>
    hF s s' hs hs' (fun h => hsW (hsub h)) (fun h => hs'W (hsub h))
      (fun w hw => hord w (hsub hw))

private theorem rwOrthantWalls_subset_walls (D : NormalCrossingsTubes A g f) (ν : Fin D.N) :
    orthantWalls (fun j => D.a (D.comp ν j)) (fun j => D.b (D.comp ν j)) ⊆ D.walls := by
  intro w hw
  simp only [orthantWalls, NormalCrossingsTubes.walls, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨j, hpos, rfl⟩ := hw
  exact ⟨D.comp ν j, hpos, rfl⟩

end ResolutionWallsHelpers

/-- **Remark 5.2, the formulas.** The tube computation gives formulas of the same shape as (5.2):
there are classes `E^g_ν`, `E^f_ν ∈ K^μ̂ Var_ℂ`, independent of `s`, such that for every `s ∈ ℚ⁺`

  `A_g(s) = ∑_ν χ_b{t ∈ Γ_{>0}^{k_ν} : a·t = 1, b·t = s} E^g_ν`,
  `A_f(s) = ∑_ν χ_b{t ∈ Γ_{>0}^{k_ν} : a·t = 1/s, b·t = 1} E^f_ν`,

where `a·t = ∑_j a_{comp ν j} t_j` and `b·t = ∑_j b_{comp ν j} t_j`. -/
theorem remark_5_2_formula (D : NormalCrossingsTubes A g f) :
    ∃ Eg Ef : Fin D.N → KMuHatVar, ∀ s : ℚ, 0 < s →
      sliceG A g f s = ∑ ν, chiOf S_base (orthantSlice (fun j => (D.a (D.comp ν j) : ℤ))
        (fun j => (D.b (D.comp ν j) : ℤ)) 1 s) • Eg ν ∧
      sliceF A g f s = ∑ ν, chiOf S_base (orthantSlice (fun j => (D.a (D.comp ν j) : ℤ))
        (fun j => (D.b (D.comp ν j) : ℤ)) s⁻¹ 1) • Ef ν := by
  obtain ⟨Eg, hEg⟩ := rwRemark52FormulaLeft D
  obtain ⟨Ef, hEf⟩ := rwRemark52FormulaLeft (rwSwapTubes D)
  refine ⟨Eg, Ef, fun s hs => ⟨hEg s hs, ?_⟩⟩
  have hF : sliceF A g f s = sliceG A f g s⁻¹ := rfl
  rw [hF, hEf s⁻¹ (inv_pos.mpr hs)]
  refine Finset.sum_congr rfl fun ν _ => congrArg (· • Ef ν) (congrArg (chiOf S_base) ?_)
  ext t
  simp only [rwSwapTubes, orthantSlice, Set.mem_ofPred_eq]
  tauto

/-- **Remark 5.2 (walls from an embedded resolution).** The walls lie in the set
`{b_i / a_i : a_i b_i > 0}`: `A_g` and `A_f` are constant on each connected component of its
complement in `ℚ⁺`. -/
theorem remark_5_2 (D : NormalCrossingsTubes A g f) : IsSliceWallSet A g f D.walls := by
  obtain ⟨Eg, Ef, hform⟩ := remark_5_2_formula D
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [NormalCrossingsTubes.walls, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw
    obtain ⟨i, hpos, rfl⟩ := hw
    have ha : 0 < (D.a i : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hpos)
    have hb : 0 < (D.b i : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hpos)
    exact div_pos hb ha
  · intro s s' hs hs' hsW hs'W hord
    rw [(hform s hs).1, (hform s' hs').1]
    refine Finset.sum_congr rfl fun ν _ => congrArg (· • Eg ν) ?_
    exact rwConstantOffWalls_mono (rwOrthantWalls_subset_walls D ν)
      (orthantSlice_chi_constant _ _) s s' hs hs' hsW hs'W hord
  · intro s s' hs hs' hsW hs'W hord
    rw [(hform s hs).2, (hform s' hs').2]
    refine Finset.sum_congr rfl fun ν _ => congrArg (· • Ef ν) ?_
    exact rwConstantOffWalls_mono (rwOrthantWalls_subset_walls D ν)
      (orthantSlice_inv_chi_constant _ _) s s' hs hs' hsW hs'W hord

end AllExponent.Section5
