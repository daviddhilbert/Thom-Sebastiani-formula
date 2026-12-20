import AllExponentSection6
import «section 2».DefinableVFInverse

/-! # Section 7: common definitions

Throughout, `A ⊆ VF^n` and `g, f : A → VF` are definable over `ℂ` (in the paper, the tube `𝒳` and
the functions `g`, `f`). A slope `q ∈ ℚ⁺` is written `q = p/r` in lowest terms, with `p = |q.num|`
and `r = q.den`, as in Section 5 (`omegaSet`). For positive integers `N`, `M`, the slope is
`q = N/M` and `d = gcd(N, M)`, so that `N = dp` and `M = dr`.

* `equalSlice A g f N M`: the slice `N v(g) = M v(f) = 1` of `A` (over `𝕊₀`), with the maps
  `g^N` and `f^M` on it (`gPowSlice`, `fPowSlice`), both of value `1`.
* **Definition 7.1** (`angularInputB`): `B_{N,M} = ∫^ac[{N v(g) = M v(f) = 1}, (rv(g^N), rv(f^M))]`.
* `ratioMap A g f q`: the function `U = f^r / g^p` (with `0⁻¹ = 0`, so that `U` is the paper's `U`
  on `{g ≠ 0}`).
* **Definition 7.2** (`ySet`, `dq`): `Y^γ_q(c) = {gf ≠ 0, p v(g) = r v(f) = γ, rv(U) = c}` (over
  `𝕊₀`) and `D_q(c) = Vol(Y^1_q(c))`.
* `radialSet A g f q c I`: `{gf ≠ 0, rv(U) = c, p v(g) ∈ I}` for a rational polyhedral `I ⊆ Γ`
  (the set of Lemma 7.3 (a)).
* **Definition 7.4** (`contactSet`, `contactMap`, `contactClass`, `negOneRoots`, `contactTerm`):
  the contact class `C_q(c; m) = 𝒮_{g^m (U − c)}([g ≠ 0, v(U − c) > 0])` and the contact term
  `K_q(d) = ∑_{c^d = −1} (C_q(c; dp) + D_q(c))`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section7

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6

/-! ## Elementary definable operations and sets on `VF` -/

private theorem vfValues_preimage_definableS7 {m : ℕ} {S : Set 𝕌}
    (R : Set (Fin m → 𝕌)) (hR : S.Definable LRV R) :
    (rawVFSpace (M := 𝕌) m).Definable S {p | vfValues p ∈ R} := by
  let P := rawVFSpace (M := 𝕌) m
  change S.Definable LRV (P.preimage {p | vfValues p ∈ R})
  convert (P.definable_domain S).inter hR using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R at hzR
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z :=
      SpecialTransformations.DefinableGeometry.Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact ⟨hz, hcode ▸ hzR⟩
  · rintro ⟨hz, hzR⟩
    refine ⟨hz, ?_⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z :=
      SpecialTransformations.DefinableGeometry.Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact hcode.symm ▸ hzR

private def vfMulMapS7 (S : Set 𝕌) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 2) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 2
  let Q := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : Q.Carrier := fun _ => x 0 * x 1
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFMul (z 0) (z 1)
  have hF : S.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfMul)).comp
      (show S.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 0, z 1]) from by
        intro j
        fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change iVFMul (vfValues (P.decode c) 0) (vfValues (P.decode c) 1) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

private def vfInvMapS7 (S : Set 𝕌) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : P.Carrier := fun _ => (x 0)⁻¹
  let F (z : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => DiamondIntegral.Section2.rawVFInverse (z 0)
  have hF : S.DefinableMap LRV F := fun _ =>
    DiamondIntegral.Section2.rawVFInverse_definable S (0 : Fin 1)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change ((P.decode c 0)⁻¹).val = F c.val i
    rw [← DiamondIntegral.Section2.rawVFInverse_vf (P.decode c 0)]
    change DiamondIntegral.Section2.rawVFInverse (vfValues (P.decode c) 0) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

private def vfSubConstMapS7 (c : ℂ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real) := by
  let P := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : P.Carrier := fun _ => x 0 - cVF c
  let F (z : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFAdd (z 0) (cVF (-c)).val
  have hF : C_base.real.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfAdd)).comp
      (show C_base.real.DefinableMap LRV (fun z : Fin 1 → 𝕌 => ![z 0, (cVF (-c)).val]) from by
        intro j
        fin_cases j
        · exact Set.DefinableFun.proj LRV
        · exact LRV.definableFun_const _
            (DiamondIntegral.Section8.Remark815.CC_complex ambient (-c)))
  have hcode (x : P.domain) : vfValues (f (P.decode x)) = F x.val := by
    funext i
    let y : Fin 1 → VFU := P.decode x
    have hsub : y 0 - cVF c = y 0 + cVF (-c) := by
      simp [sub_eq_add_neg, cVF]
    change (y 0 - cVF c).val = F x.val i
    rw [hsub]
    change iVFAdd (vfValues (P.decode x) 0) (cVF (-c)).val = F x.val i
    rw [vfValues_decode x]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun x => ⟨f (P.decode x), hcode x⟩)
    (fun x => vfValues_injective ((vfValues_decode _).trans (hcode x).symm))

private def pairMapC {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2)) :=
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  append.comp (h₁.pair h₂)

private def mulMapC {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let mul := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfMulMapS7 C_base.real) (fun _ => Set.mem_univ _)
  mul.comp (pairMapC h₁ h₂)

private def invMapC {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let inv := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfInvMapS7 C_base.real) (fun _ => Set.mem_univ _)
  inv.comp h

private def subConstMapC {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let sub := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfSubConstMapS7 c) (fun _ => Set.mem_univ _)
  sub.comp h

private theorem nonzeroLocusC_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ (h a).val 0 ≠ 0} := by
  apply (D.definable.inter (zeroLocusC_definable D h).compl).congr
  intro x
  constructor
  · rintro ⟨hx, hnz⟩
    exact ⟨⟨x, hx⟩, rfl, fun h0 => hnz ⟨⟨x, hx⟩, rfl, h0⟩⟩
  · rintro ⟨a, rfl, hnz⟩
    refine ⟨a.property, ?_⟩
    rintro ⟨a', ha', h0⟩
    have heq : a' = a := Subtype.ext ha'
    exact hnz (heq ▸ h0)

private theorem rvEqConstC_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ rvU ((h a).val 0) = rvU (cVF c)} := by
  have hc_const : C_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (cVF c).val) :=
    LRV.definableFun_const _
      (DiamondIntegral.Section8.Remark815.CC_complex ambient c)
  have hrv_const : C_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => iRv (cVF c).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => ![(cVF c).val]) from by
        intro j
        fin_cases j
        exact hc_const)
  have hR : C_base.real.Definable LRV {z : Fin 1 → 𝕌 | iRv (z 0) = iRv (cVF c).val} := by
    convert (DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real (0 : Fin 1)).ofPred_eq
      hrv_const using 1
  have hT : GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
      {y : Fin 1 → VFU | rvU (y 0) = rvU (cVF c)} := by
    refine GammaGroundDefinable.of_real ?_
    convert vfValues_preimage_definableS7 _ hR using 1
    ext y
    exact Subtype.ext_iff
  exact h.definable_preimage hT

private theorem valGtOneC_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ 1 < Values.vfValueHom ((h a).val 0)} := by
  have hone : C_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => iRv (1 : VFU).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => ![(1 : VFU).val]) from by
        intro j
        fin_cases j
        exact (Set.DefinableFun.of_empty
          (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfOne)).comp
          (show C_base.real.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => Fin.elim0) from fun k => k.elim0))
  let F (z : Fin 1 → 𝕌) : Fin 2 → 𝕌 := ![iRv (z 0), iRv (1 : VFU).val]
  have hF : C_base.real.DefinableMap LRV F := by
    intro i
    fin_cases i
    · exact DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real (0 : Fin 1)
    · exact hone
  have hR : C_base.real.Definable LRV {z : Fin 1 → 𝕌 | ¬ iLe (iRv (z 0)) (iRv (1 : VFU).val)} :=
    ((raw_le_definable C_base.real).preimage_map hF).compl
  have hT : GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
      {y : Fin 1 → VFU | 1 < Values.vfValueHom (y 0)} := by
    refine GammaGroundDefinable.of_real ?_
    convert vfValues_preimage_definableS7 _ hR using 1
    ext y
    change 1 < Values.vfValueHom (y 0) ↔ ¬ iLe (iRv (y 0).val) (iRv (1 : VFU).val)
    rw [← Values.vfValueHom.map_one, ← not_le]
    exact not_congr (Values.vrv_le_iff (CanonicalRV.encodedRv (y 0)) (CanonicalRV.encodedRv (1 : VFU)))
  exact h.definable_preimage hT

private theorem valueEqRat_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (γ : ℚ) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ Values.vfValueHom ((h a).val 0) = (ratVal γ).val} := by
  apply (valueRestrict_definable (setCToS0 D) (mapCToS0 h) (ratPoint γ)
    (isRationalPolyhedralSet_ratPoint γ)).congr
  intro x
  constructor
  · rintro ⟨a, rfl, s, hs, he⟩
    have hs0 : s 0 = ratVal γ := hs
    refine ⟨⟨a.val, a.property⟩, rfl, ?_⟩
    rw [← mapCToS0_apply h a, ← he, hs0]
  · rintro ⟨a, rfl, he⟩
    exact ⟨⟨a.val, a.property⟩, rfl, fun _ => ratVal γ, rfl, he.symm⟩

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ## The slice `N v(g) = M v(f) = 1` and Definition 7.1 -/

/-- The set `{x ∈ A : v(g(x)^N) = v(f(x)^M) = v(t)}` is definable over `𝕊₀`. -/
theorem equalSlice_definable (N M : ℕ+) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧
        Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
        Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem} := by
  have hg := valueEqRat_definable A (powMap g N) 1
  have hf := valueEqRat_definable A (powMap f M) 1
  have ht : (ratVal 1).val = Values.vfValueHom tElem := by
    rw [ratVal_one, DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val]
  apply (hg.inter hf).congr
  intro x
  constructor
  · rintro ⟨⟨a, rfl, hga⟩, ⟨a', ha', hfa⟩⟩
    have ha'eq : a' = a := Subtype.ext ha'
    exact ⟨a, rfl, ht ▸ hga, ht ▸ (ha'eq ▸ hfa)⟩
  · rintro ⟨a, rfl, hga, hfa⟩
    exact ⟨⟨a, rfl, ht.symm ▸ hga⟩, ⟨a, rfl, ht.symm ▸ hfa⟩⟩

/-- The slice `N v(g) = M v(f) = 1` of `A`, that is, `{x ∈ A : v(g(x)^N) = v(f(x)^M) = v(t)}`,
regarded over `𝕊₀` (the value `v(t) = 1` is a rational value). -/
def equalSlice (N M : ℕ+) : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧
    Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = Values.vfValueHom tElem ∧
    Values.vfValueHom ((f a).val 0 ^ (M : ℕ)) = Values.vfValueHom tElem}
  definable := equalSlice_definable A g f N M

theorem equalSlice_subset (N M : ℕ+) : (equalSlice A g f N M).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- The map `g^N` on the slice `N v(g) = M v(f) = 1`, regarded over `𝕊₀`. -/
def gPowSlice (N M : ℕ+) :
    GammaGroundMap (equalSlice A g f N M) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
  (mapCToS0 (powMap g N)).restrict (equalSlice_subset A g f N M)

/-- The map `f^M` on the slice `N v(g) = M v(f) = 1`, regarded over `𝕊₀`. -/
def fPowSlice (N M : ℕ+) :
    GammaGroundMap (equalSlice A g f N M) (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
  (mapCToS0 (powMap f M)).restrict (equalSlice_subset A g f N M)

/-- `v(g^N) = 1` on the slice. -/
theorem gPowSlice_value (N M : ℕ+) (x : equalSlice A g f N M) :
    Values.vfValueHom ((gPowSlice A g f N M x).val 0) = Values.vfValueHom tElem := by
  obtain ⟨a, ha, hg, _⟩ := x.property
  have heq : (⟨x.val, equalSlice_subset A g f N M x.property⟩ : A) = a := Subtype.ext ha.symm
  change Values.vfValueHom ((g ⟨x.val, equalSlice_subset A g f N M x.property⟩).val 0 ^ (N : ℕ)) =
    Values.vfValueHom tElem
  rw [heq]
  exact hg

/-- `v(f^M) = 1` on the slice. -/
theorem fPowSlice_value (N M : ℕ+) (x : equalSlice A g f N M) :
    Values.vfValueHom ((fPowSlice A g f N M x).val 0) = Values.vfValueHom tElem := by
  obtain ⟨a, ha, _, hf⟩ := x.property
  have heq : (⟨x.val, equalSlice_subset A g f N M x.property⟩ : A) = a := Subtype.ext ha.symm
  change Values.vfValueHom ((f ⟨x.val, equalSlice_subset A g f N M x.property⟩).val 0 ^ (M : ℕ)) =
    Values.vfValueHom tElem
  rw [heq]
  exact hf

/-- **Definition 7.1 (the classes `B_{N,M}`).**
`B_{N,M} = ∫^ac[{x ∈ A : N v(g) = M v(f) = 1}, (rv(g^N), rv(f^M))] ∈ K RV^ac_{(1,1)}[*] / (P − 1)`, the
angular class (Section 4, `intAc`) of the slice `N v(g) = M v(f) = 1` with both leading terms as
labels. -/
def angularInputB (N M : ℕ+) : KLabelledRVModP (labelSpace WeightSeq.oneOne) :=
  intAc (pairLeadingTermMap (gPowSlice A g f N M) (fPowSlice A g f N M)
    (gPowSlice_value A g f N M) (fPowSlice_value A g f N M))

/-! ## The function `U = f^r / g^p` and Definition 7.2 -/

/-- The graph of `x ↦ f(x)^r (g(x)^p)⁻¹` is definable over `ℂ`. -/
theorem ratioMap_graph_definable (q : ℚ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧
        (fun _ : Fin 1 => (f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) = z.2} := by
  exact (mulMapC (powMap f q.den) (invMapC (powMap g q.num.natAbs))).graph_definable

/-- The function `U = f^r / g^p : A → VF` for the slope `q = p/r` (`p = |q.num|`, `r = q.den`),
with the convention `0⁻¹ = 0`; on `{g ≠ 0}` it is the paper's `U`. -/
def ratioMap (q : ℚ) : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹, Set.mem_univ _⟩
  graph_definable := ratioMap_graph_definable A g f q

/-- The set `Y^γ_q(c)` is definable over `𝕊₀`. -/
theorem ySet_definable (q : ℚ) (c : ℂ) (γ : ℚ) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
        Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) = (ratVal γ).val ∧
        Values.vfValueHom ((f a).val 0 ^ q.den) = (ratVal γ).val ∧
        rvU ((ratioMap A g f q a).val 0) = rvU (cVF c)} := by
  have hgnz := (nonzeroLocusC_definable A g).monoBase C_base_real_subset_S0 C_base_gamma_subset_S0
  have hfnz := (nonzeroLocusC_definable A f).monoBase C_base_real_subset_S0 C_base_gamma_subset_S0
  have hgv := valueEqRat_definable A (powMap g q.num.natAbs) γ
  have hfv := valueEqRat_definable A (powMap f q.den) γ
  have hrv := (rvEqConstC_definable A (ratioMap A g f q) c).monoBase
    C_base_real_subset_S0 C_base_gamma_subset_S0
  apply ((((hgnz.inter hfnz).inter hgv).inter hfv).inter hrv).congr
  intro x
  constructor
  · rintro ⟨⟨⟨⟨⟨a, rfl, h1⟩, ⟨a2, ha2, h2⟩⟩, ⟨a3, ha3, h3⟩⟩, ⟨a4, ha4, h4⟩⟩, ⟨a5, ha5, h5⟩⟩
    have ha2eq : a2 = a := Subtype.ext ha2
    have ha3eq : a3 = a := Subtype.ext ha3
    have ha4eq : a4 = a := Subtype.ext ha4
    have ha5eq : a5 = a := Subtype.ext ha5
    exact ⟨a, rfl, h1, ha2eq ▸ h2, ha3eq ▸ h3, ha4eq ▸ h4, ha5eq ▸ h5⟩
  · rintro ⟨a, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨⟨a, rfl, h1⟩, ⟨a, rfl, h2⟩⟩, ⟨a, rfl, h3⟩⟩, ⟨a, rfl, h4⟩⟩, ⟨a, rfl, h5⟩⟩

/-- **Definition 7.2 (`Y^γ_q(c)`).** For `c ∈ ℂ^×` and `γ ∈ ℚ⁺`,
`Y^γ_q(c) = {x ∈ A : g(x) f(x) ≠ 0, p v(g(x)) = r v(f(x)) = γ, rv(U(x)) = c}`, regarded over `𝕊₀`
(`p v(g) = γ` is written `v(g^p) = γ`). -/
def ySet (q : ℚ) (c : ℂ) (γ : ℚ) : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
    Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) = (ratVal γ).val ∧
    Values.vfValueHom ((f a).val 0 ^ q.den) = (ratVal γ).val ∧
    rvU ((ratioMap A g f q a).val 0) = rvU (cVF c)}
  definable := ySet_definable A g f q c γ

/-- **Definition 7.2 (`D_q`).** `D_q(c) = Vol(Y_q(c))`, where `Y_q(c) = Y^1_q(c)`. -/
def dq (q : ℚ) (c : ℂ) : KMuHatVar :=
  VolObj (vfSetObject (mixedToS (ySet A g f q c 1)))

/-- The set `{x ∈ A : gf ≠ 0, rv(U) = c, p v(g) ∈ I}` is definable over `𝕊₀`, for a rational
polyhedral set `I ⊆ Γ`. -/
theorem radialSet_definable (q : ℚ) (c : ℂ) (I : Set (Fin 1 → GammaU))
    (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
        rvU ((ratioMap A g f q a).val 0) = rvU (cVF c) ∧
        ∃ s ∈ I, (s 0).val = Values.vfValueHom ((g a).val 0 ^ q.num.natAbs)} := by
  have hgnz := (nonzeroLocusC_definable A g).monoBase C_base_real_subset_S0 C_base_gamma_subset_S0
  have hfnz := (nonzeroLocusC_definable A f).monoBase C_base_real_subset_S0 C_base_gamma_subset_S0
  have hrv := (rvEqConstC_definable A (ratioMap A g f q) c).monoBase
    C_base_real_subset_S0 C_base_gamma_subset_S0
  have hval := valueRestrict_definable (setCToS0 A) (mapCToS0 (powMap g q.num.natAbs)) I hI
  apply (((hgnz.inter hfnz).inter hrv).inter hval).congr
  intro x
  constructor
  · rintro ⟨⟨⟨⟨a, rfl, h1⟩, ⟨a2, ha2, h2⟩⟩, ⟨a3, ha3, h3⟩⟩, ⟨a4, ha4, h4⟩⟩
    have ha2eq : a2 = a := Subtype.ext ha2
    have ha3eq : a3 = a := Subtype.ext ha3
    have ha4eq : a4 = ⟨a.val, a.property⟩ := Subtype.ext ha4
    rw [ha4eq, mapCToS0_apply] at h4
    exact ⟨a, rfl, h1, ha2eq ▸ h2, ha3eq ▸ h3, h4⟩
  · rintro ⟨a, rfl, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨a, rfl, h1⟩, ⟨a, rfl, h2⟩⟩, ⟨a, rfl, h3⟩⟩, ⟨⟨a.val, a.property⟩, rfl, h4⟩⟩

/-- The set `{x ∈ A : g(x) f(x) ≠ 0, rv(U(x)) = c, p v(g(x)) ∈ I}` of Lemma 7.3 (a), for a rational
polyhedral set `I ⊆ Γ`, regarded over `𝕊₀`. -/
def radialSet (q : ℚ) (c : ℂ) (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
    rvU ((ratioMap A g f q a).val 0) = rvU (cVF c) ∧
    ∃ s ∈ I, (s 0).val = Values.vfValueHom ((g a).val 0 ^ q.num.natAbs)}
  definable := radialSet_definable A g f q c I hI

/-! ## Definition 7.4 -/

/-- The set `{x ∈ A : g(x) ≠ 0, v(U(x) − c) > 0}` is definable over `ℂ`. -/
theorem contactSet_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧
        1 < Values.vfValueHom ((ratioMap A g f q a).val 0 - cVF c)} := by
  have hgnz := nonzeroLocusC_definable A g
  have hgt := valGtOneC_definable A (subConstMapC (ratioMap A g f q) c)
  apply (hgnz.inter hgt).congr
  intro x
  constructor
  · rintro ⟨⟨a, rfl, h1⟩, ⟨a2, ha2, h2⟩⟩
    have ha2eq : a2 = a := Subtype.ext ha2
    exact ⟨a, rfl, h1, ha2eq ▸ h2⟩
  · rintro ⟨a, rfl, h1, h2⟩
    exact ⟨⟨a, rfl, h1⟩, ⟨a, rfl, h2⟩⟩

/-- The domain `{x ∈ A : g(x) ≠ 0, v(U(x) − c) > 0}` of the contact class (with `v(0) = ∞`, so the
points where `U = c` belong to it). -/
def contactSet (q : ℚ) (c : ℂ) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧
    1 < Values.vfValueHom ((ratioMap A g f q a).val 0 - cVF c)}
  definable := contactSet_definable A g f q c

theorem contactSet_subset (q : ℚ) (c : ℂ) : (contactSet A g f q c).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- The graph of `x ↦ g(x)^m (U(x) − c)` is definable over `ℂ`. -/
theorem contactMap_graph_definable (q : ℚ) (c : ℂ) (m : ℕ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧
        (fun _ : Fin 1 => (g a).val 0 ^ m * ((ratioMap A g f q a).val 0 - cVF c)) = z.2} := by
  exact (mulMapC (powMap g m) (subConstMapC (ratioMap A g f q) c)).graph_definable

/-- The function `g^m (U − c) : A → VF`. -/
def contactMap (q : ℚ) (c : ℂ) (m : ℕ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (g a).val 0 ^ m * ((ratioMap A g f q a).val 0 - cVF c), Set.mem_univ _⟩
  graph_definable := contactMap_graph_definable A g f q c m

/-- **Definition 7.4 (the contact class).** For `c ∈ ℂ^×` and `m ∈ ℤ⁺`,
`C_q(c; m) = 𝒮_{g^m (U − c)}([g ≠ 0, v(U − c) > 0])`. -/
def contactClass (q : ℚ) (c : ℂ) (m : ℕ) : KMuHatVar :=
  milnorOpC (contactSet A g f q c) ((contactMap A g f q c m).restrict (contactSet_subset A g f q c))

/-- The set `{c ∈ ℂ : c^d = −1}` of the `d`-th roots of `−1`. -/
def negOneRoots (d : ℕ) : Finset ℂ := (Polynomial.nthRoots d (-1 : ℂ)).toFinset

/-- **Definition 7.4 (the contact term).** `K_q(d) = ∑_{c^d = −1} (C_q(c; dp) + D_q(c))`. -/
def contactTerm (q : ℚ) (d : ℕ) : KMuHatVar :=
  ∑ c ∈ negOneRoots d, (contactClass A g f q c (d * q.num.natAbs) + dq A g f q c)

end AllExponent.Section7
