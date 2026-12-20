import AllExponentSection4.Prepared
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVFinitePartitions
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundEmptyBijections
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions
import FubiniTheorems.Prerequisites.Grothendieck.RVUnitRectangularMonomials
import FubiniTheorems.Fubini.NativeSortedGroundTransfer
import FubiniTheorems.Fubini.NativeRVGroundTransfer

/-! # Section 4.2: scalar invariance (Lemma 4.4)

For `A ⊆ VF^n` and `H : A → VF` definable over `𝕊₀ = ℂ ∪ ℚ` and `λ ∈ ℂ^×`,
`Vol({x ∈ A : rv(H(x)) = λ rv(t)}) = 𝒮_H([A])` (`lemma_4_4`). As the paper says at the start of
Section 4, this holds for every `A ⊆ VF^n` definable over `𝕊₀`. -/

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
open DiamondIntegral DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2
open AllExponent.Section3 (monomial RVU vrv residueTorus sharp C_base
  IsRelOpenRatPolyhedron HomogeneousPiece zeroExtend zeroExtend_apply_emb
  zeroExtend_apply_of_notMem zeroExtend_injective graphSet0
  paramMixedSpace paramRVSpace RVFamily LabelledLiftPiece lemma_3_2 lemma_3_3_RV0_rational)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ## Valuation, polyhedral, and primitive-vector helpers -/

private theorem vrv_rvScalarT {c : ℂ} (hc : c ≠ 0) :
    Values.vrv (rvScalarT c) = (ratVal 1).val := by
  change Values.vfValueHom (cVF c * tElem) = (ratVal 1).val
  rw [map_mul, Milnor.complex_value ambient c hc, one_mul, Milnor.value_tN ambient, ratVal_one]

private theorem rvScalarT_ne_zero {c : ℂ} (hc : c ≠ 0) : rvScalarT c ≠ 0 := by
  intro hz
  have hval : (rvScalarT c).val = iRVZero := (congrArg Subtype.val hz).trans RVOperations.zero_val
  exact (ratVal 1).property ((vrv_rvScalarT hc).symm.trans ((Values.vrv_eq_infinity_iff _).mpr hval))

private theorem vrv_eq_ratVal_one_of_eq_rvScalarT {u : RVU} {c : ℂ} (hc : c ≠ 0)
    (h : (u : RV0U) = rvScalarT c) : vrv u = ratVal 1 := by
  apply Subtype.ext
  change Values.vrv (u : RV0U) = (ratVal 1).val
  rw [h, vrv_rvScalarT hc]

private theorem rvScalarT_singleton_definable (c : ℂ) :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => rvScalarT c} := by
  have hc : (cVF c).val ∈ S_base.real :=
    Remark815.CC_sub_real ambient (Remark815.CC_complex ambient c)
  have hct : (cVF c * tElem).val ∈ S_base.real :=
    ambient.G.real.fun_mem Fn.vfMul ![(cVF c).val, tElem.val] (by
      intro i
      fin_cases i
      · exact hc
      · exact Milnor.tN_mem ambient)
  have hrv : (rvScalarT c).val ∈ S_base.real :=
    ambient.G.real.fun_mem Fn.rvMap ![(cVF c * tElem).val] (by
      intro i
      fin_cases i
      exact hct)
  have hconst : S_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (rvScalarT c).val) :=
    LRV.definableFun_const _ hrv
  have hR : S_base.real.Definable LRV {z : Fin 1 → 𝕌 | z 0 = (rvScalarT c).val} :=
    (Set.DefinableFun.proj LRV (i := (0 : Fin 1))).ofPred_eq hconst
  apply GammaGroundDefinable.of_real
  change S_base.real.Definable LRV
    ((rawRVSpace (M := 𝕌) 1).preimage {fun _ : Fin 1 => rvScalarT c})
  convert ((rawRVSpace (M := 𝕌) 1).definable_domain S_base.real).inter hR using 1
  ext (z : Fin 1 → 𝕌)
  have hdecode (hz : z ∈ (rawRVSpace (M := 𝕌) 1).domain) :
      (rawRVSpace (M := 𝕌) 1).decode ⟨z, hz⟩ = (fun _ : Fin 1 => rvScalarT c) ↔
        z (0 : Fin 1) = (rvScalarT c).val := by
    have hcode : rvValues ((rawRVSpace (M := 𝕌) 1).decode ⟨z, hz⟩) = z :=
      Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    constructor
    · intro h
      have h0 : rvValues ((rawRVSpace (M := 𝕌) 1).decode ⟨z, hz⟩) (0 : Fin 1) = z (0 : Fin 1) :=
        congrFun hcode 0
      rw [← h0, h]
      rfl
    · intro h0
      funext i
      fin_cases i
      apply Subtype.ext
      change rvValues ((rawRVSpace (M := 𝕌) 1).decode ⟨z, hz⟩) 0 = (rvScalarT c).val
      rw [hcode, h0]
  exact ⟨fun ⟨hz, he⟩ => ⟨hz, (hdecode hz).mp he⟩,
    fun ⟨hz, he⟩ => ⟨hz, (hdecode hz).mpr he⟩⟩

private theorem ratVal_one_ne_one : ratVal 1 ≠ 1 := by
  rw [ratVal_one]
  exact ne_of_gt (one_lt_uniformizerValue ambient)

private theorem ratVal_neg (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  apply ι_injective
  rw [ι_qpow, ι_inv, ι_qpow]
  exact neg_smul q (ι tVal)

private theorem append_last_one {α : Type*} {m : ℕ} (u : Fin m → α) (v : Fin 1 → α) :
    Fin.append u v (Fin.last m) = v 0 := by
  have hl : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
  rw [hl, Fin.append_right]

private theorem monomial_zero {G : Type*} [CommGroup G] {k : ℕ} (s : Fin k → G) :
    monomial s 0 = 1 := by
  simp [monomial]

private theorem monomial_neg {G : Type*} [CommGroup G] {k : ℕ} (s : Fin k → G) (a : Fin k → ℤ) :
    monomial s (-a) = (monomial s a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem monomial_map {G H : Type*} [CommGroup G] [CommGroup H] {k : ℕ}
    (f : G →* H) (x : Fin k → G) (a : Fin k → ℤ) :
    f (monomial x a) = monomial (fun i => f (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem relOpenRatPolyhedron_inter_eq_isRationalPolyhedralSet {k : ℕ}
    {D : Set (Fin k → GammaU)} (hD : IsRelOpenRatPolyhedron D) (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet {s | s ∈ D ∧ monomial s a = ratVal q} := by
  rcases hD with ⟨_, E₀, I, hDEI⟩
  let E : Finset ((Fin k → ℤ) × ℚ) := insert (a, q) E₀
  let eL := E.toList
  let iL := I.toList
  let m1 := eL.length
  let m2 := iL.length
  let N := m1 + m1 + m2
  let coeff : Fin N → Fin k → ℤ := fun idx =>
    if h1 : idx.val < m1 then (eL[idx.val]'h1).1
    else if h2 : idx.val < m1 + m1 then -((eL[idx.val - m1]'(by omega)).1)
    else (iL[idx.val - (m1 + m1)]'(by omega)).1
  let rhs : Fin N → ℚ := fun idx =>
    if h1 : idx.val < m1 then (eL[idx.val]'h1).2
    else if h2 : idx.val < m1 + m1 then -((eL[idx.val - m1]'(by omega)).2)
    else (iL[idx.val - (m1 + m1)]'(by omega)).2
  let β : (Fin N → Bool) → Bool := fun v =>
    (List.finRange N).all (fun idx => if idx.val < m1 + m1 then v idx else !v idx)
  refine ⟨N, coeff, rhs, β, ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, hDEI, β, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨hE₀, hI⟩, haq⟩ idx
    have hE : ∀ p ∈ E, monomial s p.1 = ratVal p.2 := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp₀
      · exact haq
      · exact hE₀ p hp₀
    by_cases h1 : idx.val < m1
    · have h12 : idx.val < m1 + m1 := by omega
      simp only [h12, ↓reduceIte, decide_eq_true_eq, ratHalfspace, Set.mem_ofPred_eq, coeff, rhs, h1,
        ↓reduceDIte]
      have hmem : eL[idx.val]'h1 ∈ E := Finset.mem_toList.mp (List.getElem_mem _)
      exact le_of_eq (hE _ hmem)
    · by_cases h2 : idx.val < m1 + m1
      · simp only [h2, ↓reduceIte, decide_eq_true_eq, ratHalfspace, Set.mem_ofPred_eq, coeff, rhs, h1,
          ↓reduceDIte, monomial_neg, ratVal_neg, inv_le_inv_iff]
        have hmem : eL[idx.val - m1]'(by omega) ∈ E := Finset.mem_toList.mp (List.getElem_mem _)
        exact le_of_eq (hE _ hmem).symm
      · simp only [h2, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, ratHalfspace,
          Set.mem_ofPred_eq, coeff, rhs, h1, ↓reduceDIte, not_le]
        have hmem : iL[idx.val - (m1 + m1)]'(by omega) ∈ I := Finset.mem_toList.mp (List.getElem_mem _)
        exact hI _ hmem
  · intro hall
    have hE : ∀ p ∈ E, monomial s p.1 = ratVal p.2 := by
      intro p hp
      have hpL : p ∈ eL := Finset.mem_toList.mpr hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpL
      have hle1 := hall ⟨j, by omega⟩
      have hle2 := hall ⟨m1 + j, by omega⟩
      have hj1 : j < m1 := hj
      have hj12 : j < m1 + m1 := by omega
      have hmj1 : ¬ (m1 + j < m1) := by omega
      have hmj2 : m1 + j < m1 + m1 := by omega
      simp only [hj12, ↓reduceIte, decide_eq_true_eq, ratHalfspace, Set.mem_ofPred_eq, coeff, rhs,
        hj1, ↓reduceDIte] at hle1
      simp only [hmj2, ↓reduceIte, decide_eq_true_eq, ratHalfspace, Set.mem_ofPred_eq, coeff, rhs,
        hmj1, ↓reduceDIte, Nat.add_sub_cancel_left, monomial_neg, ratVal_neg, inv_le_inv_iff] at hle2
      exact le_antisymm hle1 hle2
    have hI : ∀ p ∈ I, ratVal p.2 < monomial s p.1 := by
      intro p hp
      have hpL : p ∈ iL := Finset.mem_toList.mpr hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpL
      have hlt := hall ⟨m1 + m1 + j, by omega⟩
      have h1 : ¬ (m1 + m1 + j < m1) := by omega
      have h2 : ¬ (m1 + m1 + j < m1 + m1) := by omega
      simp only [h2, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, ratHalfspace,
        Set.mem_ofPred_eq, coeff, rhs, h1, ↓reduceDIte, Nat.add_sub_cancel_left, not_le] at hlt
      exact hlt
    exact ⟨⟨fun p hp => hE p (Finset.mem_insert_of_mem hp), hI⟩, hE (a, q) (Finset.mem_insert_self _ _)⟩

private theorem exists_primitive_factor {k : ℕ} (a : Fin k → ℤ) (ha : a ≠ 0) :
    ∃ (e : ℕ+) (a₀ : Fin k → ℤ), a = (e : ℤ) • a₀ ∧ IsPrimitiveVector a₀ := by
  let d : ℕ := Finset.univ.gcd (fun i : Fin k => (a i).natAbs)
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply ha
    funext i
    have hdiv : (a i).natAbs = 0 := by
      have h : d ∣ (a i).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs)
      rw [hd0] at h
      exact zero_dvd_iff.mp h
    exact Int.natAbs_eq_zero.mp hdiv
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  let e : ℕ+ := ⟨d, hd_pos⟩
  let a₀ : Fin k → ℤ := fun i => a i / (d : ℤ)
  refine ⟨e, a₀, ?_, ?_⟩
  · funext i
    change a i = (d : ℤ) * (a i / (d : ℤ))
    have hdvd : (d : ℤ) ∣ a i :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs))
    exact (Int.mul_ediv_cancel' hdvd).symm
  · intro N b hb
    have hdvd : d * N.natAbs ∣ d := by
      apply Finset.dvd_gcd
      intro i _
      have hai : a i = (d : ℤ) * (N * b i) := by
        have h1 : (d : ℤ) ∣ a i :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs))
        have h2 : a₀ i = N * b i := congrFun hb i
        calc a i = (d : ℤ) * a₀ i := (Int.mul_ediv_cancel' h1).symm
          _ = (d : ℤ) * (N * b i) := by rw [h2]
      have hmul : (a i).natAbs = (d * N.natAbs) * (b i).natAbs := by
        rw [hai, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
      exact ⟨(b i).natAbs, hmul⟩
    have hN1 : N.natAbs ∣ 1 := by
      have hdvd' : d * N.natAbs ∣ d * 1 := by simpa only [mul_one] using hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd'
    have hNeq : N.natAbs = 1 := Nat.dvd_one.mp hN1
    exact Int.natAbs_eq_iff.mp hNeq

/-! ## Definable space and base-transfer helpers -/

private def insertZeroVF (S : Set 𝕌) (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q S) (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) S) := by
  let f : Q.Carrier → (Fin 0 → VFU) × Q.Carrier := fun q => (Fin.elim0, q)
  let F : (Q.Index → 𝕌) → (Fin 0 ⊕ Q.Index → 𝕌) := Sum.elim Fin.elim0
  have hF : S.DefinableMap LRV F := by
    intro s
    cases s with
    | inl i => exact i.elim0
    | inr j => exact Set.DefinableFun.proj LRV (i := j)
  have h0dom : (Fin.elim0 : Fin 0 → 𝕌) ∈ (rawVFSpace (M := 𝕌) 0).domain :=
    ⟨Fin.elim0, funext fun i => i.elim0⟩
  have hdom (c : Q.domain) : F c.val ∈ ((rawVFSpace (M := 𝕌) 0).prod Q).domain :=
    ⟨h0dom, c.property⟩
  refine Map.ofCodes _ f F hF hdom ?_
  intro c
  apply Prod.ext
  · funext i
    exact i.elim0
  · rfl

private def insertZeroVFLeft (S : Set 𝕌) (Q R : Space LRV 𝕌) :
    Map (DefSet.univ (Q.prod R) S)
      (DefSet.univ (((rawVFSpace (M := 𝕌) 0).prod Q).prod R) S) :=
  (((insertZeroVF S Q).comp (universalProductFst Q R S)).pair
    (universalProductSnd Q R S)).corestrict (fun _ => Set.mem_univ _)

private def insertZeroVFBoth (S : Set 𝕌) (Q R : Space LRV 𝕌) :
    Map (DefSet.univ (Q.prod R) S)
      (DefSet.univ (((rawVFSpace (M := 𝕌) 0).prod Q).prod ((rawVFSpace (M := 𝕌) 0).prod R)) S) :=
  (((insertZeroVF S Q).comp (universalProductFst Q R S)).pair
    ((insertZeroVF S R).comp (universalProductSnd Q R S))).corestrict (fun _ => Set.mem_univ _)

private def sortedTransferRVMap {n m : ℕ}
    {A : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) n)}
    {B : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) m)}
    (f : GammaGroundMap A B) :
    GammaGroundMap (sortedTransferRVDomain definable_S_of_S0 A)
      (sortedTransferRVDomain definable_S_of_S0 B) where
  toFun a := ⟨(f ⟨a.val, a.property⟩).val, (f ⟨a.val, a.property⟩).property⟩
  graph_definable := by
    let G : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) (n + m)) :=
      ⟨_, f.graph_definable.image (rvAppendMap S0_base.real n m)⟩
    let G_S := sortedTransferRVDomain definable_S_of_S0 G
    apply (G_S.definable.preimage (rvAppendMap S_base.real n m)).congr
    intro z
    constructor
    · rintro ⟨w, ⟨a, ha, hfa⟩, hw⟩
      have hwz : w = z := rvAppend_injective hw
      subst hwz
      exact ⟨⟨a.val, a.property⟩, ha, hfa⟩
    · rintro ⟨a, ha, hfa⟩
      exact ⟨z, ⟨⟨a.val, a.property⟩, ha, hfa⟩, rfl⟩

private def sortedTransferRVUnitDomain {N : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base (rawRVUnitSpace (M := 𝕌) N)) :
    GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) N) where
  carrier := A.carrier
  definable :=
    (gammaGroundRVUnit_definable_iff A.carrier).mpr
      (definable_S_of_S0 _ _ ((gammaGroundRVUnit_definable_iff A.carrier).mp A.definable))

private theorem rvUnitValues_decode_self {K : ℕ} (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
    rvUnitValues ((rawRVUnitSpace (M := 𝕌) K).decode c) = c.val :=
  rvUnitValues_decode c

private def zeroExtendGlobalMap (S : Set 𝕌) {K M : ℕ} (e : Fin K ↪o Fin M) :
    Map (DefSet.univ (rawRVUnitSpace (M := 𝕌) K) S)
      (DefSet.univ (rawRVSpace (M := 𝕌) M) S) := by
  let F : (Fin K → 𝕌) → (Fin M → 𝕌) := fun z i =>
    if h : ∃ j : Fin K, e j = i then z (Classical.choose h) else iRVZero
  have hFdef : S.DefinableMap LRV F := by
    intro i
    by_cases h : ∃ j : Fin K, e j = i
    · have hEq : (fun z : Fin K → 𝕌 => F z i) = (fun z => z (Classical.choose h)) := by
        funext z
        simp only [F, h, ↓reduceDIte]
      rw [hEq]
      exact Set.DefinableFun.proj LRV (i := Classical.choose h)
    · have hEq : (fun z : Fin K → 𝕌 => F z i) = (fun _ => iRVZero) := by
        funext z
        simp only [F, h, ↓reduceDIte]
      rw [hEq]
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvZero)).comp
          (show S.DefinableMap LRV (fun _ : Fin K → 𝕌 => Fin.elim0) from fun k => k.elim0)
  have hCode (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
      F c.val = rvValues (zeroExtend e ((rawRVUnitSpace (M := 𝕌) K).decode c)) := by
    have hdec := rvUnitValues_decode_self c
    funext i
    by_cases h : ∃ j : Fin K, e j = i
    · simp only [F, h, ↓reduceDIte, rvValues]
      let j₀ := Classical.choose h
      have hj₀ : e j₀ = i := Classical.choose_spec h
      have hze : zeroExtend e ((rawRVUnitSpace (M := 𝕌) K).decode c) i =
          (((rawRVUnitSpace (M := 𝕌) K).decode c j₀ : RVU) : RV0U) := by
        rw [← hj₀, zeroExtend_apply_emb]
      rw [hze]
      exact (congrFun hdec j₀).symm
    · simp only [F, h, ↓reduceDIte, rvValues]
      rw [zeroExtend_apply_of_notMem e _ (fun hi => h hi)]
      exact RVOperations.zero_val.symm
  have hdom (c : (rawRVUnitSpace (M := 𝕌) K).domain) :
      F c.val ∈ (rawRVSpace (M := 𝕌) M).domain := by
    change F c.val ∈ Set.range rvValues
    rw [hCode c]
    exact Set.mem_range_self _
  refine Map.ofCodes _ (zeroExtend e) F hFdef hdom ?_
  intro c
  apply rvValues_injective
  exact (Space.ofEmbedding_decode rvValues rvValues_injective
    (rawRVSpace (M := 𝕌) M).domain_definable _).trans (hCode c)

private theorem sortedTransferMixedBijection_apply {n r m s : ℕ}
    {D : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n r)}
    {E : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) m s)}
    (f : GammaGroundBijection D E)
    (a : sortedTransferMixedDomain definable_S_of_S0 D) :
    ((sortedTransferMixedBijection definable_S_of_S0 f).map a).val =
      (f.map ⟨a.val, a.property⟩).val := by
  let D_S := sortedTransferMixedDomain definable_S_of_S0 D
  let E_S := sortedTransferMixedDomain definable_S_of_S0 E
  let PD := nativeMixedDomainEquiv D
  let PE := nativeMixedDomainEquiv E
  let PD_S := nativeMixedDomainEquiv D_S
  let PE_S := nativeMixedDomainEquiv E_S
  apply nativeMixedCode_injective
  have hE_eq : nativeMixedCode ((sortedTransferMixedBijection definable_S_of_S0 f).map a).val =
      ((nativeMixedSortedIso f).equiv (PD_S a)).val := by
    exact congrArg Subtype.val (PE_S.apply_symm_apply ((nativeMixedSortedIso f).equiv (PD_S a)))
  have hD_eq : PD.symm (PD_S a) = ⟨a.val, a.property⟩ := by
    apply Subtype.ext
    apply nativeMixedCode_injective
    exact congrArg Subtype.val (PD.apply_symm_apply (PD_S a))
  rw [hE_eq]
  change (PE (f.map (PD.symm (PD_S a)))).val = nativeMixedCode (f.map ⟨a.val, a.property⟩).val
  rw [hD_eq]
  rfl

/-! ## Finite partition additivity for `vfClass` and `rvModPClass` -/

private theorem vfClass_bijection {U V : VFStarObject S_base}
    (e : GammaGroundBijection U.domain V.domain) :
    vfClass U = vfClass V := by
  unfold vfClass
  congr 1
  exact gammaGroundVFSemiringClass_iso (asIso (show U ⟶ V from e))

private theorem vfClass_of_empty (U : VFStarObject S_base) (hU : U.domain.carrier = ∅) :
    vfClass U = 0 := by
  have he : GammaGroundBijection U.domain (GammaGroundFiniteVFObject.empty ambient.hc S_base).domain :=
    GammaGroundBijection.ofEmpty hU rfl
  rw [vfClass_bijection he]
  unfold vfClass
  rw [gammaGroundVFSemiringClass_empty, map_zero]

private theorem vfClass_partition (U : VFStarObject S_base)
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
  have hB_eq : vfClass (U.restrict (U.domain.sdiff A) (fun _ h => h.1)) = vfClass (U.restrict B hB) :=
    vfClass_bijection (GammaGroundBijection.ofCarrierEq hsdiff)
  change vfClass (U.restrict A hA) + vfClass (U.restrict (U.domain.sdiff A) (fun _ h => h.1)) =
    vfClass U at hsc'
  rwa [hB_eq] at hsc'

private theorem vfClass_finiteUnion {ι : Type} (U : VFStarObject S_base)
    (A : ι → GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) U.vfArity U.rvArity))
    (hA : ∀ i, (A i).carrier ⊆ U.domain.carrier)
    (hd : ∀ i j, i ≠ j → Disjoint (A i).carrier (A j).carrier) (T : Finset ι) :
    vfClass (U.restrict (gammaGroundDefSetFiniteUnion T A)
      (by rintro x ⟨i, _hi, hx⟩; exact hA i hx)) =
      ∑ i ∈ T, vfClass (U.restrict (A i) (hA i)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply vfClass_of_empty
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
    have hp := vfClass_partition W (A i) V hiW htW hdis he
    have hiEq : vfClass (W.restrict (A i) hiW) = vfClass (U.restrict (A i) (hA i)) :=
      vfClass_bijection (GammaGroundBijection.id (A i))
    have htEq : vfClass (W.restrict V htW) =
        vfClass (U.restrict V (by rintro x ⟨j, _hj, hx⟩; exact hA j hx)) :=
      vfClass_bijection (GammaGroundBijection.id V)
    rw [hiEq, htEq, ih] at hp
    rw [Finset.sum_insert hit, hp]

private theorem vfClass_finite_partition {ι : Type} [Fintype ι] (U : VFStarObject S_base)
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
  rw [vfClass_bijection hbij]
  exact vfClass_finiteUnion U A hA hd Finset.univ

private theorem rvModPClass_of_empty {k : ℕ} (X : RVObjectOver S_base k)
    (hX : X.domain.carrier = ∅) :
    rvModPClass X = 0 := by
  unfold rvModPClass AllExponent.Section2.rvClass
  rw [gammaGroundRVSemiringClass_of_empty X hX, map_zero, map_zero]

private theorem rvModPClass_finite_partition {ι : Type} [Fintype ι] {k : ℕ}
    (X : RVObjectOver S_base k)
    (A : ι → GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hd : ∀ i j, i ≠ j → Disjoint (A i).carrier (A j).carrier)
    (hcov : ∀ x, x ∈ X.domain.carrier ↔ ∃ i, x ∈ (A i).carrier) :
    rvModPClass X = ∑ i, rvModPClass (X.restrict (A i) (fun x hx => (hcov x).mpr ⟨i, hx⟩)) := by
  unfold rvModPClass AllExponent.Section2.rvClass
  rw [gammaGroundRVSemiringClass_finite_partition X A hd hcov, map_sum, map_sum]

/-! ## Scalar invariance for a single `RV[*]` object with a `𝕊₀`-definable label -/

private def rvSliceObject {k : ℕ} (X : RVObjectOver S_base k)
    (ρ : GammaGroundMap X.domain (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 1)))
    (c : ℂ) : RVObjectOver S_base k :=
  X.restrict
    (ρ.preimage ⟨{fun _ : Fin 1 => rvScalarT c}, rvScalarT_singleton_definable c⟩)
    (fun _ ⟨a, ha, _⟩ => ha ▸ a.property)

private theorem rv_scalar_invariance {k : ℕ} (X₀ : RVObjectOver S0_base k)
    (ρ₀ : GammaGroundMap X₀.domain
      (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) 1)))
    (lam : ℂ) (hlam : lam ≠ 0) :
    ThetaEquiv (Eb S_context (rvModPClass
        (rvSliceObject (sortedTransferRVObject definable_S_of_S0 X₀) (sortedTransferRVMap ρ₀) lam))) =
      ThetaEquiv (Eb S_context (rvModPClass
        (rvSliceObject (sortedTransferRVObject definable_S_of_S0 X₀) (sortedTransferRVMap ρ₀) 1))) := by
  let X : RVObjectOver S_base k := sortedTransferRVObject definable_S_of_S0 X₀
  let ρ : GammaGroundMap X.domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 1)) :=
    sortedTransferRVMap ρ₀
  obtain ⟨M, K, e, Q, hQD, hQdef, hQdis, hQcov⟩ := lemma_3_3_RV0_rational X₀.domain ρ₀
  let G : Fin M → GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (X₀.arity + 1)) :=
    fun j => sortedTransferRVDomain definable_S_of_S0
      ⟨zeroExtend (e j) '' (Q j).carrier.carrier, hQdef j⟩
  let g : GammaGroundMap X.domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (X₀.arity + 1))) :=
    (GammaGroundMap.ofGlobal _ _ (rvAppendMap S_base.real X₀.arity 1) (fun _ => Set.mem_univ _)).comp
      ((GammaGroundMap.id X.domain).pair ρ)
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ h
    have happ : rvAppend u₁.val (ρ u₁).val = rvAppend u₂.val (ρ u₂).val :=
      congrArg Subtype.val h
    exact Subtype.ext (congrArg Prod.fst
      (rvAppend_injective (a₁ := (u₁.val, (ρ u₁).val)) (a₂ := (u₂.val, (ρ u₂).val)) happ))
  let U : Fin M → GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity) :=
    fun j => g.preimage (G j)
  have hU_sub (j : Fin M) : (U j).carrier ⊆ X.domain.carrier := fun _ ⟨a, ha, _⟩ => ha ▸ a.property
  have hU_mem (j : Fin M) (u : X.domain) :
      u.val ∈ (U j).carrier ↔ Fin.append u.val (ρ u).val ∈ (G j).carrier := by
    constructor
    · rintro ⟨a, ha, hga⟩
      have hau : a = u := Subtype.ext ha
      subst hau
      exact hga
    · intro h
      exact ⟨u, rfl, h⟩
  have hU_dis : ∀ i j : Fin M, i ≠ j → Disjoint (U i).carrier (U j).carrier := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro u ⟨a₁, rfl, h1⟩ ⟨a₂, ha₂, h2⟩
    have ha : a₂ = a₁ := Subtype.ext ha₂
    subst ha
    exact Set.disjoint_left.mp (hQdis i j hij) h1 h2
  have hU_cov : ∀ u, u ∈ X.domain.carrier ↔ ∃ j : Fin M, u ∈ (U j).carrier := by
    intro u
    constructor
    · intro hu
      have hmem : Fin.append u (ρ ⟨u, hu⟩).val ∈ graphSet0 X₀.domain ρ₀ :=
        ⟨⟨u, hu⟩, rfl⟩
      rw [← hQcov, Set.mem_iUnion] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, ⟨u, hu⟩, rfl, hj⟩
    · rintro ⟨j, hj⟩
      exact hU_sub j hj
  -- Decompose both slices along the partition `U`
  have hSlice_decomp (c : ℂ) :
      ThetaEquiv (Eb S_context (rvModPClass (rvSliceObject X ρ c))) =
        ∑ j : Fin M, ThetaEquiv (Eb S_context (rvModPClass
          ((rvSliceObject X ρ c).restrict ((rvSliceObject X ρ c).domain.inter (U j))
            (fun _ h => h.1)))) := by
    rw [rvModPClass_finite_partition (rvSliceObject X ρ c)
        (fun j => (rvSliceObject X ρ c).domain.inter (U j))
        (fun i j hij => (hU_dis i j hij).mono (fun _ h => h.2) (fun _ h => h.2))
        (fun u => ⟨fun hu => by
            obtain ⟨j, hj⟩ := (hU_cov u).mp (by
              obtain ⟨a, ha, _⟩ := hu; exact ha ▸ a.property)
            exact ⟨j, hu, hj⟩,
          fun ⟨_, h⟩ => h.1⟩),
      map_sum, map_sum]
  rw [hSlice_decomp lam, hSlice_decomp 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Fix piece `j : Fin M`
  let pieceObj (c : ℂ) : RVObjectOver S_base k :=
    (rvSliceObject X ρ c).restrict ((rvSliceObject X ρ c).domain.inter (U j)) (fun _ h => h.1)
  change ThetaEquiv (Eb S_context (rvModPClass (pieceObj lam))) =
    ThetaEquiv (Eb S_context (rvModPClass (pieceObj 1)))
  by_cases hlast : Fin.last X₀.arity ∈ Set.range (e j)
  · obtain ⟨idx, hidx⟩ := hlast
    obtain ⟨α, a, hcoord⟩ := (Q j).coord idx
    let E : Set (Fin (Q j).valArity → GammaU) := {s | s ∈ (Q j).D ∧ monomial s a = ratVal 1}
    by_cases hE_ne : E.Nonempty
    · -- Nonempty prepared piece: apply `corollary_4_3_indep`
      let P : PreparedPiece := {
        m := (Q j).resArity
        k := (Q j).valArity
        Z := (Q j).Z
        Z_subset := (Q j).Z_subset
        E := E
        E_nonempty := hE_ne
        E_poly := relOpenRatPolyhedron_inter_eq_isRationalPolyhedralSet (hQD j) a 1
        J := 1
        h := fun _ => gammaGroundRVUnitRectangularMonomialMap (Q j).Z (fun _ : Fin 1 => α)
        h_residue := fun _ z => by
          change vrv (monomial z.val α) = 1
          rw [monomial_map]
          have hz : ∀ l, vrv (z.val l) = 1 := (Q j).Z_subset z.property
          simp [monomial, hz]
        a := fun _ => a
        a_const := fun _ s hs s' hs' => hs.2.trans hs'.2.symm
      }
      have ha_ne : a ≠ 0 := by
        intro ha0
        obtain ⟨s, _, hs1⟩ := hE_ne
        rw [ha0, monomial_zero] at hs1
        exact ratVal_one_ne_one hs1.symm
      obtain ⟨e_pos, a₀, ha_eq, ha₀⟩ := exists_primitive_factor a ha_ne
      -- Construct definable bijection `uToP : U j ≃ Q_S`
      let Q_S : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (K j)) :=
        sortedTransferRVUnitDomain (Q j).carrier
      let zMap : GammaGroundMap Q_S
          (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (X₀.arity + 1))) :=
        GammaGroundMap.ofGlobal _ _ (zeroExtendGlobalMap S_base.real (e j)) (fun _ => Set.mem_univ _)
      have hz_inj : Function.Injective zMap := fun x₁ x₂ h =>
        Subtype.ext (zeroExtend_injective (e j) (congrArg Subtype.val h))
      have hz_img : zMap.image.carrier = (G j).carrier := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x.val, x.property, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
      let zBij : GammaGroundBijection Q_S (G j) :=
        (GammaGroundBijection.ofCarrierEq hz_img).comp ⟨zMap.toImage, zMap.toImage_bijective hz_inj⟩
      let gRes : GammaGroundMap (U j) (G j) :=
        (g.restrict (hU_sub j)).corestrict (fun u => (hU_mem j ⟨u.val, hU_sub j u.property⟩).mp u.property)
      have hgRes_bij : Function.Bijective gRes := by
        constructor
        · intro u₁ u₂ h
          have hv : (gRes u₁).val = (gRes u₂).val := congrArg Subtype.val h
          have heq : g ⟨u₁.val, hU_sub j u₁.property⟩ = g ⟨u₂.val, hU_sub j u₂.property⟩ :=
            Subtype.ext hv
          have hu := hg_inj heq
          have hu_val : u₁.val = u₂.val := congrArg (fun z : X.domain => z.val) hu
          exact Subtype.ext hu_val
        · intro y
          have hy_graph : y.val ∈ graphSet0 X₀.domain ρ₀ := by
            rw [← hQcov]
            exact Set.mem_iUnion.mpr ⟨j, y.property⟩
          obtain ⟨u, hu⟩ := hy_graph
          have huX : u.val ∈ X.domain.carrier := u.property
          have hgu : Fin.append u.val (ρ ⟨u.val, huX⟩).val = y.val := hu.symm
          have huU : u.val ∈ (U j).carrier := (hU_mem j ⟨u.val, huX⟩).mpr (hgu ▸ y.property)
          exact ⟨⟨u.val, huU⟩, Subtype.ext hgu⟩
      let uToP : GammaGroundBijection (U j) Q_S := zBij.symm.comp ⟨gRes, hgRes_bij⟩
      have huToP_eq (u : U j) :
          zeroExtend (e j) (uToP.map u).val = Fin.append u.val (ρ ⟨u.val, hU_sub j u.property⟩).val := by
        have h1 : zBij.map (uToP.map u) = gRes u := by
          change zBij.map (zBij.symm.map (gRes u)) = gRes u
          exact zBij.map.apply_inverse zBij.bijective (gRes u)
        exact congrArg Subtype.val h1
      -- Construct the unimodular monomial map `Φ : Q_S → (RV^×)^{P.m + P.k}`
      let mat : Matrix (Fin (P.m + P.k)) (Fin (K j)) ℤ :=
        Fin.addCases (fun i => (Q j).basis (.inl i)) (fun l => (Q j).basis (.inr l))
      let Φ : GammaGroundMap Q_S
          (GammaGroundDefSet.univ ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))) :=
        gammaGroundRVUnitRectangularMonomialMap Q_S mat
      have hΦ_zPart (x : Q_S) :
          P.zPart (Φ x).val = fun i => monomial x.val ((Q j).basis (.inl i)) := by
        funext i
        change (∏ t, x.val t ^ mat (Fin.castAdd P.k i) t) = _
        simp only [mat, Fin.addCases_left, monomial]
      have hΦ_uPart (x : Q_S) :
          P.uPart (Φ x).val = fun l => monomial x.val ((Q j).basis (.inr l)) := by
        funext l
        change (∏ t, x.val t ^ mat (Fin.natAdd P.m l) t) = _
        simp only [mat, Fin.addCases_right, monomial]
      have hΦ_inj : Function.Injective Φ := by
        intro x₁ x₂ h
        have hz : P.zPart (Φ x₁).val = P.zPart (Φ x₂).val :=
          congrArg (fun w => P.zPart w.val) h
        have hu : P.uPart (Φ x₁).val = P.uPart (Φ x₂).val :=
          congrArg (fun w => P.uPart w.val) h
        rw [hΦ_zPart, hΦ_zPart] at hz
        rw [hΦ_uPart, hΦ_uPart] at hu
        apply Subtype.ext
        funext t
        obtain ⟨αt, at_, hct⟩ := (Q j).coord t
        rw [hct x₁.val x₁.property, hct x₂.val x₂.property, hz, hu]
      -- For any `c ≠ 0`, build `V_c` and `GammaGroundBijection (pieceObj c).domain V_c`
      have hPJ : P.J = 1 := rfl
      let mkSliceBij (c : ℂ) (hc : c ≠ 0) :
          Σ' (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k)))
             (_ : V.carrier = {w | w ∈ P.carrier ∧ (P.H ⟨0, by omega⟩ w).val = rvScalarT c}),
            GammaGroundBijection (pieceObj c).domain V := by
        let ψ : GammaGroundMap (pieceObj c).domain
            (GammaGroundDefSet.univ ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))) :=
          (Φ.comp uToP.map).restrict (fun _ h => h.2)
        have hψ_inj : Function.Injective ψ := by
          intro u₁ u₂ h
          have h1 : uToP.map ⟨u₁.val, u₁.property.2⟩ = uToP.map ⟨u₂.val, u₂.property.2⟩ :=
            hΦ_inj h
          have h2 : (⟨u₁.val, u₁.property.2⟩ : U j) = ⟨u₂.val, u₂.property.2⟩ :=
            uToP.bijective.1 h1
          have h3 : u₁.val = u₂.val := congrArg (fun z : U j => z.val) h2
          exact Subtype.ext h3
        refine ⟨ψ.image, ?_, ⟨ψ.toImage, ψ.toImage_bijective hψ_inj⟩⟩
        ext w
        constructor
        · rintro ⟨u, rfl⟩
          let x : Q_S := uToP.map ⟨u.val, u.property.2⟩
          have huX : u.val ∈ X.domain.carrier := hU_sub j u.property.2
          have hρu : (ρ ⟨u.val, huX⟩).val = fun _ : Fin 1 => rvScalarT c := by
            obtain ⟨a', ha', hρ'⟩ := u.property.1
            have : a' = ⟨u.val, huX⟩ := Subtype.ext ha'
            exact this ▸ hρ'
          have hx_idx : (x.val idx : RV0U) = rvScalarT c := by
            have hze := congrFun (huToP_eq ⟨u.val, u.property.2⟩) (e j idx)
            rw [zeroExtend_apply_emb, hidx] at hze
            have hlast_eq : Fin.append u.val (ρ ⟨u.val, huX⟩).val (Fin.last X₀.arity) =
                (ρ ⟨u.val, huX⟩).val 0 := append_last_one u.val (ρ ⟨u.val, huX⟩).val
            rw [hze, hlast_eq, hρu]
          have him : (P.zPart (Φ x).val, P.uPart (Φ x).val) ∈ P.Z.carrier ×ˢ sharp (Q j).D := by
            rw [hΦ_zPart, hΦ_uPart, ← (Q j).image]
            exact ⟨x.val, x.property, rfl⟩
          have hz_mem : P.zPart (Φ x).val ∈ P.Z.carrier := him.1
          have hu_D : P.uPart (Φ x).val ∈ sharp (Q j).D := him.2
          have hH_eq : P.H ⟨0, by omega⟩ (Φ x).val = x.val idx := by
            change (if hz : P.zPart (Φ x).val ∈ P.Z.carrier then
                monomial (P.zPart (Φ x).val) α * monomial (P.uPart (Φ x).val) a else 1) = x.val idx
            simp only [hz_mem, ↓reduceDIte]
            rw [hΦ_zPart, hΦ_uPart]
            exact (hcoord x.val x.property).symm
          have hv_idx : vrv (x.val idx) = ratVal 1 := vrv_eq_ratVal_one_of_eq_rvScalarT hc hx_idx
          have hu_E : P.uPart (Φ x).val ∈ sharp E := by
            refine ⟨hu_D, ?_⟩
            have hvH := congrArg vrv hH_eq
            rw [hv_idx] at hvH
            change vrv (if hz : P.zPart (Φ x).val ∈ P.Z.carrier then
                monomial (P.zPart (Φ x).val) α * monomial (P.uPart (Φ x).val) a else 1) =
              ratVal 1 at hvH
            simp only [hz_mem, ↓reduceDIte] at hvH
            rw [map_mul, monomial_map, monomial_map] at hvH
            have hz1 : monomial (fun i => vrv (P.zPart (Φ x).val i)) α = 1 := by
              have hz_sub : ∀ i, vrv (P.zPart (Φ x).val i) = 1 := P.Z_subset hz_mem
              simp only [hz_sub]
              simp [monomial]
            rw [hz1, one_mul] at hvH
            exact hvH
          refine ⟨⟨hz_mem, hu_E⟩, ?_⟩
          change (P.H ⟨0, by omega⟩ (Φ x).val).val = rvScalarT c
          rw [hH_eq, hx_idx]
        · rintro ⟨⟨hz_mem, hu_E⟩, hHc⟩
          have him : (P.zPart w, P.uPart w) ∈ (Q j).Z.carrier ×ˢ sharp (Q j).D :=
            ⟨hz_mem, hu_E.1⟩
          rw [← (Q j).image] at him
          obtain ⟨x, hx, hxe⟩ := him
          have hxz : (fun i => monomial x ((Q j).basis (.inl i))) = P.zPart w := congrArg Prod.fst hxe
          have hxu : (fun l => monomial x ((Q j).basis (.inr l))) = P.uPart w := congrArg Prod.snd hxe
          have hΦx : (Φ ⟨x, hx⟩).val = w := by
            funext t
            refine Fin.addCases (fun i => ?_) (fun l => ?_) t
            · exact (congrFun (hΦ_zPart ⟨x, hx⟩) i).trans (congrFun hxz i)
            · exact (congrFun (hΦ_uPart ⟨x, hx⟩) l).trans (congrFun hxu l)
          let u : U j := uToP.symm.map ⟨x, hx⟩
          have hu_map : uToP.map u = ⟨x, hx⟩ := uToP.map.apply_inverse uToP.bijective ⟨x, hx⟩
          have huX : u.val ∈ X.domain.carrier := hU_sub j u.property
          have hρu : (ρ ⟨u.val, huX⟩).val = fun _ : Fin 1 => rvScalarT c := by
            funext t
            fin_cases t
            change (ρ ⟨u.val, huX⟩).val 0 = rvScalarT c
            have hze := congrFun (huToP_eq u) (e j idx)
            rw [hu_map, zeroExtend_apply_emb, hidx] at hze
            have hlast_eq : Fin.append u.val (ρ ⟨u.val, huX⟩).val (Fin.last X₀.arity) =
                (ρ ⟨u.val, huX⟩).val 0 := append_last_one u.val (ρ ⟨u.val, huX⟩).val
            rw [← hlast_eq, ← hze]
            have hH_eq : P.H ⟨0, by omega⟩ w = x idx := by
              change (if hz : P.zPart w ∈ P.Z.carrier then
                  monomial (P.zPart w) α * monomial (P.uPart w) a else 1) = x idx
              simp only [hz_mem, ↓reduceDIte]
              rw [← hxz, ← hxu]
              exact (hcoord x hx).symm
            change (x idx : RV0U) = rvScalarT c
            rw [← hH_eq]
            exact hHc
          have hu_piece : u.val ∈ (pieceObj c).domain.carrier :=
            ⟨⟨⟨u.val, huX⟩, rfl, hρu⟩, u.property⟩
          refine ⟨⟨u.val, hu_piece⟩, ?_⟩
          change (Φ (uToP.map u)).val = w
          rw [hu_map, hΦx]
      obtain ⟨V_lam, hV_lam, eX_lam⟩ := mkSliceBij lam hlam
      obtain ⟨V_one, hV_one, eX_one⟩ := mkSliceBij 1 one_ne_zero
      exact corollary_4_3_indep P hPJ (fun s hs => hs.2) e_pos a₀ ha_eq ha₀ lam 1 hlam one_ne_zero
        V_lam V_one hV_lam hV_one (pieceObj lam) eX_lam (pieceObj 1) eX_one
    · -- `E = ∅`: both slices are empty
      have hempty (c : ℂ) (hc : c ≠ 0) : (pieceObj c).domain.carrier = ∅ := by
        ext u
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨a', ha', hρ'⟩, huU⟩
        have huX : u ∈ X.domain.carrier := ha' ▸ a'.property
        have hρu : (ρ ⟨u, huX⟩).val = fun _ : Fin 1 => rvScalarT c := by
          have : a' = ⟨u, huX⟩ := Subtype.ext ha'
          exact this ▸ hρ'
        obtain ⟨x, hx, hxe⟩ := (hU_mem j ⟨u, huX⟩).mp huU
        have hx_idx : (x idx : RV0U) = rvScalarT c := by
          have hze := congrFun hxe (e j idx)
          rw [zeroExtend_apply_emb, hidx] at hze
          have hlast_eq : Fin.append u (ρ ⟨u, huX⟩).val (Fin.last X₀.arity) =
              (ρ ⟨u, huX⟩).val 0 := append_last_one u (ρ ⟨u, huX⟩).val
          rw [hze, hlast_eq, hρu]
        have him : ((fun i => monomial x ((Q j).basis (.inl i))),
            (fun l => monomial x ((Q j).basis (.inr l)))) ∈ (Q j).Z.carrier ×ˢ sharp (Q j).D := by
          rw [← (Q j).image]
          exact ⟨x, hx, rfl⟩
        have hv_idx : vrv (x idx) = ratVal 1 := vrv_eq_ratVal_one_of_eq_rvScalarT hc hx_idx
        have hv_calc : vrv (x idx) =
            monomial (fun l => vrv (monomial x ((Q j).basis (.inr l)))) a := by
          rw [hcoord x hx, map_mul, monomial_map, monomial_map]
          have hz1 : monomial (fun i => vrv (monomial x ((Q j).basis (.inl i)))) α = 1 := by
            have hz_sub : ∀ i, vrv (monomial x ((Q j).basis (.inl i))) = 1 := (Q j).Z_subset him.1
            simp only [hz_sub]
            simp [monomial]
          rw [hz1, one_mul]
        exact hE_ne ⟨fun l => vrv (monomial x ((Q j).basis (.inr l))), him.2,
          hv_calc.symm.trans hv_idx⟩
      rw [rvModPClass_of_empty (pieceObj lam) (hempty lam hlam),
        rvModPClass_of_empty (pieceObj 1) (hempty 1 one_ne_zero)]
  · -- `Fin.last X₀.arity ∉ Set.range (e j)`: coordinate vanishes, so both slices are empty
    have hempty (c : ℂ) (hc : c ≠ 0) : (pieceObj c).domain.carrier = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨a', ha', hρ'⟩, huU⟩
      have huX : u ∈ X.domain.carrier := ha' ▸ a'.property
      have hρu : (ρ ⟨u, huX⟩).val = fun _ : Fin 1 => rvScalarT c := by
        have : a' = ⟨u, huX⟩ := Subtype.ext ha'
        exact this ▸ hρ'
      obtain ⟨x, _, hxe⟩ := (hU_mem j ⟨u, huX⟩).mp huU
      have hze := congrFun hxe (Fin.last X₀.arity)
      rw [zeroExtend_apply_of_notMem (e j) x hlast] at hze
      have hlast_eq : Fin.append u (ρ ⟨u, huX⟩).val (Fin.last X₀.arity) =
          (ρ ⟨u, huX⟩).val 0 := append_last_one u (ρ ⟨u, huX⟩).val
      rw [hlast_eq, hρu] at hze
      exact rvScalarT_ne_zero hc hze.symm
    rw [rvModPClass_of_empty (pieceObj lam) (hempty lam hlam),
      rvModPClass_of_empty (pieceObj 1) (hempty 1 one_ne_zero)]

/-- **Lemma 4.4 (scalar invariance).** Let

* (i) `A ⊆ VF^n` and `H : A → VF` be definable over `𝕊₀`,
* (ii) `λ ∈ ℂ^×`.

Then `Vol({x ∈ A : rv(H(x)) = λ rv(t)}) = 𝒮_H([A])`. -/
theorem lemma_4_4 {n : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (H : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (lam : ℂ) (hlam : lam ≠ 0) :
    VolObj (vfSetObject (scalarSlice (mixedToS A) (vfMapToS H) lam)) =
      milnorOp (mixedToS A) (vfMapToS H) := by
  -- Rewrite the RHS as the `c = 1` scalar slice
  have hrhs : milnorOp (mixedToS A) (vfMapToS H) =
      VolObj (vfSetObject (scalarSlice (mixedToS A) (vfMapToS H) 1)) := by
    unfold milnorOp VolObj
    congr 1
    exact vfClass_bijection (GammaGroundBijection.ofCarrierEq (scalarSlice_one _ _).symm)
  rw [hrhs]
  -- Package `A` and `ρ = rv ∘ H` into `paramMixedSpace 0 n 0` and apply Lemma 3.2
  let A_param : GammaGroundDefSet ambient.hc S0_base (paramMixedSpace 0 n 0) :=
    (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 0)).prod A
  let ρ : GammaGroundMap A_param
      (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) 1)) :=
    (GammaGroundMap.ofGlobal _ _ (universalTupleRVMap S0_base.real 1) (fun _ => Set.mem_univ _)).comp
      (H.comp (GammaGroundMap.prodSnd _ A))
  obtain ⟨N, P, hPdis, hPcov⟩ := lemma_3_2 A_param ρ
  -- For each `ν : Fin N`, unpack the piece `B_S0 ν`, RV object `X₀ ν`, label `ρ₀ ν`, and bijection
  let B_S0 : Fin N → GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) :=
    fun ν => ⟨{x | (Fin.elim0, x) ∈ (P ν).piece.carrier},
      (P ν).piece.definable.preimage (insertZeroVF S0_base.real (rawMixedSpace (M := 𝕌) n 0))⟩
  let B_S : Fin N → GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
    fun ν => mixedToS (B_S0 ν)
  let U_S0 : ∀ ν : Fin N, GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) (P ν).family.arity) :=
    fun ν => ⟨{u | (Fin.elim0, u) ∈ (P ν).family.domain.carrier},
      (P ν).family.domain.definable.preimage
        (insertZeroVF S0_base.real (rawRVSpace (M := 𝕌) (P ν).family.arity))⟩
  let X₀ : ∀ ν : Fin N, RVObjectOver S0_base (P ν).family.k := fun ν => {
    arity := (P ν).family.arity
    domain := U_S0 ν
    volume := {
      toFun := fun u => ⟨(P ν).family.volume (Fin.elim0, u.val), Set.mem_univ _⟩
      graph_definable := by
        apply ((P ν).family.volume_definable.preimage
          (insertZeroVFLeft S0_base.real (rawRVSpace (M := 𝕌) (P ν).family.arity)
            (rawRVSpace (M := 𝕌) (P ν).family.k))).congr
        intro z
        change ((Fin.elim0, z.1) ∈ (P ν).family.domain.carrier ∧
            (P ν).family.volume (Fin.elim0, z.1) = z.2) ↔
          ∃ a : U_S0 ν, a.val = z.1 ∧ (P ν).family.volume (Fin.elim0, a.val) = z.2
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨z.1, h1⟩, rfl, h2⟩, fun ⟨a, ha, hv⟩ => ⟨ha ▸ a.property, ha ▸ hv⟩⟩
    }
    finite := fun t => by
      have hfin := (P ν).family.volume_finite Fin.elim0 t.val
      refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
      intro u hu
      exact ⟨u.property, congrArg Subtype.val hu⟩
    nonzero := fun u i => (P ν).family.volume_ne_zero (Fin.elim0, u.val) u.property i
  }
  let ρ₀ : ∀ ν : Fin N, GammaGroundMap (X₀ ν).domain
      (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) 1)) := fun ν => {
    toFun := fun u => ⟨(P ν).family.label (Fin.elim0, u.val), Set.mem_univ _⟩
    graph_definable := by
      apply ((P ν).family.label_definable.preimage
        (insertZeroVFLeft S0_base.real (rawRVSpace (M := 𝕌) (P ν).family.arity)
          (rawRVSpace (M := 𝕌) 1))).congr
      intro z
      change ((Fin.elim0, z.1) ∈ (P ν).family.domain.carrier ∧
          (P ν).family.label (Fin.elim0, z.1) = z.2) ↔
        ∃ a : U_S0 ν, a.val = z.1 ∧ (P ν).family.label (Fin.elim0, a.val) = z.2
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨z.1, h1⟩, rfl, h2⟩, fun ⟨a, ha, hv⟩ => ⟨ha ▸ a.property, ha ▸ hv⟩⟩
  }
  let X_S : ∀ ν : Fin N, RVObjectOver S_base (P ν).family.k :=
    fun ν => sortedTransferRVObject definable_S_of_S0 (X₀ ν)
  let ρ_S : ∀ ν : Fin N, GammaGroundMap (X_S ν).domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 1)) :=
    fun ν => sortedTransferRVMap (ρ₀ ν)
  -- Express `Vol(scalarSlice c)` as `∑ ν, Θ(𝔼_b([rvSliceObject (X_S ν) (ρ_S ν) c]))`
  have hVol_sum (c : ℂ) :
      VolObj (vfSetObject (scalarSlice (mixedToS A) (vfMapToS H) c)) =
        ∑ ν : Fin N, ThetaEquiv (Eb S_context (rvModPClass (rvSliceObject (X_S ν) (ρ_S ν) c))) := by
    let Sc := scalarSlice (mixedToS A) (vfMapToS H) c
    have hdis_B : ∀ i j : Fin N, i ≠ j → Disjoint (B_S i).carrier (B_S j).carrier := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      exact Set.disjoint_left.mp (hPdis i j hij) hxi hxj
    have hcov_B : ∀ x, x ∈ (mixedToS A).carrier ↔ ∃ ν : Fin N, x ∈ (B_S ν).carrier := by
      intro x
      change x ∈ A.carrier ↔ ∃ ν : Fin N, (Fin.elim0, x) ∈ (P ν).piece.carrier
      have hmem : (Fin.elim0, x) ∈ A_param.carrier ↔ x ∈ A.carrier :=
        ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
      rw [← hmem, ← hPcov, Set.mem_iUnion]
    have hSc_sub : Sc.carrier ⊆ (mixedToS A).carrier := fun _ ⟨a, ha, _⟩ => ha ▸ a.property
    have hvf_part : vfClass (vfSetObject Sc) =
        ∑ ν : Fin N, vfClass ((vfSetObject Sc).restrict (Sc.inter (B_S ν)) (fun _ h => h.1)) :=
      vfClass_finite_partition (vfSetObject Sc) (fun ν => Sc.inter (B_S ν))
        (fun i j hij => (hdis_B i j hij).mono (fun _ h => h.2) (fun _ h => h.2))
        (fun x => ⟨fun hx => by
            obtain ⟨ν, hν⟩ := (hcov_B x).mp (hSc_sub hx)
            exact ⟨ν, hx, hν⟩,
          fun ⟨_, h⟩ => h.1⟩)
    unfold VolObj
    rw [hvf_part, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    -- Build `S0`-bijection `B_S0 ν ≃ gammaGroundObjectLift (X₀ ν)` and transfer to `S_base`
    have hmap_lift (x : B_S0 ν) :
        ((P ν).map (Fin.elim0, x.val)).2 ∈ (gammaGroundObjectLift (X₀ ν)).carrier := by
      have him : (P ν).map (Fin.elim0, x.val) ∈ (P ν).family.liftCarrier := by
        rw [← (P ν).map_image]
        exact ⟨(Fin.elim0, x.val), x.property, rfl⟩
      have hfst : ((P ν).map (Fin.elim0, x.val)).1 = Fin.elim0 :=
        (P ν).map_fst (Fin.elim0, x.val) x.property
      rcases him with ⟨hdom, hvol⟩
      rw [hfst] at hdom hvol
      exact ⟨⟨((P ν).map (Fin.elim0, x.val)).2.2, hdom⟩, rfl, hvol⟩
    let bij_S0 : GammaGroundBijection (B_S0 ν) (gammaGroundObjectLift (X₀ ν)) := {
      map := {
        toFun := fun x => ⟨((P ν).map (Fin.elim0, x.val)).2, hmap_lift x⟩
        graph_definable := by
          apply ((P ν).map_definable.preimage
            (insertZeroVFBoth S0_base.real (rawMixedSpace (M := 𝕌) n 0)
              (rawMixedSpace (M := 𝕌) (P ν).family.k (P ν).family.arity))).congr
          intro z
          change ((Fin.elim0, z.1) ∈ (P ν).piece.carrier ∧
              (P ν).map (Fin.elim0, z.1) = (Fin.elim0, z.2)) ↔
            ∃ a : B_S0 ν, a.val = z.1 ∧ ((P ν).map (Fin.elim0, a.val)).2 = z.2
          constructor
          · rintro ⟨hmem, heq⟩
            exact ⟨⟨z.1, hmem⟩, rfl, congrArg Prod.snd heq⟩
          · rintro ⟨a, ha, heq⟩
            have hmem : (Fin.elim0, z.1) ∈ (P ν).piece.carrier := ha ▸ a.property
            refine ⟨hmem, Prod.ext ?_ (ha ▸ heq)⟩
            exact (P ν).map_fst (Fin.elim0, z.1) hmem
      }
      bijective := by
        constructor
        · intro x₁ x₂ h
          have heq : (P ν).map (Fin.elim0, x₁.val) = (P ν).map (Fin.elim0, x₂.val) :=
            Prod.ext (((P ν).map_fst _ x₁.property).trans ((P ν).map_fst _ x₂.property).symm)
              (congrArg Subtype.val h)
          exact Subtype.ext (congrArg Prod.snd ((P ν).map_injOn x₁.property x₂.property heq))
        · intro q
          obtain ⟨u, hu, hvol⟩ := q.property
          have hlift : (Fin.elim0, q.val) ∈ (P ν).family.liftCarrier :=
            ⟨hu ▸ u.property, hu ▸ hvol⟩
          rw [← (P ν).map_image] at hlift
          obtain ⟨p, hp, hpeq⟩ := hlift
          have hp1 : p.1 = Fin.elim0 := funext fun i => i.elim0
          have hp' : (Fin.elim0, p.2) = p := Prod.ext hp1.symm rfl
          refine ⟨⟨p.2, hp'.symm ▸ hp⟩, Subtype.ext ?_⟩
          change ((P ν).map (Fin.elim0, p.2)).2 = q.val
          rw [hp', hpeq]
    }
    have hlift_eq : (sortedTransferMixedDomain definable_S_of_S0
        (gammaGroundObjectLift (X₀ ν))).carrier = (gammaGroundObjectLift (X_S ν)).carrier := by
      ext q
      change (∃ u : (X₀ ν).domain, u.val = q.2 ∧ ((X₀ ν).volume u).val = Section2.tupleRV 𝕌 q.1) ↔
        ∃ u : (X_S ν).domain, u.val = q.2 ∧ ((X_S ν).volume u).val = Section2.tupleRV 𝕌 q.1
      constructor
      · rintro ⟨u, hu, hv⟩
        refine ⟨⟨u.val, u.property⟩, hu, ?_⟩
        exact (sortedTransferRVVolume_value definable_S_of_S0 (X₀ ν) ⟨u.val, u.property⟩).trans hv
      · rintro ⟨u, hu, hv⟩
        refine ⟨⟨u.val, u.property⟩, hu, ?_⟩
        exact (sortedTransferRVVolume_value definable_S_of_S0 (X₀ ν) u).symm.trans hv
    let bij_S : GammaGroundBijection (B_S ν) (gammaGroundObjectLift (X_S ν)) :=
      (GammaGroundBijection.ofCarrierEq hlift_eq).comp (sortedTransferMixedBijection definable_S_of_S0 bij_S0)
    have hlift_sub : (gammaGroundObjectLift (rvSliceObject (X_S ν) (ρ_S ν) c)).carrier ⊆
        (gammaGroundObjectLift (X_S ν)).carrier := by
      rintro q ⟨u, hu, hv⟩
      exact ⟨⟨u.val, by obtain ⟨a, ha, _⟩ := u.property; exact ha ▸ a.property⟩, hu, hv⟩
    let bij_slice_raw := bij_S.restrictTarget (gammaGroundObjectLift (rvSliceObject (X_S ν) (ρ_S ν) c)) hlift_sub
    have hdom_eq : (Sc.inter (B_S ν)).carrier =
        (bij_S.inverseImage (gammaGroundObjectLift (rvSliceObject (X_S ν) (ρ_S ν) c))).carrier := by
      ext x
      constructor
      · rintro ⟨hxSc, hxB⟩
        refine ⟨⟨x, hxB⟩, rfl, ?_⟩
        have hval : (bij_S.map ⟨x, hxB⟩).val = ((P ν).map (Fin.elim0, x)).2 :=
          sortedTransferMixedBijection_apply bij_S0 ⟨x, hxB⟩
        have hlift_mem : (bij_S.map ⟨x, hxB⟩).val ∈ (gammaGroundObjectLift (X_S ν)).carrier :=
          (bij_S.map ⟨x, hxB⟩).property
        obtain ⟨u, hu, hvol⟩ := hlift_mem
        have hlab := (P ν).map_label (Fin.elim0, x) hxB
        have hfst := (P ν).map_fst (Fin.elim0, x) hxB
        have hρ_val : (ρ_S ν u).val = fun _ : Fin 1 => rvScalarT c := by
          have h1 : (ρ_S ν u).val = (P ν).family.label (Fin.elim0, u.val) := rfl
          have hlab' : (P ν).family.label (Fin.elim0, ((P ν).map (Fin.elim0, x)).2.2) =
              (ρ ⟨(Fin.elim0, x), (P ν).piece_subset hxB⟩).val :=
            (congrArg (fun a => (P ν).family.label (a, ((P ν).map (Fin.elim0, x)).2.2)) hfst.symm).trans
              hlab.symm
          rw [h1, hu, hval, hlab']
          funext i
          fin_cases i
          obtain ⟨a, ha, hrv⟩ := hxSc
          have ha_eq : (⟨x, ((P ν).piece_subset hxB).2⟩ : A) = ⟨a.val, a.property⟩ :=
            Subtype.ext ha.symm
          change Section2.rv 𝕌 ((H ⟨x, ((P ν).piece_subset hxB).2⟩).val 0) = rvScalarT c
          rw [ha_eq]
          exact hrv
        exact ⟨⟨u.val, ⟨u, rfl, hρ_val⟩⟩, hu, hvol⟩
      · rintro ⟨a, ha, ⟨u, hu, _⟩⟩
        subst ha
        refine ⟨?_, a.property⟩
        have hval : (bij_S.map a).val = ((P ν).map (Fin.elim0, a.val)).2 :=
          sortedTransferMixedBijection_apply bij_S0 a
        have hlab := (P ν).map_label (Fin.elim0, a.val) a.property
        have hfst := (P ν).map_fst (Fin.elim0, a.val) a.property
        obtain ⟨u', hu', hρ'⟩ := u.property
        have hlab_eq : (ρ ⟨(Fin.elim0, a.val), (P ν).piece_subset a.property⟩).val =
            fun _ : Fin 1 => rvScalarT c := by
          rw [hlab, hfst, ← hval, ← hu, ← hu']
          exact hρ'
        refine ⟨⟨a.val, ((P ν).piece_subset a.property).2⟩, rfl, ?_⟩
        exact congrFun hlab_eq 0
    have hvf_eq : vfClass ((vfSetObject Sc).restrict (Sc.inter (B_S ν)) (fun _ h => h.1)) =
        vfClass (liftRV (rvSliceObject (X_S ν) (ρ_S ν) c)) :=
      vfClass_bijection (bij_slice_raw.comp (GammaGroundBijection.ofCarrierEq hdom_eq))
    rw [hvf_eq, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hkIntegral_lift]
    rfl
  rw [hVol_sum lam, hVol_sum 1]
  exact Finset.sum_congr rfl fun ν _ => rv_scalar_invariance (X₀ ν) (ρ₀ ν) lam hlam

end AllExponent.Section4
