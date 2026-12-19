import AllExponentSection3.Basic
import Section3.QuantifierFree
import Section3.SortedTuples
import Section4.MultivariateSyntax
import Section8.MixedLocalTerms

/-! # Section 3: Lemma 3.1 (elimination)

All the data of Section 3 are defined over `ℂ`, possibly with rational values, and none of the
statements involves the element `t`.

The base `C_base` (a formula over `ℂ`), `rvU` and `cEval` are in `AllExponentSection3.Basic`.

* `lemma_3_1`: for a set `A ⊆ VF^n × RV₀^m` definable over `ℂ`, there are `F_1, …, F_s ∈ ℂ[A]` such
  that the fiber `A_a = ξ(a, 𝕌)` only depends on the leading terms `rv(F_j(a))`.
* `lemma_3_1_gamma`: the same when some of the free variables other than `a` range over `Γ`.
* `lemma_3_1_params`: the same with additional `RV`- and `Γ`-parameters, in particular rational
  values (`lemma_3_1_S0`: over `𝕊₀ = ℂ ∪ ℚ`); `lemma_3_1_gamma_params`, `lemma_3_1_gamma_S0` with
  `Γ`-variables as well.

A formula `ξ(a, w)` over `ℂ` is represented by the set it defines; its fiber over `a` is
`{w | (a, w) ∈ A}`. -/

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

section Helpers

open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section8.MixedLocal
open DiamondIntegral.Section5.PuiseuxOriginal

private theorem eval_rvMap {M : Type} [LRV.Structure M] {α : Type}
    (ts : Fin 1 → LRV.Term α) (v : α → M) :
    (Term.func Fn.rvMap ts).realize v = iRv ((ts 0).realize v) := by
  change Structure.funMap (L := LRV) Fn.rvMap (fun i => (ts i).realize v) = _
  have he : (fun i => (ts i).realize v) = ![(ts 0).realize v] := by
    funext i
    fin_cases i
    rfl
  rw [he]
  rfl

private def rvTermSupport {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    {S : Set M} {n m : ℕ} (p : Parameters S) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E) :
    LRV.Term (Fin p.length ⊕ Fin (n + m)) → List (MvPolynomial (Fin n) E)
  | .var _ => []
  | .func .rvMap ts => [MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) (ts 0))]
  | .func _ ts => (List.finRange _).flatMap (fun i => rvTermSupport p E hp (ts i))

private theorem rvTerm_eq_of_support {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    {S : Set M} {n m : ℕ} (p : Parameters S) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E)
    (t : LRV.Term (Fin p.length ⊕ Fin (n + m)))
    (ht : TmSort p.sorts (tupleSort n m) t = some .rv)
    (a a' : Fin n → VFType (M := M)) (b : Fin m → CanonicalRV.RVSort M)
    (hP : ∀ q ∈ rvTermSupport p E hp t,
      iRv ((q.eval₂ E.subtype a).val) = iRv ((q.eval₂ E.subtype a').val)) :
    t.realize (Sum.elim p.values (tupleCode a b)) =
      t.realize (Sum.elim p.values (tupleCode a' b)) := by
  induction t with
  | var i =>
    rcases i with i | i
    · rfl
    · let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
      cases he : e.symm i with
      | inl j =>
        change some (Sum.elim (fun _ => SortTag.vf) (fun _ => SortTag.rv) (e.symm i)) = some .rv at ht
        rw [he] at ht
        cases ht
      | inr j =>
        change Sum.elim (vfValues a) (rvValues b) (e.symm i) =
          Sum.elim (vfValues a') (rvValues b) (e.symm i)
        rw [he]
        rfl
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (tmSort_func_iff p.sorts (tupleSort n m) f ts).mp ht
    have hfunc {l : ℕ} (g : Fn l) (us : Fin l → LRV.Term (Fin p.length ⊕ Fin (n + m)))
        (h : ∀ i, (us i).realize (Sum.elim p.values (tupleCode a b)) =
          (us i).realize (Sum.elim p.values (tupleCode a' b))) :
        (Term.func g us).realize (Sum.elim p.values (tupleCode a b)) =
          (Term.func g us).realize (Sum.elim p.values (tupleCode a' b)) := by
      change Structure.funMap (L := LRV) g _ = Structure.funMap (L := LRV) g _
      congr 1
      funext i
      exact h i
    cases f with
    | vfZero => cases hres
    | vfOne => cases hres
    | vfAdd => cases hres
    | vfMul => cases hres
    | vfNeg => cases hres
    | rvZero => exact hfunc _ _ (fun i => i.elim0)
    | rvOne => exact hfunc _ _ (fun i => i.elim0)
    | rvMul =>
      exact hfunc _ _ (fun i => ih i (harg i) (fun q hq =>
        hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)))
    | rvInv =>
      exact hfunc _ _ (fun i => ih i (harg i) (fun q hq =>
        hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)))
    | kAdd =>
      exact hfunc _ _ (fun i => ih i (harg i) (fun q hq =>
        hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)))
    | kNeg =>
      exact hfunc _ _ (fun i => ih i (harg i) (fun q hq =>
        hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)))
    | rvMap =>
      have h0 := restrictVF_spec p.sorts p.values (ts 0) (harg 0)
      rw [eval_rvMap, eval_rvMap, h0.2 a b, h0.2 a' b,
        MultivariateSyntax.realizes p E hp (restrictVF (n := n) (m := m) (ts 0)) h0.1 a,
        MultivariateSyntax.realizes p E hp (restrictVF (n := n) (m := m) (ts 0)) h0.1 a']
      exact hP _ List.mem_cons_self

private def qfFormulaSupport {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    {S : Set M} {n m : ℕ} (p : Parameters S) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E) :
    LRV.BoundedFormula (Fin p.length) (n + m) → List (MvPolynomial (Fin n) E)
  | .falsum => []
  | .equal t u =>
      if TmSort p.sorts (tupleSort n m) t = some .vf then
        [MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) t) -
         MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) u)]
      else
        rvTermSupport p E hp t ++ rvTermSupport p E hp u
  | .rel _ ts => (List.finRange _).flatMap (fun i => rvTermSupport p E hp (ts i))
  | .imp φ ψ => qfFormulaSupport p E hp φ ++ qfFormulaSupport p E hp ψ
  | .all _ => []

private theorem qfFormula_iff_of_support {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    {S : Set M} {n m : ℕ} (p : Parameters S) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E)
    (φ : LRV.BoundedFormula (Fin p.length) (n + m)) (hqf : φ.IsQF)
    (hws : WellSorted p.sorts (tupleSort n m) φ)
    (a a' : Fin n → VFType (M := M)) (b : Fin m → CanonicalRV.RVSort M)
    (hP : ∀ q ∈ qfFormulaSupport p E hp φ,
      iRv ((q.eval₂ E.subtype a).val) = iRv ((q.eval₂ E.subtype a').val)) :
    φ.Realize p.values (tupleCode a b) ↔ φ.Realize p.values (tupleCode a' b) := by
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic hatom =>
    cases hatom with
    | equal t u =>
      simp only [Term.bdEqual, qfFormulaSupport] at hP
      cases hws with
      | @equal _ _ _ _ σ ht hu =>
        cases σ with
        | rv =>
          have hnot : TmSort p.sorts (tupleSort n m) t ≠ some .vf := by rw [ht]; decide
          have hsupp (q) (hq : q ∈ rvTermSupport p E hp t ++ rvTermSupport p E hp u) :
              iRv ((q.eval₂ E.subtype a).val) = iRv ((q.eval₂ E.subtype a').val) := by
            apply hP q
            change q ∈ (if TmSort p.sorts (tupleSort n m) t = some .vf then
              [MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) t) -
               MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) u)]
              else rvTermSupport p E hp t ++ rvTermSupport p E hp u)
            rw [ite_eq_right hnot]
            exact hq
          change t.realize _ = u.realize _ ↔ t.realize _ = u.realize _
          rw [rvTerm_eq_of_support p E hp t ht a a' b (fun q hq => hsupp q (List.mem_append_left _ hq)),
            rvTerm_eq_of_support p E hp u hu a a' b (fun q hq => hsupp q (List.mem_append_right _ hq))]
        | vf =>
          let D := MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) t) -
            MultivariateSyntax.toPolynomial p E hp (restrictVF (n := n) (m := m) u)
          have ht' := restrictVF_spec p.sorts p.values t ht
          have hu' := restrictVF_spec p.sorts p.values u hu
          have hD (x : Fin n → VFType (M := M)) :
              (t.bdEqual u).Realize p.values (tupleCode x b) ↔ D.eval₂ E.subtype x = 0 := by
            change t.realize _ = u.realize _ ↔ _
            rw [ht'.2 x b, hu'.2 x b,
              MultivariateSyntax.realizes p E hp (restrictVF (n := n) (m := m) t) ht'.1 x,
              MultivariateSyntax.realizes p E hp (restrictVF (n := n) (m := m) u) hu'.1 x]
            exact Subtype.val_inj.trans (by simp only [D, MvPolynomial.eval₂_sub, sub_eq_zero])
          have hrv := hP D (by
            change D ∈ (if TmSort p.sorts (tupleSort n m) t = some .vf then [D]
              else rvTermSupport p E hp t ++ rvTermSupport p E hp u)
            rw [ite_eq_left ht]
            exact List.mem_cons_self)
          exact (hD a).trans (((CanonicalRV.encodedRv_zero_iff _).symm.trans
            ((congrArg (fun z : M => z = iRVZero) hrv).to_iff.trans
              (CanonicalRV.encodedRv_zero_iff _))).trans (hD a').symm)
    | rel R ts =>
      simp only [Relations.boundedFormula, qfFormulaSupport] at hP
      cases hws with
      | rel _ _ _ hts =>
        have hrel {l : ℕ} (r : Rel l) (us : Fin l → LRV.Term (Fin p.length ⊕ Fin (n + m)))
            (h : ∀ i, (us i).realize (Sum.elim p.values (tupleCode a b)) =
              (us i).realize (Sum.elim p.values (tupleCode a' b))) :
            (BoundedFormula.rel r us).Realize p.values (tupleCode a b) ↔
              (BoundedFormula.rel r us).Realize p.values (tupleCode a' b) := by
          change Structure.RelMap (L := LRV) r _ ↔ Structure.RelMap (L := LRV) r _
          have he : (fun i => (us i).realize (Sum.elim p.values (tupleCode a b))) =
              (fun i => (us i).realize (Sum.elim p.values (tupleCode a' b))) := funext h
          rw [he]
        have hsupp (i) (q) (hq : q ∈ rvTermSupport p E hp (ts i)) :
            iRv ((q.eval₂ E.subtype a).val) = iRv ((q.eval₂ E.subtype a').val) :=
          hP q (by
            change q ∈ (List.finRange _).flatMap (fun j => rvTermSupport p E hp (ts j))
            exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)
        cases R with
        | memUnits => exact hrel _ _ (fun i => rvTerm_eq_of_support p E hp (ts i) (hts i) a a' b (hsupp i))
        | rvLe => exact hrel _ _ (fun i => rvTerm_eq_of_support p E hp (ts i) (hts i) a a' b (hsupp i))
        | memVF =>
          have htrue (x : Fin n → VFType (M := M)) :
              (BoundedFormula.rel Rel.memVF ts).Realize p.values (tupleCode x b) := by
            have hs := CanonicalStructure.term_sort hM p.sorts (tupleSort n m)
              p.values (tupleCode x b) p.sorted (tupleCode_sorted x b) (ts 0) (hts 0)
            change Structure.RelMap (L := LRV) Rel.memVF (fun i => (ts i).realize _)
            have he : (fun i => (ts i).realize (Sum.elim p.values (tupleCode x b))) =
                (![(ts 0).realize (Sum.elim p.values (tupleCode x b))] : Fin 1 → M) := by
              funext i; fin_cases i; rfl
            rw [he]
            exact hs
          exact iff_of_true (htrue a) (htrue a')
        | memRV =>
          have htrue (x : Fin n → VFType (M := M)) :
              (BoundedFormula.rel Rel.memRV ts).Realize p.values (tupleCode x b) := by
            have hs := CanonicalStructure.term_sort hM p.sorts (tupleSort n m)
              p.values (tupleCode x b) p.sorted (tupleCode_sorted x b) (ts 0) (hts 0)
            change Structure.RelMap (L := LRV) Rel.memRV (fun i => (ts i).realize _)
            have he : (fun i => (ts i).realize (Sum.elim p.values (tupleCode x b))) =
                (![(ts 0).realize (Sum.elim p.values (tupleCode x b))] : Fin 1 → M) := by
              funext i; fin_cases i; rfl
            rw [he]
            exact hs
          exact iff_of_true (htrue a) (htrue a')
  | @imp φ ψ hφ hψ ihφ ihψ =>
    simp only [qfFormulaSupport] at hP
    cases hws with
    | imp _ hwφ hwψ =>
      exact imp_congr
        (ihφ hwφ (fun q hq => hP q (List.mem_append_left _ hq)))
        (ihψ hwψ (fun q hq => hP q (List.mem_append_right _ hq)))

private def complexToEE : ℂ →+* Remark815.EE ambient where
  toFun c := ⟨ambientComplexFieldHom ambient.e c, ⟨c, rfl⟩⟩
  map_one' := Subtype.ext (ambientComplexFieldHom ambient.e).map_one
  map_mul' x y := Subtype.ext ((ambientComplexFieldHom ambient.e).map_mul x y)
  map_zero' := Subtype.ext (ambientComplexFieldHom ambient.e).map_zero
  map_add' x y := Subtype.ext ((ambientComplexFieldHom ambient.e).map_add x y)

private def complexEquivEE : ℂ ≃+* Remark815.EE ambient :=
  RingEquiv.ofBijective complexToEE
    ⟨fun _ _ h => (ambientComplexFieldHom ambient.e).injective (congrArg Subtype.val h),
     fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩

private def toComplexPoly {n : ℕ} (q : MvPolynomial (Fin n) (Remark815.EE ambient)) :
    MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map complexEquivEE.symm.toRingHom q

private theorem cEval_toComplexPoly {n : ℕ}
    (q : MvPolynomial (Fin n) (Remark815.EE ambient)) (a : Fin n → VFU) :
    cEval (toComplexPoly q) a = q.eval₂ (Remark815.EE ambient).subtype a := by
  unfold cEval toComplexPoly Milnor.fN
  rw [MvPolynomial.map_map, MvPolynomial.eval_map]
  congr 1
  ext y
  exact congrArg Subtype.val (complexEquivEE.apply_symm_apply y)

private theorem elim_raw {n r : ℕ} (S : Set 𝕌)
    (hS : ∀ b ∈ S, iVF b → b ∈ Remark815.CC ambient)
    (G : Set (Fin n ⊕ Fin r → 𝕌)) (hG : S.Definable LRV G) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ w : Fin r → RV0U,
        (Sum.elim (vfValues a) (rvValues w) ∈ G ↔ Sum.elim (vfValues a') (rvValues w) ∈ G) := by
  let e : Fin n ⊕ Fin r ≃ Fin (n + r) := finSumFinEquiv
  let X : Set (Fin (n + r) → 𝕌) := {z | (∀ i, sortEval (tupleSort n r i) (z i)) ∧ z ∘ e ∈ G}
  have hsort : S.Definable LRV {z : Fin (n + r) → 𝕌 | ∀ i, sortEval (tupleSort n r i) (z i)} := by
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i =>
      ((definableAt_sort S (tupleSort n r i)).raw_definable).preimage_comp (fun _ : Fin 1 => i))
  have hX := raw_definableOver_sorted ambient.hc S (tupleSort n r) X
    (hsort.inter (hG.preimage_comp e)) (fun _ hx => hx.1)
  obtain ⟨p, φ, hqf, hws, he⟩ := hX.quantifier_free ambient.model
  let E := Remark815.EE ambient
  have hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFU) ∈ E :=
    fun i h => Remark815.CC_mem ambient (p.values i) (hS _ (p.mem_base i) h) h
  let L := qfFormulaSupport p E hp φ
  refine ⟨L.length, fun j => toComplexPoly (L.get j), fun a a' hrv w => ?_⟩
  have hP : ∀ q ∈ L, iRv ((q.eval₂ E.subtype a).val) = iRv ((q.eval₂ E.subtype a').val) := by
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    have hj := congrArg Subtype.val (hrv j)
    change iRv (cEval (toComplexPoly (L.get j)) a).val =
      iRv (cEval (toComplexPoly (L.get j)) a').val at hj
    rwa [cEval_toComplexPoly, cEval_toComplexPoly] at hj
  have hf (x : Fin n → VFU) :
      Sum.elim (vfValues x) (rvValues w) ∈ G ↔ φ.Realize p.values (tupleCode x w) := by
    have hcode : tupleCode x w ∘ e = Sum.elim (vfValues x) (rvValues w) := by
      funext i
      change Sum.elim (vfValues x) (rvValues w) (e.symm (e i)) = _
      rw [e.symm_apply_apply]
    have h1 : Sum.elim (vfValues x) (rvValues w) ∈ G ↔ tupleCode x w ∈ X := by
      change _ ↔ (∀ i, sortEval (tupleSort n r i) (tupleCode x w i)) ∧ tupleCode x w ∘ e ∈ G
      rw [hcode]
      exact (and_iff_right (tupleCode_sorted x w)).symm
    exact h1.trans ((Set.ext_iff.mp he (tupleCode x w)).trans
      (and_iff_right (tupleCode_sorted x w)))
  exact (hf a).trans ((qfFormula_iff_of_support p E hp φ hqf hws a a' w hP).trans (hf a').symm)

private theorem realCodeParameters_vf_mem {B : Base (M := 𝕌)}
    (hB : ∀ b ∈ B.real, iVF b → b ∈ Remark815.CC ambient)
    {r : ℕ} (c : ((volumeGammaSpace ambient.hc).power (Fin r)).domain) :
    ∀ b ∈ realCodeParameters B.real c, iVF b → b ∈ Remark815.CC ambient := by
  intro b hb hvf
  rcases hb with hb | ⟨⟨i, j⟩, rfl⟩
  · exact hB b hb hvf
  · have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst hj
    have hrv : iRV (c.val (i, (0 : Fin 1))) := (c.property i).1
    exact absurd hrv (TypedModelMap.not_rv_of_vf hvf)

end Helpers

/-- **Lemma 3.1 (elimination), with parameters.** Let `B` be a base whose `VF`-elements are
complex numbers; it may contain arbitrary `RV`-elements and arbitrary `Γ`-parameters, in particular
rational values. For a set `A ⊆ VF^n × RV₀^m` definable over `B` there are polynomials
`F_1, …, F_s ∈ ℂ[A]` such that, for all `a, a' ∈ VF(𝕌)^n`, `rv(F_j(a)) = rv(F_j(a'))` for all `j`
implies `A_a = A_{a'}`. -/
theorem lemma_3_1_params (B : Base (M := 𝕌)) (hB : ∀ b ∈ B.real, iVF b → b ∈ Remark815.CC ambient)
    {n m : ℕ} (A : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) n m)) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ w : Fin m → RV0U, ((a, w) ∈ A.carrier ↔ (a', w) ∈ A.carrier) := by
  obtain ⟨r, δ, _, hImag⟩ := A.definable
  obtain ⟨c, hc⟩ := ((volumeGammaSpace ambient.hc).power (Fin r)).onto δ
  have hDef : (rawMixedSpace (M := 𝕌) n m).Definable (realCodeParameters B.real c) A.carrier :=
    hImag.over_real_code c hc
  obtain ⟨s, F, hF⟩ := elim_raw (realCodeParameters B.real c)
    (realCodeParameters_vf_mem hB c)
    ((rawMixedSpace (M := 𝕌) n m).preimage A.carrier) hDef
  refine ⟨s, F, fun a a' hrv w => ?_⟩
  have hmem (x : Fin n → VFU) :
      (x, w) ∈ A.carrier ↔
        Sum.elim (vfValues x) (rvValues w) ∈ (rawMixedSpace (M := 𝕌) n m).preimage A.carrier := by
    have h := (rawMixedSpace (M := 𝕌) n m).preimage_decode A.carrier
      ⟨mixedValues (x, w), mixedValues_mem_domain (x, w)⟩
    rw [decode_mixedValues] at h
    exact h.symm
  exact (hmem a).trans ((hF a a' hrv w).trans (hmem a').symm)

/-- **Lemma 3.1 (elimination).** Let `ξ(a, w)` be a formula over `ℂ`, where `a` is a tuple of
`VF`-variables and the other free variables `w` range over `RV₀`. Then there are polynomials
`F_1, …, F_s ∈ ℂ[A]` such that, for all tuples `a, a'` in `𝕌`, `rv(F_j(a)) = rv(F_j(a'))` for
all `j` implies `ξ(a, 𝕌) = ξ(a', 𝕌)`. -/
theorem lemma_3_1 {n m : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n m)) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ w : Fin m → RV0U, ((a, w) ∈ A.carrier ↔ (a', w) ∈ A.carrier) :=
  lemma_3_1_params C_base (fun _ hb _ => hb) A

/-- **Lemma 3.1 over `𝕊₀ = ℂ ∪ ℚ`**: the case of the rational values as parameters. -/
theorem lemma_3_1_S0 {n m : ℕ} (A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n m)) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ w : Fin m → RV0U, ((a, w) ∈ A.carrier ↔ (a', w) ∈ A.carrier) :=
  lemma_3_1_params S0_base (fun _ hb _ => hb) A

/-- **Lemma 3.1 (elimination), with `Γ`-variables and parameters.** As `lemma_3_1_params`, for a
set `A ⊆ VF^n × RV₀^m × Γ^k`, so that the free variables other than `a` range over `RV₀` or `Γ`. -/
theorem lemma_3_1_gamma_params (B : Base (M := 𝕌))
    (hB : ∀ b ∈ B.real, iVF b → b ∈ Remark815.CC ambient) {n m k : ℕ}
    (A : GammaGroundDefSet ambient.hc B
      ((rawMixedSpace (M := 𝕌) n m).prod ((volumeGammaSpace ambient.hc).power (Fin k)))) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ (w : Fin m → RV0U) (γ : Fin k → GammaU),
        (((a, w), γ) ∈ A.carrier ↔ ((a', w), γ) ∈ A.carrier) := by
  let Q := (rawMixedSpace (M := 𝕌) n m).prod ((volumeGammaSpace ambient.hc).power (Fin k))
  obtain ⟨r, δ, _, hImag⟩ := A.definable
  obtain ⟨c, hc⟩ := ((volumeGammaSpace ambient.hc).power (Fin r)).onto δ
  have hDef : Q.Definable (realCodeParameters B.real c) A.carrier :=
    hImag.over_real_code c hc
  let g : Q.Index → Fin n ⊕ Fin (m + k) :=
    Sum.elim (Sum.map id (Fin.castAdd k)) (fun p => Sum.inr (Fin.natAdd m p.1))
  let G : Set (Fin n ⊕ Fin (m + k) → 𝕌) := (fun z => z ∘ g) ⁻¹' Q.preimage A.carrier
  have hG : (realCodeParameters B.real c).Definable LRV G := hDef.preimage_comp g
  obtain ⟨s, F, hF⟩ := elim_raw (realCodeParameters B.real c)
    (realCodeParameters_vf_mem hB c) G hG
  refine ⟨s, F, fun a a' hrv w γ => ?_⟩
  obtain ⟨d, hd⟩ := ((volumeGammaSpace ambient.hc).power (Fin k)).onto γ
  let w' : Fin (m + k) → RV0U := Fin.append w (fun l => ⟨d.val (l, (0 : Fin 1)), (d.property l).1⟩)
  have hmem (x : Fin n → VFU) :
      ((x, w), γ) ∈ A.carrier ↔ Sum.elim (vfValues x) (rvValues w') ∈ G := by
    have hcomp : Sum.elim (vfValues x) (rvValues w') ∘ g = Sum.elim (mixedValues (x, w)) d.val := by
      funext idx
      rcases idx with (i | j) | ⟨l, p⟩
      · rfl
      · simp only [Function.comp_apply, g, Sum.elim_inl, Sum.map_inr, Sum.elim_inr, rvValues,
          w', Fin.append_left]
        rfl
      · have hp : p = (0 : Fin 1) := Fin.eq_zero p
        subst hp
        simp only [Function.comp_apply, g, Sum.elim_inr, rvValues, w', Fin.append_right]
    have hdom : Sum.elim (mixedValues (x, w)) d.val ∈ Q.domain :=
      ⟨mixedValues_mem_domain (x, w), d.property⟩
    have hdec : Q.decode ⟨Sum.elim (mixedValues (x, w)) d.val, hdom⟩ = ((x, w), γ) := by
      apply Prod.ext
      · exact decode_mixedValues (x, w)
      · exact hd
    have h := Q.preimage_decode A.carrier ⟨Sum.elim (mixedValues (x, w)) d.val, hdom⟩
    rw [hdec] at h
    change ((x, w), γ) ∈ A.carrier ↔
      Sum.elim (vfValues x) (rvValues w') ∘ g ∈ Q.preimage A.carrier
    rw [hcomp]
    exact h.symm
  exact (hmem a).trans ((hF a a' hrv w').trans (hmem a').symm)

/-- **Lemma 3.1 (elimination), with `Γ`-variables.** As `lemma_3_1`, when the free variables
other than `a` range over `RV₀` or `Γ`. -/
theorem lemma_3_1_gamma {n m k : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base
      ((rawMixedSpace (M := 𝕌) n m).prod ((volumeGammaSpace ambient.hc).power (Fin k)))) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ (w : Fin m → RV0U) (γ : Fin k → GammaU),
        (((a, w), γ) ∈ A.carrier ↔ ((a', w), γ) ∈ A.carrier) :=
  lemma_3_1_gamma_params C_base (fun _ hb _ => hb) A

/-- **Lemma 3.1 over `𝕊₀ = ℂ ∪ ℚ`, with `Γ`-variables.** -/
theorem lemma_3_1_gamma_S0 {n m k : ℕ}
    (A : GammaGroundDefSet ambient.hc S0_base
      ((rawMixedSpace (M := 𝕌) n m).prod ((volumeGammaSpace ambient.hc).power (Fin k)))) :
    ∃ (s : ℕ) (F : Fin s → MvPolynomial (Fin n) ℂ), ∀ a a' : Fin n → VFU,
      (∀ j, rvU (cEval (F j) a) = rvU (cEval (F j) a')) →
      ∀ (w : Fin m → RV0U) (γ : Fin k → GammaU),
        (((a, w), γ) ∈ A.carrier ↔ ((a', w), γ) ∈ A.carrier) :=
  lemma_3_1_gamma_params S0_base (fun _ hb _ => hb) A

end AllExponent.Section3
