import AllExponentSection8.RemarkSlice

/-! # Section 8: the coefficients of Remark 8.2 are constructible functions of `α`

For a piece `Z × D^♯` of Proposition 7.5 and `m ∈ ℤ⁺`, the coefficient
`α ↦ χ_b{t ∈ D : m α_P(t) + e_P(t) = 1, m α_P(t) = α}` of `E_P(m)` in the presentation of
`𝒞_{q,c;m}(α)` (`remark_8_2_presentation`, `RemarkPresentation`) is a constructible function of
`α`: it is constant on the cells of the partition of `ℚ` cut out by finitely many rational points
(the points themselves and the open intervals between them) (`contactSliceCell_piecewiseConstant`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section8

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7

private theorem ratVal_le_iff {a b : ℚ} : ratVal a ≤ ratVal b ↔ a ≤ b :=
  DiamondIntegral.Section8.Hm.qpow_le_iff ambient

private theorem ratVal_lt_iff {a b : ℚ} : ratVal a < ratVal b ↔ a < b :=
  DiamondIntegral.Section8.Hm.qpow_lt_iff ambient

private theorem ratVal_inj {a b : ℚ} : ratVal a = ratVal b ↔ a = b :=
  ⟨fun h => le_antisymm (ratVal_le_iff.mp h.le) (ratVal_le_iff.mp h.ge), fun h => h ▸ rfl⟩

private theorem ratVal_closure_S (q : ℚ) :
    GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

open DiamondIntegral.Section4 in
private theorem gammaProd_map_definable (B : Base (M := 𝕌)) {m : ℕ} {α : Type*} (s : Finset α)
    (h : α → (Fin m → GammaU) → GammaU)
    (hh : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (h a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, h a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := m) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hh a (Finset.mem_insert_self a s))
      (ih fun b hb => hh b (Finset.mem_insert_of_mem hb))

open DiamondIntegral.Section4 in
private theorem monomial_map_definable (B : Base (M := 𝕌)) {m : ℕ} (a : Fin m → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin m → GammaU => monomial s a) :=
  gammaProd_map_definable B Finset.univ (fun i s => s i ^ a i) fun i _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B i) (a i)

open DiamondIntegral.Section4 in
private theorem relOpenRatCone_definable_S {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : GammaOrderLogic.GammaDefinable S_base D := by
  obtain ⟨-, EqSet, IneqSet, rfl⟩ := hD
  have hset :
      {s : Fin k → GammaU | (∀ a ∈ EqSet, monomial s a = 1) ∧ ∀ c ∈ IneqSet, 1 < monomial s c} =
        (⋂ a : EqSet, {s : Fin k → GammaU | monomial s a.val = 1}) ∩
          (⋂ c : IneqSet, {s : Fin k → GammaU | 1 < monomial s c.val}) := by
    ext s
    simp
  rw [hset]
  refine GammaRelationLogic.inter_definable_base S_base _ _ ?_ ?_
  · refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun a => ?_
    exact GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base a.val)
      (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
        (GammaGroupNames.one_definable_base S_base))
  · refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun c => ?_
    exact GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
        (GammaGroupNames.one_definable_base S_base))
      (monomial_map_definable S_base c.val)

open DiamondIntegral.Section4 in
private theorem monomial_eq_ratVal_definable_S {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin k → GammaU | monomial s a = ratVal q} :=
  GammaDefinableMaps.equal_maps_definable S_base _ _
    (monomial_map_definable S_base a)
    (GammaDefinableMaps.constant_definable S_base (ratVal q) (ratVal_closure_S q))

open DiamondIntegral.Section4 in
private theorem contactSliceCell_definable_S (P : ConePiece 2) (m : ℕ) (α : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (contactSliceCell P m α) := by
  have hset : contactSliceCell P m α =
      P.D ∩ ({t : Fin P.k → GammaU | monomial t ((m : ℤ) • P.a 0 + P.a 1) = ratVal 1} ∩
        {t : Fin P.k → GammaU | monomial t ((m : ℤ) • P.a 0) = ratVal α}) := by
    ext t
    simp only [contactSliceCell, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hset]
  exact GammaRelationLogic.inter_definable_base S_base _ _
    (relOpenRatCone_definable_S P.D_cone)
    (GammaRelationLogic.inter_definable_base S_base _ _
      (monomial_eq_ratVal_definable_S _ 1)
      (monomial_eq_ratVal_definable_S _ α))

open DiamondIntegral.Section4 in
private theorem monomial_snocGraph_definable_S {k : ℕ} {B : Set (Fin k → GammaU)}
    (hB : GammaOrderLogic.GammaDefinable S_base B) (c : Fin k → ℤ) :
    GammaOrderLogic.GammaDefinable S_base
      {p : Fin (k + 1) → GammaU | Fin.init p ∈ B ∧ p (Fin.last k) = monomial (Fin.init p) c} :=
  GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.preimage_definable_base S_base B hB Fin.castSucc)
    (GammaDefinableMaps.equal_maps_definable S_base _ _
      (GammaDefinableMaps.projection_definable S_base (Fin.last k))
      (GammaDefinableMaps.reindex_definable S_base _ (monomial_map_definable S_base c) Fin.castSucc))

open DiamondIntegral.Section4 in
private theorem join_unary_eq_snoc {α : Type*} {k : ℕ} (x : Fin k → α) (s : Fin 1 → α) :
    FiniteTupleBlocks.join 1 k x s ∘ Fin.cast (Nat.add_comm k 1) = Fin.snoc x (s 0) := by
  induction k with
  | zero =>
    funext i
    have hi : i = Fin.last 0 := Fin.ext (by have h := i.isLt; omega)
    rw [hi]
    change s 0 = @Fin.snoc 0 (fun _ => α) x (s 0) (Fin.last 0)
    rw [Fin.snoc_last]
  | succ k ih =>
    have he : FiniteTupleBlocks.join 1 (k + 1) x s ∘ Fin.cast (Nat.add_comm (k + 1) 1) =
        Fin.cons (x 0) (FiniteTupleBlocks.join 1 k (Fin.tail x) s ∘ Fin.cast (Nat.add_comm k 1)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [FiniteTupleBlocks.join, Function.comp_def]
      · simp [FiniteTupleBlocks.join, Function.comp_def]
    rw [he, ih (Fin.tail x), Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]

open DiamondIntegral.Section4 in
private def slicePrefixIndicator {k : ℕ}
    (D : Set (Fin (k + 1) → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D) :
    GammaIntegerFamilies.familySubgroup S_base (1 + k) :=
  GammaCoordinatePullback.pullback S_base (finCongr (Nat.add_comm k 1))
    (GammaIndicators.indicatorFamily S_base D hD)

open DiamondIntegral.Section4 in
private def slicePrefixIntegral {k : ℕ}
    (D : Set (Fin (k + 1) → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D) :
    GammaIntegerFamilies.familySubgroup S_base 1 :=
  GammaPrefixIntegration.integratePrefix S_context.model00 S_context.uncountable.le
    S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded 1 k
    (slicePrefixIndicator D hD)

open DiamondIntegral.Section4 in
private theorem slicePrefixIntegral_eval {k : ℕ}
    (D : Set (Fin (k + 1) → GammaU)) (hD : GammaOrderLogic.GammaDefinable S_base D)
    (s : Fin 1 → GammaU) :
    (slicePrefixIntegral D hD).val s =
      chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) (polyFibre D (s 0)) := by
  have hγ := GammaParameterExtension.finite_gamma_extension_small S_context.uncountable.le S_base
    S_context.small_gamma s
  have hD' := GammaRelationLogic.preimage_definable_base S_base D hD
    (Fin.cast (Nat.add_comm k 1))
  have hs := GammaBlockSlices.slice_definable_base S_base 1 k _ hD' s
  change GammaOrderLogic.GammaDefinable _ {x | FiniteTupleBlocks.join 1 k x s ∘ Fin.cast (Nat.add_comm k 1) ∈ D} at hs
  simp_rw [join_unary_eq_snoc] at hs
  rw [slicePrefixIntegral, GammaPrefixIntegration.integratePrefix_fibre]
  unfold chiOf
  rw [dite_eq_left ⟨hs, S_context.small_real, hγ⟩]
  congr 1
  apply Subtype.ext
  funext x
  change (if FiniteTupleBlocks.join 1 k x s ∘ Fin.cast (Nat.add_comm k 1) ∈ D then (1 : ℤ) else 0) =
    if Fin.snoc x (s 0) ∈ D then (1 : ℤ) else 0
  rw [join_unary_eq_snoc]

open DiamondIntegral.Section4 in
private theorem chiOf_withGamma_eq {k m : ℕ} (s : Fin m → GammaU)
    (E : Set (Fin k → GammaU)) (hE : GammaOrderLogic.GammaDefinable S_base E) :
    chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) E = chiOf S_base E := by
  let B' := GammaBaseExtension.withGamma S_base (Set.range s)
  have hE' : GammaOrderLogic.GammaDefinable B' E :=
    GammaBaseExtension.gammaRelation_extend S_base (Set.range s) hE
  have hγ' : Cardinal.mk B'.gamma < ambient.G.κ :=
    GammaParameterExtension.finite_gamma_extension_small S_context.uncountable.le S_base
      S_context.small_gamma s
  unfold chiOf
  rw [dite_eq_left ⟨hE', S_context.small_real, hγ'⟩,
    dite_eq_left ⟨hE, S_context.small_real, S_context.small_gamma⟩]
  exact GammaIntegralCongruence.integrateAll_congr S_context.model00 S_context.uncountable.le
    S_context.saturated B' S_base S_context.small_real hγ' S_context.small_real
    S_context.small_gamma EulerKind.bounded k
    (GammaIndicators.indicatorFamily B' E hE') (GammaIndicators.indicatorFamily S_base E hE)
    (fun _ => rfl)

open DiamondIntegral.Section2.GammaStable in
open DiamondIntegral.Section4 in
private theorem halfspaceBoolean_of_definable_S {n : ℕ} {X : Set (Fin n → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    HalfspaceBoolean (substructureValues (Substructure.closure LRV (ambient.G.real : Set 𝕌))) X := by
  have hX' : GammaOrderLogic.GammaDefinable (DiamondIntegral.Section8.PuiseuxValues.base ambient) X :=
    hX.eliminate_definable_params (fun a ha => (subset_closureBase _).1 ha) ambient.hγ
  exact gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous (ambient.G.real : Set 𝕌) ambient.G.small_real X
    (DiamondIntegral.Section8.GammaCells.codeSet_definable ambient.hc _ hX')

open DiamondIntegral.Section2.GammaStable in
open DiamondIntegral.Section4 in
open DiamondIntegral.Section8.GammaCells (ι ι_le_iff ι_qpow ι_zpow_rat) in
private theorem unary_definable_rational_cuts {X : Set (Fin 1 → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    ∃ pts : Finset ℚ, ∀ s s' : GammaU,
      (∀ q ∈ pts, (s < ratVal q ↔ s' < ratVal q) ∧ (s = ratVal q ↔ s' = ratVal q)) →
        ((fun _ : Fin 1 => s) ∈ X ↔ (fun _ : Fin 1 => s') ∈ X) := by
  have h := halfspaceBoolean_of_definable_S hX
  clear hX
  induction h with
  | halfspace a δ hδ =>
    obtain ⟨q, rfl⟩ := DiamondIntegral.Section8.PuiseuxValues.substructureValues_rational ambient δ hδ
    let c : ℚ := a 0
    refine ⟨{q / c}, fun s s' hss => ?_⟩
    have hcut := hss (q / c) (Finset.mem_singleton_self _)
    have hcomp : ∀ x : GammaU, x ^ a 0 ≤ ratVal q ↔ c • ι x ≤ q • ι tVal := fun x => by
      rw [← ι_le_iff, ι_zpow_rat, ι_qpow]
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_one, hcomp]
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have he : c • ι (ratVal (q / c)) = q • ι tVal := by
        rw [ι_qpow, smul_smul, show c * (q / c) = q by field_simp [ne_of_lt hc] ]
      have he' (x : GammaU) : c • ι x ≤ q • ι tVal ↔ ¬ x < ratVal (q / c) := by
        rw [← he]
        exact (smul_le_smul_iff_of_neg_left (b₁ := ι x) (b₂ := ι (ratVal (q / c))) hc).trans
          (ι_le_iff.trans (not_lt (a := x) (b := ratVal (q / c))).symm)
      simpa only [he'] using not_congr hcut.1
    · simp [hc]
    · have he : c • ι (ratVal (q / c)) = q • ι tVal := by
        rw [ι_qpow, smul_smul, show c * (q / c) = q by field_simp [ne_of_gt hc] ]
      have he' (x : GammaU) : c • ι x ≤ q • ι tVal ↔ x < ratVal (q / c) ∨ x = ratVal (q / c) := by
        rw [← he]
        exact (smul_le_smul_iff_of_pos_left (b₁ := ι x) (b₂ := ι (ratVal (q / c))) hc).trans
          (ι_le_iff.trans (le_iff_lt_or_eq (a := x) (b := ratVal (q / c))))
      simpa only [he'] using or_congr hcut.1 hcut.2
  | compl _ ih =>
    obtain ⟨pts, hp⟩ := ih
    exact ⟨pts, fun s s' hss => not_congr (hp s s' hss)⟩
  | inter _ _ ih ih' =>
    obtain ⟨pts, hp⟩ := ih
    obtain ⟨pts', hp'⟩ := ih'
    exact ⟨pts ∪ pts', fun s s' hss => and_congr
      (hp s s' fun q hq => hss q (Finset.mem_union_left _ hq))
      (hp' s s' fun q hq => hss q (Finset.mem_union_right _ hq))⟩
  | univ => exact ⟨∅, fun _ _ _ => Iff.rfl⟩

/-- **Remark 8.2 (the coefficients are constructible).** For a piece `Z × D^♯` of Proposition 7.5
and `m ∈ ℕ`, there are finitely many rational points such that
`α ↦ χ_b{t ∈ D : m α_P(t) + e_P(t) = 1, m α_P(t) = α}` is constant on each cell of the partition of
`ℚ` that they cut out (each point, and each open interval between consecutive points, together with
the two unbounded intervals). -/
theorem contactSliceCell_piecewiseConstant (P : ConePiece 2) (m : ℕ) :
    ∃ pts : Finset ℚ, ∀ α α' : ℚ,
      (∀ w ∈ pts, (α < w ↔ α' < w) ∧ (α = w ↔ α' = w)) →
        chiOf S_base (contactSliceCell P m α) = chiOf S_base (contactSliceCell P m α') := by
  let B : Set (Fin P.k → GammaU) :=
    {t ∈ P.D | monomial t ((m : ℤ) • P.a 0 + P.a 1) = ratVal 1}
  have hB : DiamondIntegral.Section4.GammaOrderLogic.GammaDefinable S_base B :=
    DiamondIntegral.Section4.GammaRelationLogic.inter_definable_base S_base _ _
      (relOpenRatCone_definable_S P.D_cone)
      (monomial_eq_ratVal_definable_S _ 1)
  let D : Set (Fin (P.k + 1) → GammaU) :=
    {p | Fin.init p ∈ B ∧ p (Fin.last P.k) = monomial (Fin.init p) ((m : ℤ) • P.a 0)}
  have hD : DiamondIntegral.Section4.GammaOrderLogic.GammaDefinable S_base D :=
    monomial_snocGraph_definable_S hB ((m : ℤ) • P.a 0)
  have hfibre (α : ℚ) : polyFibre D (ratVal α) = contactSliceCell P m α := by
    ext t
    simp only [polyFibre, D, B, contactSliceCell, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
      and_assoc, eq_comm (a := ratVal α)]
  let F := slicePrefixIntegral D hD
  choose ptsOf hptsOf using fun c : ℤ => unary_definable_rational_cuts (F.property.2 c)
  let J := F.property.1.toFinset
  refine ⟨J.biUnion ptsOf, fun α α' hα => ?_⟩
  let u : Fin 1 → GammaU := fun _ => ratVal α
  let u' : Fin 1 → GammaU := fun _ => ratVal α'
  let c := F.val u
  have hc : c ∈ J := F.property.1.mem_toFinset.mpr ⟨u, rfl⟩
  have heq : F.val u' = c := (hptsOf c (ratVal α) (ratVal α') fun w hw => by
    have hw' := hα w (Finset.mem_biUnion.mpr ⟨c, hc, hw⟩)
    rwa [ratVal_lt_iff, ratVal_lt_iff, ratVal_inj, ratVal_inj]).mp rfl
  have heval (β : ℚ) : F.val (fun _ : Fin 1 => ratVal β) = chiOf S_base (contactSliceCell P m β) := by
    rw [slicePrefixIntegral_eval D hD (fun _ : Fin 1 => ratVal β), hfibre β]
    exact chiOf_withGamma_eq (fun _ : Fin 1 => ratVal β) (contactSliceCell P m β)
      (contactSliceCell_definable_S P m β)
  exact (heval α).symm.trans (heq.symm.trans (heval α'))

end AllExponent.Section8
