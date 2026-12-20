import AllExponentSection8.Basic

/-! # Section 8: Remark 8.2 (the contact term as an integral over `(0, 1)`)

For a slope `q = p/r`, `c ∈ ℂ`, `m ∈ ℤ⁺` and rational `α`, put

  `𝒞_{q,c;m}(α) = 𝒮_{g^m (U − c)}([v(U − c) > 0, m v(g) = α])`

(`contactSlice`; the slice of the contact set `{g ≠ 0, v(U − c) > 0}` of Definition 7.4 on which
`v(g^m) = α`). It is Section 5's slice function `A_g` for the triple (contact set, `g^m (U − c)`,
`g^m`).

* `remark_8_2_presentation_cells`: by Lemma 4.5, `𝒞_{q,c;m}(α)` is a combination of some fixed
  classes `E_ν` with coefficients `α ↦ χ_b(𝒟_ν ∩ {last coordinate = α})`, which are constructible
  functions of `α`, constant on the cells cut out by finitely many rational points. The paper's
  statement, with a presentation as in Proposition 7.5 and its classes `E_ν(m)`, is
  `remark_8_2_presentation` (`RemarkPresentation`).
* `remark_8_2_walls`: for `m = dp`, the functions `α ↦ 𝒞_{q,c;dp}(α)`, `c^d = −1`, are step
  functions, constant off one finite set of walls `W ⊆ ℚ⁺`, so their integrals over the rational
  polyhedral set `(0, 1)` are defined (Section 5's `stepIntegral`).
* **Remark 8.2** (`remark_8_2`): with `N = dp`, since `χ_b((0, 1)) = −1`,
  `K_q(d) = ∑_{c^d = −1} ∫_{(0, 1)} (𝒞_{q,c;N}(α) − D_q(c)) dχ_b(α)`.
  The paper derives it from polyhedral Fubini (Lemma 4.1); here it follows from Proposition 5.1 (b)
  for the triple above (`𝒮_{g^N (U − c)}([v(U − c) > 0, N v(g) ∈ (0, 1)])` is the integral of the
  slice function), and `C_q(c; N)` is that integral because `0 < N v(g) < 1` on the Milnor fiber of
  `g^N (U − c)` on the contact set when `v(g) > 0`.

The sentence "the proof of Theorem 7.6 shows that it vanishes whenever the exact fibers are uniformly
presented on the relevant leading polydiscs" is `remark_8_2_integrand_eq_zero` (`RemarkSlice`). The
remaining sentences of the remark (the vanishing of the integrand for large exponents shown by
Fichou and Yin, and that bounded Euler integration can annihilate a nonzero constructible function,
so that `K_q(d) = 0` does not imply that the integrand vanishes) are commentary, not statements. -/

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

/-! ## The open interval `(a, b)` -/

/-- The open interval `(a, b) = {s ∈ Γ : a < s < b}`. -/
def ratIoo (a b : ℚ) : Set (Fin 1 → GammaU) := {s | ratVal a < s 0 ∧ s 0 < ratVal b}

theorem isRationalPolyhedralSet_ratIoo (a b : ℚ) : IsRationalPolyhedralSet (ratIoo a b) := by
  have hneg : ratVal (-b) = (ratVal b)⁻¹ := by
    have h := DiamondIntegral.Section8.Truncation.qpow_add' ambient b (-b)
    rw [add_neg_cancel, DiamondIntegral.Section8.Hm.qpow_zero' ambient] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  refine ⟨2, ![![1], ![-1] ], ![a, -b], fun c => !(c 0) && !(c 1), ?_⟩
  ext s
  simp only [ratIoo, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_one, hneg, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_le, inv_lt_inv_iff]

private theorem ratVal_zero_remark : ratVal 0 = 1 :=
  DiamondIntegral.Section8.Hm.qpow_zero' ambient

private theorem ratIoo_zero_pos : ∀ s ∈ ratIoo 0 1, 1 < s 0 := by
  intro s hs
  exact ratVal_zero_remark ▸ hs.1

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ## The integrand -/

/-- `𝒞_{q,c;m}(α) = 𝒮_{g^m (U − c)}([v(U − c) > 0, m v(g) = α])`: the slice `v(g^m) = α` of the
contact set `{g ≠ 0, v(U − c) > 0}`, with the function `g^m (U − c)`; Section 5's slice function
`A_g` for the contact set, `g^m (U − c)` and `g^m`, regarded over `𝕊₀`. -/
def contactSlice (q : ℚ) (c : ℂ) (m : ℕ) (α : ℚ) : KMuHatVar :=
  sliceG (setCToS0 (contactSet A g f q c))
    (mapCToS0 ((contactMap A g f q c m).restrict (contactSet_subset A g f q c)))
    (mapCToS0 ((powMap g m).restrict (contactSet_subset A g f q c))) α

/-- **Remark 8.2, a uniform presentation by Lemma 4.5.** A presentation retaining the value `α`
expresses `𝒞_{q,c;m}(α)` as a combination of fixed classes `E_ν ∈ K^μ̂ Var_ℂ` whose coefficients
`α ↦ χ_b(𝒟_ν ∩ {last coordinate = α})` are constructible functions of `α`, for rational polyhedral
sets `𝒟_ν` independent of `α`; the coefficients are constant on the cells cut out by finitely many
rational points (`PiecewiseConstantChi`). The paper's statement, with a presentation as in
Proposition 7.5 and its classes `E_ν(m)`, is `remark_8_2_presentation`. -/
theorem remark_8_2_presentation_cells (q : ℚ) (c : ℂ) (m : ℕ) :
    ∃ (N : ℕ) (E : Fin N → KMuHatVar) (k : Fin N → ℕ) (𝒟 : ∀ ν, Set (Fin (k ν + 1) → GammaU)),
      (∀ ν, IsRationalPolyhedralSet (𝒟 ν)) ∧ PiecewiseConstantChi k 𝒟 ∧
      ∀ α : ℚ, contactSlice A g f q c m α = ∑ ν, chiOf S_base (polyOver (𝒟 ν) (ratPoint α)) • E ν := by
  let B := setCToS0 (contactSet A g f q c)
  let H := mapCToS0 ((contactMap A g f q c m).restrict (contactSet_subset A g f q c))
  let φ := mapCToS0 ((powMap g m).restrict (contactSet_subset A g f q c))
  have hφ (x : B) : (φ x).val 0 ≠ 0 := by
    obtain ⟨a, ha, hg, _⟩ := x.property
    have he : (⟨x.val, contactSet_subset A g f q c x.property⟩ : A) = a :=
      Subtype.ext ha.symm
    change (g ⟨x.val, contactSet_subset A g f q c x.property⟩).val 0 ^ m ≠ 0
    rw [he]
    exact pow_ne_zero m hg
  obtain ⟨N, E, k, 𝒟, h𝒟, hformula, _, hconst⟩ := lemma_4_5_ab B H φ hφ
  exact ⟨N, E, k, 𝒟, h𝒟, hconst, fun α =>
    hformula (ratPoint α) (isRationalPolyhedralSet_ratPoint α)⟩

private theorem contactConstantOffWalls_mono {X : Type*} {W W' : Finset ℚ} (hsub : W ⊆ W')
    {F : ℚ → X} (hF : ConstantOffWalls W F) : ConstantOffWalls W' F :=
  fun s s' hs hs' hsW' hs'W' hside =>
    hF s s' hs hs' (fun h => hsW' (hsub h)) (fun h => hs'W' (hsub h))
      (fun w hw => hside w (hsub hw))

/-- **Remark 8.2 (the integrand is a step function).** For every `d`, there is a finite set
`W ⊆ ℚ⁺` off which every `α ↦ 𝒞_{q,c;dp}(α)`, `c^d = −1`, is constant on the components of
`ℚ⁺ ∖ W`. -/
theorem remark_8_2_walls (q : ℚ) (d : ℕ) :
    ∃ W : Finset ℚ, (∀ w ∈ W, 0 < w) ∧
      ∀ c ∈ negOneRoots d, ConstantOffWalls W (contactSlice A g f q c (d * q.num.natAbs)) := by
  have hex (c : ℂ) : ∃ V : Finset ℚ, (∀ w ∈ V, 0 < w) ∧
      ConstantOffWalls V (contactSlice A g f q c (d * q.num.natAbs)) := by
    obtain ⟨V, hV⟩ := proposition_5_1_a (setCToS0 (contactSet A g f q c))
      (mapCToS0 ((contactMap A g f q c (d * q.num.natAbs)).restrict (contactSet_subset A g f q c)))
      (mapCToS0 ((powMap g (d * q.num.natAbs)).restrict (contactSet_subset A g f q c)))
    exact ⟨V, hV.1, hV.2.1⟩
  let walls (c : ℂ) : Finset ℚ := Classical.choose (hex c)
  have hwalls (c : ℂ) := Classical.choose_spec (hex c)
  refine ⟨(negOneRoots d).biUnion walls, ?_, ?_⟩
  · intro w hw
    obtain ⟨c, _, hcw⟩ := Finset.mem_biUnion.mp hw
    exact (hwalls c).1 w hcw
  · intro c hc
    have hsub : walls c ⊆ (negOneRoots d).biUnion walls := by
      intro w hw
      exact Finset.mem_biUnion.mpr ⟨c, hc, hw⟩
    exact contactConstantOffWalls_mono hsub (hwalls c).2

private theorem ratVal_le_iff {a b : ℚ} : ratVal a ≤ ratVal b ↔ a ≤ b :=
  DiamondIntegral.Section8.Hm.qpow_le_iff ambient

private theorem ratVal_lt_iff {a b : ℚ} : ratVal a < ratVal b ↔ a < b :=
  DiamondIntegral.Section8.Hm.qpow_lt_iff ambient

private theorem ratVal_inj {a b : ℚ} : ratVal a = ratVal b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm (ratVal_le_iff.mp h.le) (ratVal_le_iff.mp h.ge)
  · intro h
    rw [h]

private theorem cellMid_gt (W : Finset ℚ) (w : ℚ) : w < cellMid W w := by
  unfold cellMid
  split_ifs with h
  · have hm : w < (W.filter (fun x => w < x)).min' h :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    linarith
  · linarith

private theorem cellMid_lt_iff {W : Finset ℚ} {w v : ℚ} (hv : v ∈ W) :
    cellMid W w < v ↔ w < v := by
  constructor
  · intro hlt
    exact (cellMid_gt W w).trans hlt
  · intro hwv
    have hmem : v ∈ W.filter (fun x => w < x) := Finset.mem_filter.mpr ⟨hv, hwv⟩
    have hne : (W.filter (fun x => w < x)).Nonempty := ⟨v, hmem⟩
    unfold cellMid
    rw [dite_eq_left hne]
    have hle : (W.filter (fun x => w < x)).min' hne ≤ v := Finset.min'_le _ v hmem
    have hgt : w < (W.filter (fun x => w < x)).min' hne :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    linarith

private theorem cellMid_not_mem (W : Finset ℚ) (w : ℚ) : cellMid W w ∉ W := by
  intro hmem
  have hlt := (cellMid_lt_iff hmem).mpr (cellMid_gt W w)
  exact lt_irrefl _ hlt

private theorem posCell_eq_of_inter {W : Finset ℚ} {r₁ r₂ : ℚ}
    (hr₁ : r₁ ∈ cellReps W) (hr₂ : r₂ ∈ cellReps W) {s : Fin 1 → GammaU}
    (hs₁ : s ∈ posCell W r₁) (hs₂ : s ∈ posCell W r₂) : r₁ = r₂ := by
  let Wp := W.filter (fun x => 0 < x)
  have hrel : ∀ w ∈ Wp, (r₁ < w ↔ r₂ < w) ∧ (r₁ = w ↔ r₂ = w) := by
    intro w hw
    obtain ⟨hwW, hwpos⟩ := Finset.mem_filter.mp hw
    have h1 := hs₁.2 w hwW hwpos
    have h2 := hs₂.2 w hwW hwpos
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  by_cases h1 : r₁ ∈ Wp
  · exact ((hrel r₁ h1).2.mp rfl).symm
  · by_cases h2 : r₂ ∈ Wp
    · exact (hrel r₂ h2).2.mpr rfl
    · have hm1 : r₁ ∈ (insert 0 Wp).image (cellMid Wp) := by
        rcases Finset.mem_union.mp hr₁ with h | h
        · exact absurd h h1
        · exact h
      have hm2 : r₂ ∈ (insert 0 Wp).image (cellMid Wp) := by
        rcases Finset.mem_union.mp hr₂ with h | h
        · exact absurd h h2
        · exact h
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hm2
      have hw₁0 : 0 ≤ w₁ := by
        rcases Finset.mem_insert.mp hw₁ with rfl | h
        · exact le_rfl
        · exact (Finset.mem_filter.mp h).2.le
      have hw₂0 : 0 ≤ w₂ := by
        rcases Finset.mem_insert.mp hw₂ with rfl | h
        · exact le_rfl
        · exact (Finset.mem_filter.mp h).2.le
      rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
      · have hw₂p : w₂ ∈ Wp := by
          rcases Finset.mem_insert.mp hw₂ with rfl | h
          · linarith
          · exact h
        have hlt1 : cellMid Wp w₁ < w₂ := (cellMid_lt_iff hw₂p).mpr hlt
        have hlt2 : cellMid Wp w₂ < w₂ := (hrel w₂ hw₂p).1.mp hlt1
        exact absurd hlt2 (not_lt.mpr (cellMid_gt Wp w₂).le)
      · rw [heq]
      · have hw₁p : w₁ ∈ Wp := by
          rcases Finset.mem_insert.mp hw₁ with rfl | h
          · linarith
          · exact h
        have hlt2 : cellMid Wp w₂ < w₁ := (cellMid_lt_iff hw₁p).mpr hgt
        have hlt1 : cellMid Wp w₁ < w₁ := (hrel w₁ hw₁p).1.mpr hlt2
        exact absurd hlt1 (not_lt.mpr (cellMid_gt Wp w₁).le)

private theorem posCell_disjoint {W : Finset ℚ} {r₁ r₂ : ℚ}
    (hr₁ : r₁ ∈ cellReps W) (hr₂ : r₂ ∈ cellReps W) (hne : r₁ ≠ r₂) :
    Disjoint (posCell W r₁) (posCell W r₂) :=
  Set.disjoint_left.mpr fun _ hs₁ hs₂ => hne (posCell_eq_of_inter hr₁ hr₂ hs₁ hs₂)

private theorem exists_mem_posCell (W : Finset ℚ) {s : Fin 1 → GammaU} (hs : 1 < s 0) :
    ∃ r ∈ cellReps W, s ∈ posCell W r := by
  let Wp := W.filter (fun x => 0 < x)
  by_cases hex : ∃ w ∈ Wp, s 0 = ratVal w
  · obtain ⟨w, hw, hsw⟩ := hex
    refine ⟨w, Finset.mem_union_left _ hw, hs, fun v _ _ => ?_⟩
    rw [hsw]
    exact ⟨ratVal_lt_iff, ratVal_inj⟩
  · push Not at hex
    let S := (insert 0 Wp).filter (fun w => ratVal w < s 0)
    have h0S : (0 : ℚ) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 Wp, by rwa [ratVal_zero_remark]⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let w₀ := S.max' hSne
    have hw₀S : w₀ ∈ S := Finset.max'_mem S hSne
    obtain ⟨hw₀_ins, hw₀_lt⟩ := Finset.mem_filter.mp hw₀S
    refine ⟨cellMid Wp w₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw₀_ins), hs,
      fun v hvW hvpos => ?_⟩
    have hvp : v ∈ Wp := Finset.mem_filter.mpr ⟨hvW, hvpos⟩
    have hne_s : s 0 ≠ ratVal v := hex v hvp
    have hne_m : cellMid Wp w₀ ≠ v := fun he => cellMid_not_mem Wp w₀ (he ▸ hvp)
    refine ⟨?_, by simp [hne_s, hne_m]⟩
    rw [cellMid_lt_iff hvp]
    constructor
    · intro hsv
      exact ratVal_lt_iff.mp (hw₀_lt.trans hsv)
    · intro hwv
      have hnot : ¬ (ratVal v < s 0) := by
        intro hvs
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvp, hvs⟩
        exact not_lt.mpr (Finset.le_max' S v hvS) hwv
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne_s

section

open DiamondIntegral.Section4

private theorem ratConstant_definable (q : ℚ) :
    GammaDefinableMaps.MapDefinable S_base (fun _ : Fin 1 → GammaU => ratVal q) :=
  GammaDefinableMaps.constant_definable S_base (ratVal q)
    ((ratVal_definable_S q).mono subset_rfl (Set.empty_subset _))

private theorem ratIoo_definable (a b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (ratIoo a b) :=
  GammaRelationLogic.inter_definable_base S_base _ _
    (GammaMapOrder.lt_maps_definable S_base _ _
      (ratConstant_definable a) (GammaDefinableMaps.projection_definable S_base 0))
    (GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.projection_definable S_base 0) (ratConstant_definable b))

private theorem comparison_definable {P : Set (Fin 1 → GammaU)}
    (hP : GammaOrderLogic.GammaDefinable S_base P) (p : Prop) :
    GammaOrderLogic.GammaDefinable S_base {s | s ∈ P ↔ p} := by
  by_cases hp : p
  · simpa only [hp, iff_true, Set.ofPred_mem_eq] using hP
  · have hset : {s : Fin 1 → GammaU | s ∈ P ↔ p} = Pᶜ := by
      ext s
      simp [hp]
    rw [hset]
    exact GammaRelationLogic.complement_definable_base S_base P hP

private theorem posCell_definable (W : Finset ℚ) (r : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (posCell W r) := by
  let Wp := W.filter (fun x => 0 < x)
  let C (w : Wp) : Set (Fin 1 → GammaU) :=
    {s | (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)}
  have hC (w : Wp) : GammaOrderLogic.GammaDefinable S_base (C w) :=
    GammaRelationLogic.inter_definable_base S_base
      {s | s 0 < ratVal w.val ↔ r < w.val} {s | s 0 = ratVal w.val ↔ r = w.val}
      (comparison_definable
        (GammaMapOrder.lt_maps_definable S_base _ _
          (GammaDefinableMaps.projection_definable S_base 0) (ratConstant_definable w.val)) _)
      (comparison_definable
        (GammaDefinableMaps.equal_maps_definable S_base _ _
          (GammaDefinableMaps.projection_definable S_base 0) (ratConstant_definable w.val)) _)
  have hpos : GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | 1 < s 0} := by
    rw [← ratVal_zero_remark]
    exact GammaMapOrder.lt_maps_definable S_base _ _
      (ratConstant_definable 0) (GammaDefinableMaps.projection_definable S_base 0)
  have hset : posCell W r = {s : Fin 1 → GammaU | 1 < s 0} ∩ ⋂ w : Wp, C w := by
    ext s
    simp only [posCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Wp, C,
      Finset.mem_filter, and_imp]
  rw [hset]
  exact GammaRelationLogic.inter_definable_base S_base _ _ hpos
    (GammaQuantifierLogic.finite_iInter_definable_base S_base C hC)

private theorem sum_chiOf_ratIoo_cells (W : Finset ℚ) :
    (∑ r ∈ cellReps W, chiOf S_base (ratIoo 0 1 ∩ posCell W r)) = -1 := by
  let I := ratIoo 0 1
  let C (r : cellReps W) := I ∩ posCell W r.val
  have hI : GammaOrderLogic.GammaDefinable S_base I := ratIoo_definable 0 1
  have hC (r : cellReps W) : GammaOrderLogic.GammaDefinable S_base (C r) :=
    GammaRelationLogic.inter_definable_base S_base _ _ hI (posCell_definable W r.val)
  have hdisj : Pairwise (fun r t : cellReps W => Disjoint (C r) (C t)) := by
    intro r t hne
    exact (posCell_disjoint r.property t.property (fun h => hne (Subtype.ext h))).mono
      Set.inter_subset_right Set.inter_subset_right
  have hcover : I = ⋃ r : cellReps W, C r := by
    ext s
    simp only [Set.mem_iUnion]
    constructor
    · intro hs
      obtain ⟨r, hr, hsr⟩ := exists_mem_posCell W (ratIoo_zero_pos s hs)
      exact ⟨⟨r, hr⟩, hs, hsr⟩
    · rintro ⟨r, hs, _⟩
      exact hs
  have hpartition : chi_b S_context I hI = ∑ r : cellReps W, chi_b S_context (C r) (hC r) :=
    GammaFinitePartitions.integral_partition S_context.model00 S_context.uncountable.le
      S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded
      1 I hI C hC hdisj hcover
  have hchi : chi_b S_context I hI = -1 :=
    eq_2_2_open_interval S_context (ratVal 0) (ratVal 1) (ratVal_lt_iff.mpr zero_lt_one) hI
  rw [← Finset.sum_coe_sort]
  calc
    (∑ r : cellReps W, chiOf S_base (ratIoo 0 1 ∩ posCell W r)) =
        ∑ r : cellReps W, chi_b S_context (C r) (hC r) :=
      Finset.sum_congr rfl (fun r _ => chiOf_S (C r) (hC r))
    _ = -1 := hpartition.symm.trans hchi

end

private theorem contactValue_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private theorem contactClass_eq_milnorOnValues
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (q : ℚ) (c : ℂ) (m : ℕ) (hm : m ≠ 0) :
    contactClass A g f q c m =
      milnorOnValues (setCToS0 (contactSet A g f q c))
        (mapCToS0 ((contactMap A g f q c m).restrict (contactSet_subset A g f q c)))
        (mapCToS0 ((powMap g m).restrict (contactSet_subset A g f q c)))
        (ratIoo 0 1) (isRationalPolyhedralSet_ratIoo 0 1) := by
  let D := setCToS0 (contactSet A g f q c)
  let H := mapCToS0 ((contactMap A g f q c m).restrict (contactSet_subset A g f q c))
  let φ := mapCToS0 ((powMap g m).restrict (contactSet_subset A g f q c))
  let V := valueRestrict D φ (ratIoo 0 1) (isRationalPolyhedralSet_ratIoo 0 1)
  have hsub := valueRestrict_subset D φ (ratIoo 0 1) (isRationalPolyhedralSet_ratIoo 0 1)
  change milnorOp (mixedToS D) (vfMapToS H) =
    milnorOp (mixedToS V) ((vfMapToS H).restrict hsub)
  have hs : (milnorSlice (mixedToS D) (vfMapToS H)).carrier =
      (milnorSlice (mixedToS V) ((vfMapToS H).restrict hsub)).carrier := by
    ext x
    constructor
    · rintro ⟨a, rfl, hrv⟩
      let aA : A := ⟨a.val, contactSet_subset A g f q c a.property⟩
      obtain ⟨b, hb, hb0, hbgt⟩ := a.property
      have hba : b = aA := Subtype.ext hb
      rw [hba] at hb0 hbgt
      let u := (g aA).val 0
      let v := (ratioMap A g f q aA).val 0 - cVF c
      have ht : (ratVal 1).val = Values.vfValueHom tElem := by
        rw [ratVal_one, DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val]
      have hv := milnorSlice_value (mixedToS D) (vfMapToS H) a ⟨a, rfl, hrv⟩
      change Values.vfValueHom (u ^ m * v) = Values.vfValueHom tElem at hv
      have hv0 : v ≠ 0 := by
        intro hz
        rw [hz, mul_zero, map_zero, ← Values.infinity_eq_zero] at hv
        exact (ratVal 1).property (ht.trans hv.symm)
      let γ : GammaU := ⟨Values.vfValueHom u, contactValue_ne_infinity hb0⟩
      let δ : GammaU := ⟨Values.vfValueHom v, contactValue_ne_infinity hv0⟩
      have hpow : (γ ^ m).val = Values.vfValueHom (u ^ m) :=
        (map_pow Values.gammaValHom γ m).trans (map_pow Values.vfValueHom u m).symm
      have hprod : γ ^ m * δ = ratVal 1 := by
        apply Subtype.ext
        rw [Values.gamma_val_mul, hpow, ht]
        exact (map_mul Values.vfValueHom (u ^ m) v).symm.trans hv
      have hlow : ratVal 0 < γ ^ m := by
        rw [ratVal_zero_remark]
        exact (one_lt_pow_iff hm).2 (show 1 < γ from hg aA)
      have hupp : γ ^ m < ratVal 1 := by
        rw [← hprod]
        simpa only [mul_one] using mul_lt_mul_right (show 1 < δ from hbgt) (γ ^ m)
      exact ⟨⟨a.val, ⟨⟨a.val, a.property⟩, rfl, fun _ => γ ^ m, ⟨hlow, hupp⟩, hpow⟩⟩,
        rfl, hrv⟩
    · rintro ⟨a, rfl, hrv⟩
      exact ⟨⟨a.val, hsub a.property⟩, rfl, hrv⟩
  unfold milnorOp VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection (GammaGroundBijection.ofCarrierEq hs)

/-- **Remark 8.2.** With `N = dp`:
`K_q(d) = ∑_{c^d = −1} ∫_{(0, 1)} (𝒞_{q,c;N}(α) − D_q(c)) dχ_b(α)`,
the integrals of step functions over `(0, 1)` (Section 5's `stepIntegral`) for any set of walls `W`
of the integrands. -/
theorem remark_8_2 (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (q : ℚ) (hq : 0 < q)
    (d : ℕ+) {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ∀ c ∈ negOneRoots d, ConstantOffWalls W (contactSlice A g f q c (d * q.num.natAbs))) :
    contactTerm A g f q d =
      ∑ c ∈ negOneRoots d,
        stepIntegral W (fun α => contactSlice A g f q c (d * q.num.natAbs) α - dq A g f q c)
          (ratIoo 0 1) := by
  have hm : (d : ℕ) * q.num.natAbs ≠ 0 :=
    Nat.mul_ne_zero d.ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne')
  unfold contactTerm
  apply Finset.sum_congr rfl
  intro c hc
  let m := (d : ℕ) * q.num.natAbs
  let B := setCToS0 (contactSet A g f q c)
  let H := mapCToS0 ((contactMap A g f q c m).restrict (contactSet_subset A g f q c))
  let φ := mapCToS0 ((powMap g m).restrict (contactSet_subset A g f q c))
  have hstep : milnorOnValues B H φ (ratIoo 0 1) (isRationalPolyhedralSet_ratIoo 0 1) =
      stepIntegral W (contactSlice A g f q c m) (ratIoo 0 1) :=
    (proposition_5_1_b B H φ W hW).1 (hconst c hc) (ratIoo 0 1) (isRationalPolyhedralSet_ratIoo 0 1)
      ratIoo_zero_pos
  rw [contactClass_eq_milnorOnValues A g f hg q c m hm, hstep]
  unfold stepIntegral
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_chiOf_ratIoo_cells, neg_one_smul, sub_neg_eq_add]

end AllExponent.Section8
