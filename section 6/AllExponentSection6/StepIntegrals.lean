import AllExponentSection6.Basic

/-! # Section 6: integrals of step functions over rays and intervals

The computations in the proof of Proposition 6.2. Let `W ⊆ ℚ⁺` be finite and `F : ℚ → K^μ̂ Var_ℂ`
constant on the connected components of `ℚ⁺ ∖ W` (`ConstantOffWalls W F`), and write `F(w⁻)` and
`F(w⁺)` for the values just left and right of `w` (Section 5's `leftLimit`, `rightLimit`).

* `stepIntegral_ratIoi`: for `q ≥ 0`, `∫_{(q, ∞)} F dχ_b = ∑_{w ∈ W, w > q} (F(w) − F(w⁻))`. Cut
  `(q, ∞)` at the points `q < w_1 < … < w_k` of `W` above `q`: the pieces `(q, w_1)`, `{w_1}`,
  `(w_1, w_2)`, …, `{w_k}`, `(w_k, ∞)` have bounded Euler characteristics `−1, 1, −1, …, 1, 0`
  ((2.2)), whether or not `q` itself is a wall. For `q = 0` this is the computation over `(0, ∞)`
  used for the attaching identities.
* `stepIntegral_ratIoc`: for `t₀ > 0`, `∫_{(0, t₀]} F dχ_b = ∑_{w ∈ W, w ≤ t₀} (F(w) − F(w⁻))`. Cut
  `(0, t₀]` at the points `t_1 < … < t_k ≤ t₀` of `W`: `(0, t_1)`, `{t_1}`, …, `{t_k}`, and, if
  `t_k < t₀`, the half-open interval `(t_k, t₀]` of characteristic `0`.
* `leftLimit_comp_inv`: under `t' = 1/w` the order is reversed: `F̃(t'⁻) = F(w⁺)` for
  `F̃(t') = F(1/t')`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section6

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5

/-! ### Private helpers for step integrals and limits -/

private theorem ratVal_zero : ratVal 0 = 1 :=
  DiamondIntegral.Section8.Hm.qpow_zero' ambient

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

private theorem one_lt_ratVal_iff {q : ℚ} : 1 < ratVal q ↔ 0 < q := by
  rw [← ratVal_zero, ratVal_lt_iff]

private theorem ratVal_max (a b : ℚ) : ratVal (max a b) = max (ratVal a) (ratVal b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (ratVal_le_iff.mpr hab)]
  · rw [max_eq_left hba, max_eq_left (ratVal_le_iff.mpr hba)]

private theorem ratVal_closure_S (q : ℚ) :
    GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

open DiamondIntegral.Section4 in
private theorem ratVal_lt_definable (a : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | ratVal a < s 0} :=
  GammaMapOrder.lt_maps_definable S_base (fun _ => ratVal a) (fun s => s 0)
    (GammaDefinableMaps.constant_definable S_base (ratVal a) (ratVal_closure_S a))
    (GammaDefinableMaps.projection_definable S_base 0)

open DiamondIntegral.Section4 in
private theorem lt_ratVal_definable (b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | s 0 < ratVal b} :=
  GammaMapOrder.lt_maps_definable S_base (fun s => s 0) (fun _ => ratVal b)
    (GammaDefinableMaps.projection_definable S_base 0)
    (GammaDefinableMaps.constant_definable S_base (ratVal b) (ratVal_closure_S b))

open DiamondIntegral.Section4 in
private theorem le_ratVal_definable (b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | s 0 ≤ ratVal b} := by
  have hset : {s : Fin 1 → GammaU | s 0 ≤ ratVal b} =
      ({s : Fin 1 → GammaU | ratVal b < s 0})ᶜ := by
    ext s
    simp
  rw [hset]
  exact GammaRelationLogic.complement_definable_base S_base _ (ratVal_lt_definable b)

open DiamondIntegral.Section4 in
private theorem chiOf_empty_one :
    chiOf S_base (∅ : Set (Fin 1 → GammaU)) = 0 := by
  unfold chiOf
  split
  next h =>
    have he : GammaIndicators.indicatorFamily S_base ∅ h.1 = 0 := by
      apply Subtype.ext
      funext x
      simp [GammaIndicators.indicatorFamily]
    rw [he, map_zero]
  next => rfl

open DiamondIntegral.Section4 in
private theorem chiOf_point (a : ℚ) :
    chiOf S_base {s : Fin 1 → GammaU | s 0 = ratVal a} = 1 := by
  have hsing : {s : Fin 1 → GammaU | s 0 = ratVal a} =
      ({fun _ : Fin 1 => ratVal a} : Set (Fin 1 → GammaU)) := by
    ext s
    constructor
    · intro hs
      funext i
      rw [Subsingleton.elim i 0]
      exact hs
    · intro hs
      exact congrFun hs 0
  have hdef : GammaOrderLogic.GammaDefinable S_base
      ({fun _ : Fin 1 => ratVal a} : Set (Fin 1 → GammaU)) := by
    have hset : ({fun _ : Fin 1 => ratVal a} : Set (Fin 1 → GammaU)) =
        ({s : Fin 1 → GammaU | s 0 < ratVal a})ᶜ ∩ ({s : Fin 1 → GammaU | ratVal a < s 0})ᶜ := by
      ext s
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        not_lt]
      constructor
      · rintro rfl
        exact ⟨le_rfl, le_rfl⟩
      · rintro ⟨h1, h2⟩
        funext i
        rw [Subsingleton.elim i 0]
        exact le_antisymm h2 h1
    rw [hset]
    exact GammaRelationLogic.inter_definable_base S_base _ _
      (GammaRelationLogic.complement_definable_base S_base _ (lt_ratVal_definable a))
      (GammaRelationLogic.complement_definable_base S_base _ (ratVal_lt_definable a))
  rw [hsing, chiOf_S _ hdef]
  exact eq_2_2_point S_context (fun _ : Fin 1 => ratVal a) hdef

open DiamondIntegral.Section4 in
private theorem chiOf_openInterval {a b : ℚ} (hab : a < b) :
    chiOf S_base {s : Fin 1 → GammaU | ratVal a < s 0 ∧ s 0 < ratVal b} = -1 := by
  have hdef : GammaOrderLogic.GammaDefinable S_base
      {s : Fin 1 → GammaU | ratVal a < s 0 ∧ s 0 < ratVal b} :=
    GammaRelationLogic.inter_definable_base S_base _ _
      (ratVal_lt_definable a) (lt_ratVal_definable b)
  rw [chiOf_S _ hdef]
  exact eq_2_2_open_interval S_context (ratVal a) (ratVal b) (ratVal_lt_iff.mpr hab) hdef

open DiamondIntegral.Section4 in
private theorem chiOf_halfOpenInterval (a b : ℚ) :
    chiOf S_base {s : Fin 1 → GammaU | ratVal a < s 0 ∧ s 0 ≤ ratVal b} = 0 := by
  by_cases hab : a < b
  · have hdef : GammaOrderLogic.GammaDefinable S_base
        {s : Fin 1 → GammaU | ratVal a < s 0 ∧ s 0 ≤ ratVal b} :=
      GammaRelationLogic.inter_definable_base S_base _ _
        (ratVal_lt_definable a) (le_ratVal_definable b)
    rw [chiOf_S _ hdef]
    exact eq_2_2_half_open_interval S_context (ratVal a) (ratVal b) (ratVal_lt_iff.mpr hab) hdef
  · have hempty : {s : Fin 1 → GammaU | ratVal a < s 0 ∧ s 0 ≤ ratVal b} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hab (ratVal_lt_iff.mp (lt_of_lt_of_le h1 h2))
    rw [hempty, chiOf_empty_one]

open DiamondIntegral.Section4 in
private theorem chiOf_ray (a : ℚ) :
    chiOf S_base {s : Fin 1 → GammaU | ratVal a < s 0} = 0 := by
  have hdef := ratVal_lt_definable a
  rw [chiOf_S _ hdef]
  exact eq_2_2_ray S_context (ratVal a) hdef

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

private theorem cellMid_injOn {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) :
    Set.InjOn (cellMid W) ((insert 0 W : Finset ℚ) : Set ℚ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe] at ha hb
  have ha0 : 0 ≤ a := by
    rcases Finset.mem_insert.mp ha with rfl | haW
    · exact le_rfl
    · exact (hW a haW).le
  have hb0 : 0 ≤ b := by
    rcases Finset.mem_insert.mp hb with rfl | hbW
    · exact le_rfl
    · exact (hW b hbW).le
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hbW : b ∈ W := by
      rcases Finset.mem_insert.mp hb with rfl | hbW
      · linarith
      · exact hbW
    have h1 : cellMid W a < b := (cellMid_lt_iff hbW).mpr hlt
    rw [hab] at h1
    exact absurd h1 (not_lt.mpr (cellMid_gt W b).le)
  · exact heq
  · have haW : a ∈ W := by
      rcases Finset.mem_insert.mp ha with rfl | haW
      · linarith
      · exact haW
    have h1 : cellMid W b < a := (cellMid_lt_iff haW).mpr hgt
    rw [← hab] at h1
    exact absurd h1 (not_lt.mpr (cellMid_gt W a).le)

/-- The point of `insert 0 W` immediately below `w` (for `w ∈ W ⊆ ℚ⁺`). -/
private def prevWall (W : Finset ℚ) (w : ℚ) : ℚ :=
  if h : ((insert 0 W).filter (fun x => x < w)).Nonempty then
    ((insert 0 W).filter (fun x => x < w)).max' h
  else 0

/-- The largest point of `insert 0 W`. -/
private def maxWall (W : Finset ℚ) : ℚ :=
  (insert 0 W).max' (Finset.insert_nonempty 0 W)

private theorem prevWall_filter_nonempty {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w : ℚ} (hw : w ∈ W) : ((insert 0 W).filter (fun x => x < w)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 W, hW w hw⟩⟩

private theorem prevWall_mem_insert {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w : ℚ} (hw : w ∈ W) : prevWall W w ∈ insert 0 W := by
  have hne := prevWall_filter_nonempty hW hw
  unfold prevWall
  rw [dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1

private theorem prevWall_nonneg {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w : ℚ} (hw : w ∈ W) : 0 ≤ prevWall W w := by
  have hne := prevWall_filter_nonempty hW hw
  unfold prevWall
  rw [dite_eq_left hne]
  exact Finset.le_max' _ 0 (Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 W, hW w hw⟩)

private theorem prevWall_lt {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w : ℚ} (hw : w ∈ W) : prevWall W w < w := by
  have hne := prevWall_filter_nonempty hW hw
  unfold prevWall
  rw [dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

private theorem le_prevWall_of_lt {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w x : ℚ} (hw : w ∈ W) (hx : x ∈ insert 0 W) (hxw : x < w) : x ≤ prevWall W w := by
  have hne := prevWall_filter_nonempty hW hw
  unfold prevWall
  rw [dite_eq_left hne]
  exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxw⟩)

private theorem prevWall_no_between {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w v : ℚ} (hw : w ∈ W) (hv : v ∈ W) : ¬ (prevWall W w < v ∧ v < w) := by
  rintro ⟨h1, h2⟩
  exact not_lt.mpr (le_prevWall_of_lt hW hw (Finset.mem_insert_of_mem hv) h2) h1

private theorem prevWall_lt_iff_le {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x)
    {w v : ℚ} (hw : w ∈ W) (hv : v ∈ W) : prevWall W w < v ↔ w ≤ v := by
  constructor
  · intro hlt
    exact le_of_not_gt fun hvw => prevWall_no_between hW hw hv ⟨hlt, hvw⟩
  · intro hle
    exact lt_of_lt_of_le (prevWall_lt hW hw) hle

private theorem prevWall_injOn {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x) :
    Set.InjOn (prevWall W) (W : Set ℚ) := by
  intro w₁ hw₁ w₂ hw₂ heq
  rw [Finset.mem_coe] at hw₁ hw₂
  have h12 : w₁ ≤ w₂ := (prevWall_lt_iff_le hW hw₁ hw₂).mp (heq ▸ prevWall_lt hW hw₂)
  have h21 : w₂ ≤ w₁ := (prevWall_lt_iff_le hW hw₂ hw₁).mp (heq.symm ▸ prevWall_lt hW hw₁)
  exact le_antisymm h12 h21

private theorem maxWall_mem (W : Finset ℚ) : maxWall W ∈ insert 0 W :=
  Finset.max'_mem (insert 0 W) (Finset.insert_nonempty 0 W)

private theorem maxWall_nonneg (W : Finset ℚ) : 0 ≤ maxWall W :=
  Finset.le_max' (insert 0 W) 0 (Finset.mem_insert_self 0 W)

private theorem le_maxWall (W : Finset ℚ) {w : ℚ} (hw : w ∈ W) : w ≤ maxWall W :=
  Finset.le_max' (insert 0 W) w (Finset.mem_insert_of_mem hw)

private theorem maxWall_not_mem_image_prevWall {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x) :
    maxWall W ∉ W.image (prevWall W) := by
  intro hmem
  obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
  have hlt : maxWall W < w := heq ▸ prevWall_lt hW hw
  exact not_lt.mpr (le_maxWall W hw) hlt

private theorem insert_zero_eq_insert_maxWall_image_prevWall {W : Finset ℚ}
    (hW : ∀ x ∈ W, 0 < x) :
    insert 0 W = insert (maxWall W) (W.image (prevWall W)) := by
  ext a
  constructor
  · intro ha
    by_cases hne : (W.filter (fun x => a < x)).Nonempty
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      let w := (W.filter (fun x => a < x)).min' hne
      have hw_mem : w ∈ W.filter (fun x => a < x) := Finset.min'_mem _ hne
      obtain ⟨hwW, haw⟩ := Finset.mem_filter.mp hw_mem
      refine ⟨w, hwW, le_antisymm ?_ (le_prevWall_of_lt hW hwW ha haw)⟩
      by_contra hlt
      push Not at hlt
      have ha0 : 0 ≤ a := by
        rcases Finset.mem_insert.mp ha with rfl | haW
        · exact le_rfl
        · exact (hW a haW).le
      have hpW : prevWall W w ∈ W := by
        rcases Finset.mem_insert.mp (prevWall_mem_insert hW hwW) with hp0 | hpW
        · linarith
        · exact hpW
      have hw_le : w ≤ prevWall W w :=
        Finset.min'_le _ (prevWall W w) (Finset.mem_filter.mpr ⟨hpW, hlt⟩)
      exact not_lt.mpr hw_le (prevWall_lt hW hwW)
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      refine le_antisymm (Finset.le_max' (insert 0 W) a ha) ?_
      refine Finset.max'_le (insert 0 W) _ _ fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hxW
      · rcases Finset.mem_insert.mp ha with rfl | haW
        · exact le_rfl
        · exact (hW a haW).le
      · exact le_of_not_gt fun hax => hne ⟨x, Finset.mem_filter.mpr ⟨hxW, hax⟩⟩
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | ha_img
    · exact maxWall_mem W
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha_img
      exact prevWall_mem_insert hW hw

private theorem posCell_wall {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x) {w : ℚ} (hw : w ∈ W) :
    posCell W w = {s : Fin 1 → GammaU | s 0 = ratVal w} := by
  ext s
  constructor
  · rintro ⟨_, h⟩
    exact (h w hw (hW w hw)).2.mpr rfl
  · intro hs
    refine ⟨?_, fun v _ _ => ?_⟩
    · rw [hs]
      exact one_lt_ratVal_iff.mpr (hW w hw)
    · rw [hs]
      exact ⟨ratVal_lt_iff, ratVal_inj⟩

private theorem posCell_prevWall {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x) {w : ℚ} (hw : w ∈ W) :
    posCell W (cellMid W (prevWall W w)) =
      {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w} := by
  set a := prevWall W w with ha_def
  ext s
  constructor
  · rintro ⟨hs1, h⟩
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_insert.mp (ha_def ▸ prevWall_mem_insert hW hw) with ha0 | haW
      · rw [ha0, ratVal_zero]
        exact hs1
      · have hc := h a haW (hW a haW)
        have hnotlt : ¬ (s 0 < ratVal a) := fun hlt =>
          not_lt.mpr (cellMid_gt W a).le (hc.1.mp hlt)
        have hne : s 0 ≠ ratVal a := fun heq =>
          ne_of_gt (cellMid_gt W a) (hc.2.mp heq)
        exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
    · exact (h w hw (hW w hw)).1.mpr ((cellMid_lt_iff hw).mpr (ha_def ▸ prevWall_lt hW hw))
  · rintro ⟨ha_lt, hw_lt⟩
    refine ⟨?_, fun v hv _ => ?_⟩
    · have h0a : (1 : GammaU) ≤ ratVal a := by
        rw [← ratVal_zero, ratVal_le_iff]
        exact ha_def ▸ prevWall_nonneg hW hw
      exact lt_of_le_of_lt h0a ha_lt
    · have hne_mid : cellMid W a ≠ v := fun heq => cellMid_not_mem W a (heq ▸ hv)
      by_cases hwv : w ≤ v
      · have hav : a < v := (ha_def ▸ prevWall_lt_iff_le hW hw hv).mpr hwv
        have hmid_lt : cellMid W a < v := (cellMid_lt_iff hv).mpr hav
        have hs_lt : s 0 < ratVal v := lt_of_lt_of_le hw_lt (ratVal_le_iff.mpr hwv)
        exact ⟨by simp [hs_lt, hmid_lt], by simp [ne_of_lt hs_lt, hne_mid]⟩
      · have hnot_av : ¬ (a < v) := by
          rw [ha_def, prevWall_lt_iff_le hW hw hv]
          exact hwv
        have hnot_mid : ¬ (cellMid W a < v) := by
          rw [cellMid_lt_iff hv]
          exact hnot_av
        have hva : v ≤ a := le_of_not_gt hnot_av
        have hv_lt_s : ratVal v < s 0 := lt_of_le_of_lt (ratVal_le_iff.mpr hva) ha_lt
        exact ⟨by simp [not_lt.mpr hv_lt_s.le, hnot_mid], by simp [ne_of_gt hv_lt_s, hne_mid]⟩

private theorem posCell_maxWall {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x) :
    posCell W (cellMid W (maxWall W)) = {s : Fin 1 → GammaU | ratVal (maxWall W) < s 0} := by
  set m := maxWall W with hm_def
  ext s
  constructor
  · rintro ⟨hs1, h⟩
    rcases Finset.mem_insert.mp (hm_def ▸ maxWall_mem W) with hm0 | hmW
    · change ratVal m < s 0
      rw [hm0, ratVal_zero]
      exact hs1
    · have hc := h m hmW (hW m hmW)
      have hnotlt : ¬ (s 0 < ratVal m) := fun hlt =>
        not_lt.mpr (cellMid_gt W m).le (hc.1.mp hlt)
      have hne : s 0 ≠ ratVal m := fun heq =>
        ne_of_gt (cellMid_gt W m) (hc.2.mp heq)
      exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
  · intro hm_lt
    refine ⟨?_, fun v hv _ => ?_⟩
    · have h0m : (1 : GammaU) ≤ ratVal m := by
        rw [← ratVal_zero, ratVal_le_iff]
        exact hm_def ▸ maxWall_nonneg W
      exact lt_of_le_of_lt h0m hm_lt
    · have hvm : v ≤ m := hm_def ▸ le_maxWall W hv
      have hnot_mid : ¬ (cellMid W m < v) := by
        rw [cellMid_lt_iff hv]
        exact not_lt.mpr hvm
      have hne_mid : cellMid W m ≠ v := fun heq => cellMid_not_mem W m (heq ▸ hv)
      have hv_lt_s : ratVal v < s 0 := lt_of_le_of_lt (ratVal_le_iff.mpr hvm) hm_lt
      exact ⟨by simp [not_lt.mpr hv_lt_s.le, hnot_mid], by simp [ne_of_gt hv_lt_s, hne_mid]⟩

private theorem F_cellMid_prevWall {W : Finset ℚ} (hW : ∀ x ∈ W, 0 < x) {F : ℚ → KMuHatVar}
    (hF : ConstantOffWalls W F) {w : ℚ} (hw : w ∈ W) :
    F (cellMid W (prevWall W w)) = leftLimit F w := by
  have hs_pos : 0 < cellMid W (prevWall W w) :=
    lt_of_le_of_lt (prevWall_nonneg hW hw) (cellMid_gt W (prevWall W w))
  have hs_lt : cellMid W (prevWall W w) < w :=
    (cellMid_lt_iff hw).mpr (prevWall_lt hW hw)
  have hgap : ∀ v ∈ W, ¬ (cellMid W (prevWall W w) ≤ v ∧ v < w) := by
    rintro v hv ⟨hsv, hvw⟩
    exact prevWall_no_between hW hw hv
      ⟨lt_of_lt_of_le (cellMid_gt W (prevWall W w)) hsv, hvw⟩
  exact (leftLimit_eq hF hs_pos hs_lt hgap).symm

private theorem stepIntegral_eq_sum_walls {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) (I : Set (Fin 1 → GammaU)) :
    stepIntegral W F I =
      (∑ w ∈ W,
        (chiOf S_base (I ∩ {s : Fin 1 → GammaU | s 0 = ratVal w}) • F w +
         chiOf S_base (I ∩ {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w}) •
           leftLimit F w)) +
      chiOf S_base (I ∩ {s : Fin 1 → GammaU | ratVal (maxWall W) < s 0}) •
        F (cellMid W (maxWall W)) := by
  unfold stepIntegral cellReps
  have hWf : W.filter (fun x => 0 < x) = W := Finset.filter_eq_self.mpr hW
  rw [hWf]
  have hdisj : Disjoint W ((insert 0 W).image (cellMid W)) := by
    rw [Finset.disjoint_left]
    intro w hw hmem
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
    exact cellMid_not_mem W a hw
  rw [Finset.sum_union hdisj, Finset.sum_image (cellMid_injOn hW)]
  rw [insert_zero_eq_insert_maxWall_image_prevWall hW,
    Finset.sum_insert (maxWall_not_mem_image_prevWall hW),
    Finset.sum_image (prevWall_injOn hW)]
  have hsum1 : ∑ w ∈ W, chiOf S_base (I ∩ posCell W w) • F w =
      ∑ w ∈ W, chiOf S_base (I ∩ {s : Fin 1 → GammaU | s 0 = ratVal w}) • F w :=
    Finset.sum_congr rfl fun w hw => by rw [posCell_wall hW hw]
  have hsum2 : ∑ w ∈ W,
      chiOf S_base (I ∩ posCell W (cellMid W (prevWall W w))) • F (cellMid W (prevWall W w)) =
      ∑ w ∈ W,
        chiOf S_base (I ∩ {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w}) •
          leftLimit F w :=
    Finset.sum_congr rfl fun w hw => by rw [posCell_prevWall hW hw, F_cellMid_prevWall hW hF hw]
  rw [hsum1, hsum2, posCell_maxWall hW, Finset.sum_add_distrib]
  abel

private theorem constantOffWalls_inv {X : Type*} {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    {F : ℚ → X} (hF : ConstantOffWalls W F) :
    ConstantOffWalls (W.image (·⁻¹)) (fun t => F t⁻¹) := by
  intro t t' ht ht' htW ht'W hside
  have ht_inv : t⁻¹ ∉ W := fun h => htW (by simpa [inv_inv] using Finset.mem_image_of_mem (·⁻¹) h)
  have ht'_inv : t'⁻¹ ∉ W := fun h => ht'W (by simpa [inv_inv] using Finset.mem_image_of_mem (·⁻¹) h)
  refine hF t⁻¹ t'⁻¹ (inv_pos.mpr ht) (inv_pos.mpr ht') ht_inv ht'_inv fun w hw => ?_
  have hwpos : 0 < w := hW w hw
  have hwinv : w⁻¹ ∈ W.image (·⁻¹) := Finset.mem_image_of_mem (·⁻¹) hw
  have hne : t ≠ w⁻¹ := fun h => htW (h ▸ hwinv)
  have hne' : t' ≠ w⁻¹ := fun h => ht'W (h ▸ hwinv)
  have hlt : t < w⁻¹ ↔ t' < w⁻¹ := hside w⁻¹ hwinv
  rw [inv_lt_comm₀ ht hwpos, inv_lt_comm₀ ht' hwpos]
  constructor
  · intro h
    have hnot : ¬ (t < w⁻¹) := not_lt.mpr h.le
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mpr hnot)) hne'.symm
  · intro h
    have hnot : ¬ (t' < w⁻¹) := not_lt.mpr h.le
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mp hnot)) hne.symm

/-- The integral of a step function over `(q, ∞)`, `q ≥ 0`, is the sum of its jumps
`F(w) − F(w⁻)` at the walls `w > q`. -/
theorem stepIntegral_ratIoi {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) {F : ℚ → KMuHatVar}
    (hF : ConstantOffWalls W F) {q : ℚ} (hq : 0 ≤ q) :
    stepIntegral W F (ratIoi q) = ∑ w ∈ W.filter (fun w => q < w), (F w - leftLimit F w) := by
  have _ := hq
  rw [stepIntegral_eq_sum_walls hW hF (ratIoi q)]
  have hray : ratIoi q ∩ {s : Fin 1 → GammaU | ratVal (maxWall W) < s 0} =
      {s : Fin 1 → GammaU | ratVal (max q (maxWall W)) < s 0} := by
    ext s
    simp only [ratIoi, Set.mem_inter_iff, Set.mem_ofPred_eq, ratVal_max, max_lt_iff]
  rw [hray, chiOf_ray, zero_zsmul, add_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hqw : q < w
  · rw [ite_eq_left hqw]
    have hpt : ratIoi q ∩ {s : Fin 1 → GammaU | s 0 = ratVal w} =
        {s : Fin 1 → GammaU | s 0 = ratVal w} := by
      ext s
      simp only [ratIoi, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hs
      rw [hs]
      exact ratVal_lt_iff.mpr hqw
    have hint : ratIoi q ∩ {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w} =
        {s : Fin 1 → GammaU | ratVal (max q (prevWall W w)) < s 0 ∧ s 0 < ratVal w} := by
      ext s
      simp only [ratIoi, Set.mem_inter_iff, Set.mem_ofPred_eq, ratVal_max, max_lt_iff]
      tauto
    rw [hpt, chiOf_point, hint, chiOf_openInterval (max_lt hqw (prevWall_lt hW hw))]
    simp [sub_eq_add_neg]
  · rw [ite_eq_right hqw]
    have hpt : ratIoi q ∩ {s : Fin 1 → GammaU | s 0 = ratVal w} = ∅ := by
      ext s
      simp only [ratIoi, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h1 h2
      rw [h2] at h1
      exact hqw (ratVal_lt_iff.mp h1)
    have hint : ratIoi q ∩ {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w} =
        ∅ := by
      ext s
      simp only [ratIoi, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h1 _ h2
      exact hqw (ratVal_lt_iff.mp (h1.trans h2))
    rw [hpt, hint, chiOf_empty_one]
    simp

/-- The integral of a step function over `(0, t₀]`, `t₀ > 0`, is the sum of its jumps
`F(w) − F(w⁻)` at the walls `w ≤ t₀`. -/
theorem stepIntegral_ratIoc {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) {F : ℚ → KMuHatVar}
    (hF : ConstantOffWalls W F) {t₀ : ℚ} (ht₀ : 0 < t₀) :
    stepIntegral W F (ratIoc 0 t₀) = ∑ w ∈ W.filter (fun w => w ≤ t₀), (F w - leftLimit F w) := by
  have _ := ht₀
  rw [stepIntegral_eq_sum_walls hW hF (ratIoc 0 t₀)]
  have htail : ratIoc 0 t₀ ∩ {s : Fin 1 → GammaU | ratVal (maxWall W) < s 0} =
      {s : Fin 1 → GammaU | ratVal (maxWall W) < s 0 ∧ s 0 ≤ ratVal t₀} := by
    ext s
    simp only [ratIoc, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hle⟩, hgt⟩
      exact ⟨hgt, hle⟩
    · rintro ⟨hgt, hle⟩
      exact ⟨⟨lt_of_le_of_lt (ratVal_le_iff.mpr (maxWall_nonneg W)) hgt, hle⟩, hgt⟩
  rw [htail, chiOf_halfOpenInterval, zero_zsmul, add_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hwt : w ≤ t₀
  · rw [ite_eq_left hwt]
    have hpt : ratIoc 0 t₀ ∩ {s : Fin 1 → GammaU | s 0 = ratVal w} =
        {s : Fin 1 → GammaU | s 0 = ratVal w} := by
      ext s
      simp only [ratIoc, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hs
      rw [hs]
      exact ⟨ratVal_lt_iff.mpr (hW w hw), ratVal_le_iff.mpr hwt⟩
    have hint : ratIoc 0 t₀ ∩
        {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w} =
        {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w} := by
      ext s
      simp only [ratIoc, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_lt (ratVal_le_iff.mpr (prevWall_nonneg hW hw)) h1,
        le_of_lt (lt_of_lt_of_le h2 (ratVal_le_iff.mpr hwt))⟩
    rw [hpt, chiOf_point, hint, chiOf_openInterval (prevWall_lt hW hw)]
    simp [sub_eq_add_neg]
  · rw [ite_eq_right hwt]
    have htw : t₀ < w := lt_of_not_ge hwt
    have hpt : ratIoc 0 t₀ ∩ {s : Fin 1 → GammaU | s 0 = ratVal w} = ∅ := by
      ext s
      simp only [ratIoc, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨_, hle⟩ hs
      rw [hs] at hle
      exact hwt (ratVal_le_iff.mp hle)
    have hint : ratIoc 0 t₀ ∩
        {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 < ratVal w} =
        {s : Fin 1 → GammaU | ratVal (prevWall W w) < s 0 ∧ s 0 ≤ ratVal t₀} := by
      ext s
      simp only [ratIoc, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, hle⟩, h1, _⟩
        exact ⟨h1, hle⟩
      · rintro ⟨h1, hle⟩
        exact ⟨⟨lt_of_le_of_lt (ratVal_le_iff.mpr (prevWall_nonneg hW hw)) h1, hle⟩,
          h1, lt_of_le_of_lt hle (ratVal_lt_iff.mpr htw)⟩
    rw [hpt, chiOf_empty_one, hint, chiOf_halfOpenInterval]
    simp

/-- Under `t' = 1/w` the order is reversed: if `F` is constant off the walls `W ⊆ ℚ⁺`, then the
value of `t' ↦ F(1/t')` just left of `1/w` is the value of `F` just right of `w`. -/
theorem leftLimit_comp_inv {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) {F : ℚ → KMuHatVar}
    (hF : ConstantOffWalls W F) {w : ℚ} (hw : 0 < w) :
    leftLimit (fun t => F t⁻¹) w⁻¹ = rightLimit F w := by
  let s := cellMid W w
  have hws : w < s := cellMid_gt W w
  have hs_pos : 0 < s := hw.trans hws
  have hgap_r : ∀ v ∈ W, ¬ (w < v ∧ v ≤ s) := by
    rintro v hv ⟨hwv, hvs⟩
    exact not_lt.mpr hvs ((cellMid_lt_iff hv).mpr hwv)
  have hr : rightLimit F w = F s := rightLimit_eq hF hw.le hws hgap_r
  have hF' : ConstantOffWalls (W.image (·⁻¹)) (fun t => F t⁻¹) := constantOffWalls_inv hW hF
  have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hsinv_lt : s⁻¹ < w⁻¹ := (inv_lt_inv₀ hs_pos hw).mpr hws
  have hgap_l : ∀ u ∈ W.image (·⁻¹), ¬ (s⁻¹ ≤ u ∧ u < w⁻¹) := by
    rintro u hu ⟨hsu, huw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hv_pos : 0 < v := hW v hv
    have hwv : w < v := (inv_lt_inv₀ hv_pos hw).mp huw
    have hvs : v ≤ s := (inv_le_inv₀ hs_pos hv_pos).mp hsu
    exact hgap_r v hv ⟨hwv, hvs⟩
  have hl : leftLimit (fun t => F t⁻¹) w⁻¹ = F s⁻¹⁻¹ :=
    leftLimit_eq hF' hsinv_pos hsinv_lt hgap_l
  rw [hl, inv_inv, hr]

end AllExponent.Section6
