import AllExponentSection7.ContactPieces
import HilbertMathlib.Foundation.Polyhedra.Triangulation

/-! # Section 7: simplicial cones (a weaker form of Proposition 7.5 (b))

In the situation of Proposition 7.5 (`ContactPieces`), a weaker form of Proposition 7.5 (b)
(`proposition_7_5_b_volume`): there are pieces as in `proposition_7_5_a_volume` with simplicial
cones on which every nonzero coefficient in the formula of Proposition 7.5 (a) is
`(−1)^{dim D_ν − 1}`. Proposition 7.5 (b) at the paper's strength, a subdivision of the pieces of
(a), is `proposition_7_5_b` in `ContactSubdivision`.

A relatively open rational simplicial cone of dimension `r` (`IsSimplicialCone`) is the open cone
over `r` linearly independent integral vectors. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ## Simplicial subdivision and Proposition 7.5 (b) -/

/-- `D ⊆ Γ^k` is a relatively open rational simplicial cone of dimension `r`: the set of
`∑_j x_j G_j` (written multiplicatively, `t_i = ∏_j x_j^{G_{j,i}}`) with all `x_j > 0`, for `r`
linearly independent integral vectors `G_j ∈ ℤ^k`. -/
def IsSimplicialCone {k : ℕ} (D : Set (Fin k → GammaU)) (r : ℕ) : Prop :=
  ∃ G : Fin r → Fin k → ℤ, LinearIndependent ℚ (fun j i => (G j i : ℚ)) ∧
    D = {t | ∃ x : Fin r → GammaU, (∀ j, 1 < x j) ∧ ∀ i, t i = ∏ j, x j ^ G j i}

open DiamondIntegral.Section4 DiamondIntegral.Section5
open IntegrationInACVF.Section3 IntegrationInACVF.Section3ACVF

/-- The open positive span of a family of rational vectors. -/
private def ratOpenSpan {r k : ℕ} (G : Fin r → Fin k → ℚ) : Set (Fin k → ℚ) :=
  {t | ∃ x : Fin r → ℚ, (∀ j, 0 < x j) ∧ ∀ i, t i = ∑ j, G j i * x j}

section

open DiamondIntegral.Section8.Prism
open DiamondIntegral.Section8

private theorem ratOpenSpan_iff_ray {k d : ℕ} (v : Fin (d + 1) → Fin k → ℚ)
    (t : Fin k → ℚ) :
    t ∈ ratOpenSpan v ↔
      ∃ a : ℚ, 0 < a ∧ ∃ z ∈ SimplexSeries.openSimplex v, ∀ i, t i = a * z i := by
  constructor
  · rintro ⟨x, hx, ht⟩
    let a := ∑ j, x j
    have ha : 0 < a := Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty
    let b := fun j => x j / a
    have hb (j) : 0 < b j := div_pos (hx j) ha
    have hsum : ∑ j, b j = 1 := by
      dsimp [b]
      rw [← Finset.sum_div]
      exact div_self ha.ne'
    let z := fun i => ∑ j, b j * v j i
    refine ⟨a, ha, z, ⟨b, hb, hsum, fun _ => rfl⟩, fun i => ?_⟩
    rw [ht i]
    simp only [z, b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  · rintro ⟨a, ha, z, ⟨b, hb, _, hz⟩, ht⟩
    refine ⟨fun j => a * b j, fun j => mul_pos ha (hb j), fun i => ?_⟩
    rw [ht i, hz i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private def unitBoxBoundary (k : ℕ) : Set (Fin k → ℚ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

private theorem unitBoxBoundary_ray_unique {k : ℕ} {t z w : Fin k → ℚ} {a b : ℚ}
    (hz : z ∈ unitBoxBoundary k) (hw : w ∈ unitBoxBoundary k)
    (ha : 0 < a) (hb : 0 < b) (htz : ∀ i, t i = a * z i)
    (htw : ∀ i, t i = b * w i) : z = w := by
  have habs {x : Fin k → ℚ} {c : ℚ} (hc : 0 < c) (htx : ∀ i, t i = c * x i) (i) :
      |t i| = c * |x i| := by rw [htx, abs_mul, abs_of_pos hc]
  obtain ⟨i, hi⟩ := hz.2
  obtain ⟨j, hj⟩ := hw.2
  have hab : a ≤ b := calc
    a = |t i| := by rw [habs ha htz, hi, mul_one]
    _ = b * |w i| := habs hb htw i
    _ ≤ b := mul_le_of_le_one_right hb.le (hw.1 i)
  have hba : b ≤ a := calc
    b = |t j| := by rw [habs hb htw, hj, mul_one]
    _ = a * |z j| := habs ha htz j
    _ ≤ a := mul_le_of_le_one_right ha.le (hz.1 j)
  have heq := le_antisymm hab hba
  funext i
  exact mul_left_cancel₀ ha.ne' ((htz i).symm.trans (heq ▸ htw i))

private theorem unitBoxBoundary_exists_ray {k : ℕ} (t : Fin k → ℚ) (ht : t ≠ 0) :
    ∃ a : ℚ, 0 < a ∧ ∃ z ∈ unitBoxBoundary k, ∀ i, t i = a * z i := by
  classical
  have hnonzero : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨i, hi⟩ := hnonzero
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |t j|) ⟨i, Finset.mem_univ i⟩
  let a := |t j|
  have ha : 0 < a := (abs_pos.mpr hi).trans_le (hj i (Finset.mem_univ i))
  have habs (l : Fin k) : |t l / a| = |t l| / a := by
    rw [abs_div, abs_of_pos ha]
  refine ⟨a, ha, fun l => t l / a, ⟨fun l => ?_, ⟨j, ?_⟩⟩, fun l => ?_⟩
  · rw [habs]
    exact (div_le_one ha).2 (hj l (Finset.mem_univ l))
  · rw [habs]
    exact div_self ha.ne'
  · field_simp

private theorem ratOpenSpan_zero_dim {k : ℕ} (v : Fin 0 → Fin k → ℚ) :
    ratOpenSpan v = {0} := by
  ext t
  simp [ratOpenSpan, funext_iff]

/-- Coning the simplices of a triangulation on the unit box boundary and adding the origin
when it belongs to the cone yields a disjoint simplicial subdivision. -/
private theorem ratCone_subdivision {k : ℕ} (E I : Finset (Fin k → ℤ)) :
    ∃ (L : ℕ) (r : Fin L → ℕ) (G : ∀ l, Fin (r l) → Fin k → ℚ),
      (∀ l, LinearIndependent ℚ (G l)) ∧
      (∀ i j, i ≠ j → Disjoint (ratOpenSpan (G i)) (ratOpenSpan (G j))) ∧
      (⋃ l, ratOpenSpan (G l)) =
        {t | (∀ a ∈ E, ∑ i, (a i : ℚ) * t i = 0) ∧
          ∀ a ∈ I, 0 < ∑ i, (a i : ℚ) * t i} := by
  classical
  let D : Set (Fin k → ℚ) :=
    {t | (∀ a ∈ E, ∑ i, (a i : ℚ) * t i = 0) ∧
      ∀ a ∈ I, 0 < ∑ i, (a i : ℚ) * t i}
  have hscale {a : ℚ} (ha : 0 < a) {t z : Fin k → ℚ} (ht : ∀ i, t i = a * z i) :
      t ∈ D ↔ z ∈ D := by
    have hf (b : Fin k → ℤ) : ∑ i, (b i : ℚ) * t i = a * ∑ i, (b i : ℚ) * z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ht i]; ring
    simp only [D, Set.mem_ofPred_eq, hf, mul_eq_zero, ha.ne', false_or,
      mul_pos_iff_of_pos_left ha]
  let form : (Fin k → ℤ) → AffFun k := fun a => ⟨fun i => a i, 0⟩
  let coord : Fin k → ℚ → AffFun k := fun i b => ⟨Pi.single i 1, -b⟩
  have hform (a : Fin k → ℤ) (t : Fin k → ℚ) :
      (form a).eval t = ∑ i, (a i : ℚ) * t i := by simp [form, AffFun.eval]
  have hcoord (i : Fin k) (b : ℚ) (t : Fin k → ℚ) :
      (coord i b).eval t = t i - b := by
    simp [coord, AffFun.eval, Pi.single_apply, ite_mul, sub_eq_add_neg]
  let F := (E.toList ++ I.toList).map form ++
    (List.finRange k).map (fun i => coord i 1) ++
    (List.finRange k).map (fun i => coord i (-1))
  have hform_mem {a : Fin k → ℤ} (ha : a ∈ E ∨ a ∈ I) : form a ∈ F := by
    have h : a ∈ E.toList ++ I.toList := by simpa using ha
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have hpos_mem (i : Fin k) : coord i 1 ∈ F :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  have hneg_mem (i : Fin k) : coord i (-1) ∈ F :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))
  have hsignZero {a b : ℚ} (h : SignType.sign a = SignType.sign b) : a = 0 ↔ b = 0 := by
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  have hsignPos {a b : ℚ} (h : SignType.sign a = SignType.sign b) : 0 < a ↔ 0 < b := by
    rw [← sign_eq_one_iff, h, sign_eq_one_iff]
  have hsignNeg {a b : ℚ} (h : SignType.sign a = SignType.sign b) : a < 0 ↔ b < 0 := by
    rw [← sign_eq_neg_one_iff, h, sign_eq_neg_one_iff]
  let B := D ∩ unitBoxBoundary k
  have hB : Constructible F B := by
    intro x y hxy
    have hlineq (a) (ha : a ∈ E) :
        (∑ i, (a i : ℚ) * x i = 0) ↔ ∑ i, (a i : ℚ) * y i = 0 := by
      simpa [hform] using hsignZero (hxy (form a) (hform_mem (Or.inl ha)))
    have hlinlt (a) (ha : a ∈ I) :
        (0 < ∑ i, (a i : ℚ) * x i) ↔ 0 < ∑ i, (a i : ℚ) * y i := by
      simpa [hform] using hsignPos (hxy (form a) (hform_mem (Or.inr ha)))
    have hD : x ∈ D ↔ y ∈ D := by
      change ((_ ∧ _) ↔ (_ ∧ _))
      exact and_congr
        (forall₂_congr fun a ha => hlineq a ha)
        (forall₂_congr fun a ha => hlinlt a ha)
    have hxyPos (i) := hxy (coord i 1) (hpos_mem i)
    have hxyNeg (i) := hxy (coord i (-1)) (hneg_mem i)
    have hupper (i) : x i ≤ 1 ↔ y i ≤ 1 := by
      simpa [hcoord, sub_pos, not_lt] using not_congr (hsignPos (hxyPos i))
    have hlower (i) : -1 ≤ x i ↔ -1 ≤ y i := by
      simpa only [hcoord, sub_neg, not_lt] using not_congr (hsignNeg (hxyNeg i))
    have heqPos (i) : x i = 1 ↔ y i = 1 := by
      simpa only [hcoord, sub_eq_zero] using hsignZero (hxyPos i)
    have heqNeg (i) : x i = -1 ↔ y i = -1 := by
      simpa only [hcoord, sub_eq_zero] using hsignZero (hxyNeg i)
    change (x ∈ D ∧ x ∈ unitBoxBoundary k) ↔ (y ∈ D ∧ y ∈ unitBoxBoundary k)
    exact and_congr hD (by
      simp only [unitBoxBoundary, Set.mem_ofPred_eq, abs_le, abs_eq zero_le_one]
      simp only [hupper, hlower, heqPos, heqNeg])
  obtain ⟨T, hT, -⟩ :=
    exists_triangulation_of_constructible F 1 zero_le_one B (fun _ h => h.2.1) hB
  have hsub (l : T.κ) {x : Fin k → ℚ} (hx : x ∈ SimplexSeries.openSimplex (T.vert l)) :
      x ∈ B := by
    rw [← T.cover]
    exact Set.mem_iUnion.mpr ⟨l, hx⟩
  have hlinear (l : T.κ) : LinearIndependent ℚ (T.vert l) := by
    let t : Fin (T.dim l + 1) → ℚ := fun _ => 1 / Fintype.card (Fin (T.dim l + 1))
    let z : Fin k → ℚ := fun i => ∑ j, t j * T.vert l j i
    have ht : HeightChains.IsBary t := HeightChains.isBary_barycentre
    have hz : z ∈ SimplexSeries.openSimplex (T.vert l) := ⟨t, ht.1, ht.2, fun _ => rfl⟩
    obtain ⟨i, hi⟩ := (hsub l hz).2.2
    let b := z i
    have hbm : coord i b ∈ F := by
      rcases (abs_eq (zero_le_one : (0 : ℚ) ≤ 1)).mp hi with h | h
      · rw [show b = 1 from h]
        exact hpos_mem i
      · rw [show b = -1 from h]
        exact hneg_mem i
    have hfix {w : Fin k → ℚ} (hw : w ∈ SimplexSeries.openSimplex (T.vert l)) : w i = b := by
      have hs := hT l (coord i b) hbm w hw z hz
      rw [hcoord, hcoord] at hs
      have h := (hsignZero hs).2 (sub_self b)
      exact sub_eq_zero.mp h
    have hb (j : Fin (T.dim l + 1)) : T.vert l j i = b := by
      have he : (fun j => T.vert l j i - b) = 0 := by
        apply HeightChains.eq_zero_of_zero
        intro w hw
        change HeightChains.ev w ((fun j => T.vert l j i) - (fun _ => b)) = 0
        rw [HeightChains.ev_sub, HeightChains.ev_const hw]
        let x : Fin k → ℚ := fun i => ∑ j, w j * T.vert l j i
        have hx : x ∈ SimplexSeries.openSimplex (T.vert l) := ⟨w, hw.1, hw.2, fun _ => rfl⟩
        exact sub_eq_zero.mpr (hfix hx)
      exact sub_eq_zero.mp (congrFun he j)
    have hb0 : b ≠ 0 := by
      intro h
      have h0 : z i = 0 := h
      simp [h0] at hi
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have hsum : (∑ j, w j) = 0 := by
      have hh := congrFun hw i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, Pi.zero_apply,
        ← Finset.sum_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_right hb0
    apply (affineIndependent_iff_of_fintype ℚ (T.vert l)).mp (T.indep l) w hsum
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum]
    exact hw
  let J := {u : Unit // (0 : Fin k → ℚ) ∈ D} ⊕ T.κ
  let r : J → ℕ := Sum.elim (fun _ => 0) (fun l => T.dim l + 1)
  let v (l : J) : Fin (r l) → Fin k → ℚ :=
    Sum.rec (motive := fun l => Fin (r l) → Fin k → ℚ)
      (fun _ => Fin.elim0) T.vert l
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hv0 (u : {u : Unit // (0 : Fin k → ℚ) ∈ D}) :
      ratOpenSpan (v (Sum.inl u)) = {0} := ratOpenSpan_zero_dim _
  have hv_mem (l : T.κ) (x : Fin k → ℚ) :
      x ∈ ratOpenSpan (v (Sum.inr l)) ↔
        ∃ a : ℚ, 0 < a ∧ ∃ z ∈ SimplexSeries.openSimplex (T.vert l), ∀ i, x i = a * z i :=
    ratOpenSpan_iff_ray _ _
  have hnotzero (l : T.κ) : (0 : Fin k → ℚ) ∉ ratOpenSpan (v (Sum.inr l)) := by
    intro h
    obtain ⟨a, ha, z, hz, h⟩ := (hv_mem l 0).mp h
    obtain ⟨i, hi⟩ := (hsub l hz).2.2
    have hzi : z i = 0 := (mul_eq_zero.mp (h i).symm).resolve_left ha.ne'
    simp [hzi] at hi
  refine ⟨Fintype.card J, r ∘ e, fun l => v (e l), ?_, ?_, ?_⟩
  · intro l
    change LinearIndependent ℚ (v (e l))
    rcases e l with u | u
    · change LinearIndependent ℚ (fun j : Fin 0 => Fin.elim0 j : Fin 0 → Fin k → ℚ)
      exact linearIndependent_empty_type
    · exact hlinear u
  · intro l l' hne
    have he : e l ≠ e l' := fun h => hne (e.injective h)
    change Disjoint (ratOpenSpan (v (e l))) (ratOpenSpan (v (e l')))
    cases hu : e l <;> cases hw : e l' <;> rename_i u w <;> rw [hu, hw] at he
    · exact (he (congrArg Sum.inl (Subsingleton.elim u w))).elim
    · rw [hv0]
      exact Set.disjoint_singleton_left.mpr (hnotzero w)
    · rw [hv0]
      exact Set.disjoint_singleton_right.mpr (hnotzero u)
    · rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, z, hz, hab⟩ := (hv_mem u x).mp hx
      obtain ⟨b, hb, z', hz', hab'⟩ := (hv_mem w x).mp hx'
      have hzz := unitBoxBoundary_ray_unique (hsub u hz).2 (hsub w hz').2 ha hb hab hab'
      exact Set.disjoint_left.mp (T.disjoint u w (fun h => he (congrArg Sum.inr h)))
        hz (hzz ▸ hz')
  · change (⋃ l, ratOpenSpan (v (e l))) = D
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      cases hu : e l with
      | inl u =>
        rw [hu, hv0, Set.mem_singleton_iff] at hl
        rw [hl]
        exact u.2
      | inr u =>
        rw [hu] at hl
        obtain ⟨a, ha, z, hz, hab⟩ := (hv_mem u x).mp hl
        exact (hscale ha hab).mpr (hsub u hz).1
    · intro hx
      by_cases h0 : x = 0
      · subst x
        let j : J := Sum.inl ⟨(), hx⟩
        refine Set.mem_iUnion.mpr ⟨e.symm j, ?_⟩
        rw [e.apply_symm_apply]
        simp [j, hv0]
      · obtain ⟨a, ha, z, hz, hab⟩ := unitBoxBoundary_exists_ray x h0
        have hzB : z ∈ B := ⟨(hscale ha hab).mp hx, hz⟩
        rw [← T.cover] at hzB
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hzB
        refine Set.mem_iUnion.mpr ⟨e.symm (Sum.inr l), ?_⟩
        rw [e.apply_symm_apply]
        exact (hv_mem l x).mpr ⟨a, ha, z, hl, hab⟩

end

section

open DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.Prism
open DiamondIntegral.Section8.PuiseuxValues (one_lt_uniformizerValue)
open scoped Matrix

private def ratMatrixAction {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → V) (i : Fin m) : V :=
  ∑ j, A i j • x j

private theorem ratMatrixAction_mul {m n d : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin d) ℚ) (x : Fin d → V) :
    ratMatrixAction (A * B) x = ratMatrixAction A (ratMatrixAction B x) := by
  funext i
  simp only [ratMatrixAction, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  exact Finset.sum_comm

private theorem ratMatrixAction_one {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x : Fin n → V) : ratMatrixAction (1 : Matrix (Fin n) (Fin n) ℚ) x = x := by
  funext i
  simp [ratMatrixAction, Matrix.one_apply]

private theorem ratMatrix_leftInverse {k r : ℕ} (G : Fin r → Fin k → ℚ)
    (hG : LinearIndependent ℚ G) :
    ∃ B : Matrix (Fin r) (Fin k) ℚ, B * (Matrix.of (fun i j => G j i)) = 1 := by
  let A : Matrix (Fin k) (Fin r) ℚ := Matrix.of (fun i j => G j i)
  have hA : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr hG
  obtain ⟨b, hb⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hA)
  let B : Matrix (Fin r) (Fin k) ℚ := LinearMap.toMatrix' b
  refine ⟨B, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_one]
  simpa only [B, Matrix.toLin'_toMatrix'] using hb

private theorem simplicialMap_injective {k r : ℕ} (G : Fin r → Fin k → ℤ)
    (hG : LinearIndependent ℚ (fun j i => (G j i : ℚ))) :
    Function.Injective (fun (x : Fin r → GammaU) (i : Fin k) => ∏ j, x j ^ G j i) := by
  obtain ⟨B, hB⟩ := ratMatrix_leftInverse (fun j i => (G j i : ℚ)) hG
  let A : Matrix (Fin k) (Fin r) ℚ := Matrix.of (fun i j => (G j i : ℚ))
  have leftInv (z : Fin r → Hull GammaU) :
      ratMatrixAction B (ratMatrixAction A z) = z := by
    rw [← ratMatrixAction_mul, hB, ratMatrixAction_one]
  intro x y hxy
  have h : ratMatrixAction A (fun j => ι (x j)) = ratMatrixAction A (fun j => ι (y j)) := by
    funext i
    simpa only [ratMatrixAction, A, Matrix.of_apply, ι_prod, ι_zpow_rat] using
      congrArg (fun t : Fin k → GammaU => ι (t i)) hxy
  have hv := congrArg (ratMatrixAction B) h
  rw [leftInv, leftInv] at hv
  exact funext fun j => ι_injective (congrFun hv j)

private theorem exists_integral_scale {k : ℕ} (u : Fin k → ℚ) :
    ∃ (d : ℕ) (a : Fin k → ℤ), 0 < d ∧ ∀ i, (a i : ℚ) = (d : ℚ) * u i := by
  let d := ∏ i, (u i).den
  have hd (i : Fin k) : (u i).den ∣ d :=
    Finset.dvd_prod_of_mem (fun i => (u i).den) (Finset.mem_univ i)
  choose b hb using hd
  refine ⟨d, fun i => (b i : ℤ) * (u i).num, ?_, fun i => ?_⟩
  · exact Finset.prod_pos fun i _ => (u i).den_pos
  · push_cast
    conv_rhs =>
      rw [hb i, Nat.cast_mul]
    have hnum : ((u i).den : ℚ) * u i = (u i).num := by
      calc
        ((u i).den : ℚ) * u i = ((u i).den : ℚ) * ((u i).num / (u i).den) := by
          rw [Rat.num_div_den]
        _ = (u i).num := by field_simp [(show ((u i).den : ℚ) ≠ 0 by exact_mod_cast (u i).den_ne_zero)]
    rw [mul_comm ((u i).den : ℚ), mul_assoc, hnum]

private theorem ratOpenSpan_integral {k r : ℕ} (G : Fin r → Fin k → ℚ)
    (hG : LinearIndependent ℚ G) :
    ∃ J : Fin r → Fin k → ℤ, LinearIndependent ℚ (fun j i => (J j i : ℚ)) ∧
      ratOpenSpan G = ratOpenSpan (fun j i => (J j i : ℚ)) := by
  choose d J hpos hJ using fun j => exists_integral_scale (G j)
  have hposQ (j : Fin r) : 0 < (d j : ℚ) := by exact_mod_cast hpos j
  let u (j : Fin r) := Units.mk0 (d j : ℚ) (hposQ j).ne'
  have huv : (fun j i => (J j i : ℚ)) = u • G := by
    funext j i
    exact hJ j i
  refine ⟨J, huv ▸ ?_, ?_⟩
  · exact hG.units_smul u
  · ext t
    constructor
    · rintro ⟨x, hx, ht⟩
      refine ⟨fun j => x j / (d j : ℚ), fun j => div_pos (hx j) (hposQ j), fun i => ?_⟩
      rw [ht i]
      apply Finset.sum_congr rfl
      intro j _
      change G j i * x j = (J j i : ℚ) * (x j / (d j : ℚ))
      rw [hJ]
      field_simp [(hposQ j).ne']
    · rintro ⟨x, hx, ht⟩
      refine ⟨fun j => (d j : ℚ) * x j, fun j => mul_pos (hposQ j) (hx j), fun i => ?_⟩
      rw [ht i]
      apply Finset.sum_congr rfl
      intro j _
      change (J j i : ℚ) * x j = G j i * ((d j : ℚ) * x j)
      rw [hJ]
      ring

private def coneConstraints {k : ℕ} {V : Type*} [AddCommGroup V] [LT V] [Module ℚ V]
    (E I : Finset (Fin k → ℤ)) : Set (Fin k → V) :=
  {t | (∀ a ∈ E, ∑ i, (a i : ℚ) • t i = 0) ∧ ∀ c ∈ I, 0 < ∑ i, (c i : ℚ) • t i}

private theorem ratMatrixAction_sub {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A B : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → V) :
    ratMatrixAction (A - B) x = ratMatrixAction A x - ratMatrixAction B x := by
  funext i
  simp [ratMatrixAction, sub_smul, Finset.sum_sub_distrib]

private theorem integral_scale_sum {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (u : Fin k → ℚ) (a : Fin k → ℤ) (d : ℕ) (h : ∀ i, (a i : ℚ) = (d : ℚ) * u i)
    (t : Fin k → V) : (∑ i, (a i : ℚ) • t i) = (d : ℚ) • ∑ i, u i • t i := by
  simp only [h, Finset.smul_sum, mul_smul]

private theorem simplicial_constraints {k r : ℕ} (G : Fin r → Fin k → ℚ)
    (hG : LinearIndependent ℚ G) :
    ∃ E I : Finset (Fin k → ℤ), ∀ {V : Type} [AddCommGroup V] [LinearOrder V]
      [IsOrderedAddMonoid V] [Module ℚ V] [PosSMulStrictMono ℚ V] (t : Fin k → V),
      t ∈ coneConstraints E I ↔
        ∃ x : Fin r → V, (∀ j, 0 < x j) ∧ ∀ i, t i = ∑ j, G j i • x j := by
  let A : Matrix (Fin k) (Fin r) ℚ := Matrix.of (fun i j => G j i)
  obtain ⟨B, hB⟩ := ratMatrix_leftInverse G hG
  let C : Matrix (Fin k) (Fin k) ℚ := A * B - 1
  choose dE aE hdE haE using fun i => exists_integral_scale (C i)
  choose dI aI hdI haI using fun j => exists_integral_scale (B j)
  refine ⟨Finset.univ.image aE, Finset.univ.image aI, ?_⟩
  intro V _ _ _ _ _ t
  have hE (i : Fin k) : (∑ j, (aE i j : ℚ) • t j) = 0 ↔ ratMatrixAction C t i = 0 := by
    rw [integral_scale_sum (C i) (aE i) (dE i) (haE i) t]
    exact smul_eq_zero.trans (or_iff_right (by exact_mod_cast (hdE i).ne'))
  have hI (j : Fin r) : 0 < (∑ i, (aI j i : ℚ) • t i) ↔ 0 < ratMatrixAction B t j := by
    rw [integral_scale_sum (B j) (aI j) (dI j) (haI j) t]
    exact smul_pos_iff_of_pos_left (by exact_mod_cast hdI j)
  change ((∀ a ∈ Finset.univ.image aE, ∑ i, (a i : ℚ) • t i = 0) ∧
    (∀ c ∈ Finset.univ.image aI, 0 < ∑ i, (c i : ℚ) • t i)) ↔ _
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, hE, hI]
  have hleft (x : Fin r → V) : ratMatrixAction B (ratMatrixAction A x) = x := by
    rw [← ratMatrixAction_mul, hB, ratMatrixAction_one]
  have hcomp : ratMatrixAction C t = ratMatrixAction A (ratMatrixAction B t) - t := by
    change ratMatrixAction (A * B - 1) t = _
    rw [ratMatrixAction_sub, ratMatrixAction_mul, ratMatrixAction_one]
  constructor
  · rintro ⟨he, hi⟩
    refine ⟨ratMatrixAction B t, fun j => @hi j, fun i => ?_⟩
    have h := congrFun hcomp i
    rw [@he i, Pi.sub_apply] at h
    exact (sub_eq_zero.mp h.symm).symm
  · rintro ⟨x, hx, ht⟩
    have ht' : t = ratMatrixAction A x := funext ht
    rw [ht', hleft]
    refine ⟨fun i => ?_, hx⟩
    rw [← ht']
    have h : ratMatrixAction C t = 0 := by
      rw [hcomp, ht', hleft, sub_self]
    exact congrFun h i

private theorem gammaHull_surjective : Function.Surjective (ι : GammaU → Hull GammaU) := by
  intro w
  induction w using DivisibleHull.ind with
  | mk a n =>
    refine ⟨RootableBy.root a.toMul (n : ℕ), ?_⟩
    change DivisibleHull.mk (Additive.ofMul (RootableBy.root a.toMul (n : ℕ))) 1 =
      DivisibleHull.mk a n
    rw [DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
    change Additive.ofMul ((RootableBy.root a.toMul (n : ℕ)) ^ (n : ℕ)) = 1 • a
    rw [RootableBy.root_cancel _ n.ne_zero, one_smul]
    rfl

private def gammaConeConstraints {k : ℕ} (E I : Finset (Fin k → ℤ)) : Set (Fin k → GammaU) :=
  {t | (∀ a ∈ E, monomial t a = 1) ∧ ∀ c ∈ I, 1 < monomial t c}

private theorem ι_contactMonomial {k : ℕ} (t : Fin k → GammaU) (a : Fin k → ℤ) :
    ι (monomial t a) = ∑ i, (a i : ℚ) • ι (t i) := by
  simp only [monomial, ι_prod, ι_zpow_rat]

private theorem mem_gammaConeConstraints {k : ℕ} (E I : Finset (Fin k → ℤ))
    (t : Fin k → GammaU) :
    t ∈ gammaConeConstraints E I ↔ (fun i => ι (t i)) ∈ coneConstraints E I := by
  simp only [gammaConeConstraints, coneConstraints, Set.mem_ofPred_eq,
    ← ι_contactMonomial, ← ι_one, ι_inj, ι_lt_iff]

private theorem simplicial_gamma_constraints {k r : ℕ} (G : Fin r → Fin k → ℤ)
    (hG : LinearIndependent ℚ (fun j i => (G j i : ℚ))) :
    ∃ E I : Finset (Fin k → ℤ),
      ratOpenSpan (fun j i => (G j i : ℚ)) = coneConstraints E I ∧
      gammaConeConstraints E I =
        {t | ∃ x : Fin r → GammaU, (∀ j, 1 < x j) ∧ ∀ i, t i = ∏ j, x j ^ G j i} := by
  obtain ⟨E, I, h⟩ := simplicial_constraints (fun j i => (G j i : ℚ)) hG
  refine ⟨E, I, ?_, ?_⟩
  · ext t
    exact (h t).symm
  · ext t
    rw [mem_gammaConeConstraints, h]
    constructor
    · rintro ⟨v, hv, ht⟩
      choose x hx using fun j => gammaHull_surjective (v j)
      refine ⟨x, fun j => ι_lt_iff.mp ?_, fun i => ι_injective ?_⟩
      · rw [ι_one, hx j]
        exact hv j
      · simpa only [ι_prod, ι_zpow_rat, hx] using ht i
    · rintro ⟨x, hx, ht⟩
      refine ⟨fun j => ι (x j), fun j => pos_ι_of_one_lt (hx j), fun i => ?_⟩
      simpa only [ι_prod, ι_zpow_rat] using congrArg ι (ht i)

private theorem rational_cone_signs {k : ℕ} (M : Finset (Fin k → ℤ)) (t : Fin k → GammaU) :
    ∃ x : Fin k → ℚ, ∀ E I : Finset (Fin k → ℤ), E ⊆ M → I ⊆ M →
      (x ∈ coneConstraints E I ↔ t ∈ gammaConeConstraints E I) := by
  let form (a : Fin k → ℤ) : AffFun k := ⟨fun i => (a i : ℚ), 0⟩
  have he := pos_ι_of_one_lt (one_lt_uniformizerValue ambient)
  obtain ⟨x, hx⟩ := exists_rat_signs he k (M.toList.map form) (fun i => ι (t i))
  refine ⟨x, fun E I hE hI => ?_⟩
  have hs (a : Fin k → ℤ) (ha : a ∈ M) :
      SignType.sign (∑ i, (a i : ℚ) • x i) = SignType.sign (∑ i, (a i : ℚ) • ι (t i)) := by
    simpa only [form, AffFun.eval, AffFun.evalV, zero_smul, add_zero, smul_eq_mul] using
      hx (form a) (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)
  rw [mem_gammaConeConstraints]
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr (forall_congr' fun a => ?_) (forall_congr' fun a => ?_)
  · refine forall_congr' fun ha => ?_
    exact sign_eq_zero_iff.symm.trans ((hs a (hE ha)).congr_left.trans sign_eq_zero_iff)
  · refine forall_congr' fun ha => ?_
    exact sign_eq_one_iff.symm.trans ((hs a (hI ha)).congr_left.trans sign_eq_one_iff)

private theorem transferConeSubdivision {k N : ℕ} (E I : Finset (Fin k → ℤ))
    (r : Fin N → ℕ) (G : ∀ j, Fin (r j) → Fin k → ℚ)
    (hG : ∀ j, LinearIndependent ℚ (G j))
    (hdis : ∀ i j, i ≠ j → Disjoint (ratOpenSpan (G i)) (ratOpenSpan (G j)))
    (hcov : (⋃ j, ratOpenSpan (G j)) = coneConstraints E I) :
    ∃ C : Fin N → Set (Fin k → GammaU),
      (∀ j, IsRelOpenRatCone (C j)) ∧ (∀ j, IsSimplicialCone (C j) (r j)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ t, t ∈ gammaConeConstraints E I ↔ ∃ j, t ∈ C j) := by
  choose J hJ hspan using fun j => ratOpenSpan_integral (G j) (hG j)
  choose E' I' hQ hΓ using fun j => simplicial_gamma_constraints (J j) (hJ j)
  let C (j : Fin N) : Set (Fin k → GammaU) := gammaConeConstraints (E' j) (I' j)
  have hQ' (j : Fin N) : ratOpenSpan (G j) = coneConstraints (E' j) (I' j) :=
    (hspan j).trans (hQ j)
  let M := E ∪ I ∪ Finset.univ.biUnion (fun j => E' j ∪ I' j)
  have hE : E ⊆ M := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hI : I ⊆ M := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hE' (j : Fin N) : E' j ⊆ M := fun _ h => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ h⟩)
  have hI' (j : Fin N) : I' j ⊆ M := fun _ h => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ h⟩)
  refine ⟨C, ?_, fun j => ⟨J j, hJ j, hΓ j⟩, ?_, ?_⟩
  · intro j
    refine ⟨?_, E' j, I' j, rfl⟩
    change (gammaConeConstraints (E' j) (I' j)).Nonempty
    rw [hΓ j]
    exact ⟨fun i => ∏ u, tVal ^ J j u i, fun _ => tVal, fun _ => one_lt_uniformizerValue ambient,
      fun _ => rfl⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    obtain ⟨x, hx⟩ := rational_cone_signs M t
    apply Set.disjoint_left.mp (hdis i j hij)
    · rw [hQ']
      exact (hx (E' i) (I' i) (hE' i) (hI' i)).mpr hi
    · rw [hQ']
      exact (hx (E' j) (I' j) (hE' j) (hI' j)).mpr hj
  · intro t
    obtain ⟨x, hx⟩ := rational_cone_signs M t
    rw [← hx E I hE hI, ← hcov, Set.mem_iUnion]
    apply exists_congr
    intro j
    rw [hQ']
    exact hx (E' j) (I' j) (hE' j) (hI' j)

private theorem coneSubdivision {k : ℕ} {D : Set (Fin k → GammaU)} (hD : IsRelOpenRatCone D) :
    ∃ (N : ℕ) (C : Fin N → Set (Fin k → GammaU)) (r : Fin N → ℕ),
      (∀ j, IsRelOpenRatCone (C j)) ∧ (∀ j, IsSimplicialCone (C j) (r j)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (∀ t, t ∈ D ↔ ∃ j, t ∈ C j) := by
  obtain ⟨_, E, I, rfl⟩ := hD
  obtain ⟨N, r, G, hG, hdis, hcov⟩ := ratCone_subdivision E I
  obtain ⟨C, hC, hsim, hdisC, hcovC⟩ := transferConeSubdivision E I r G hG hdis hcov
  exact ⟨N, C, r, hC, hsim, hdisC, hcovC⟩

end

private theorem contactMonomialSyntax {k : ℕ} (a : Fin k → ℤ) :
    FullGammaFunction (integrationGammaBase S_base) (fun t : Fin k → GammaU => monomial t a) :=
  FullGammaFunction.prod Finset.univ (fun i t => t i ^ a i)
    (fun i _ => (FullGammaFunction.proj (integrationGammaBase S_base) i).zpow (a i))

private theorem contactConeDefinable {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : GammaOrderLogic.GammaDefinable S_base D := by
  obtain ⟨_, E, I, rfl⟩ := hD
  apply GammaRelationLogic.inter_definable_base
  · have h := GammaQuantifierLogic.finite_iInter_definable_base S_base
      (fun a : E => {s | monomial s a.val = 1}) fun a =>
      (Section3GammaCodeBridge.full_iff _).mp
        ((contactMonomialSyntax a.val).eq (FullGammaFunction.one _))
    convert h using 1
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    rfl
  · have h := GammaQuantifierLogic.finite_iInter_definable_base S_base
      (fun a : I => {s | 1 < monomial s a.val}) fun a =>
      (Section3GammaCodeBridge.full_iff _).mp
        ((FullGammaFunction.one _).lt (contactMonomialSyntax a.val))
    convert h using 1
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    rfl

private theorem contactSliceDefinable {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (a : Fin k → ℤ) :
    GammaOrderLogic.GammaDefinable S_base {t ∈ D | monomial t a = ratVal 1} :=
  GammaRelationLogic.inter_definable_base S_base _ _ (contactConeDefinable hD)
    ((Section3GammaCodeBridge.full_iff _).mp ((contactMonomialSyntax a).eq
      (FullGammaFunction.constant _ (integrationGammaDefinable
        ((ratVal_definable_S 1).mono subset_rfl (Set.empty_subset _))))))

private theorem chiOfPartition {k N : ℕ} (D : Set (Fin k → GammaU))
    (C : Fin N → Set (Fin k → GammaU))
    (hD : GammaOrderLogic.GammaDefinable S_base D)
    (hC : ∀ j, GammaOrderLogic.GammaDefinable S_base (C j))
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hcov : ∀ t, t ∈ D ↔ ∃ j, t ∈ C j) :
    chiOf S_base D = ∑ j, chiOf S_base (C j) := by
  have hind : GammaIndicators.indicatorFamily S_base D hD =
      ∑ j, GammaIndicators.indicatorFamily S_base (C j) (hC j) := by
    apply Subtype.ext
    funext t
    change (if t ∈ D then (1 : ℤ) else 0) =
      (GammaIntegerFamilies.familySubgroup S_base k).subtype (∑ j, _) t
    rw [map_sum, Finset.sum_apply]
    change _ = ∑ j, if t ∈ C j then 1 else 0
    by_cases ht : t ∈ D
    · obtain ⟨i, hi⟩ := (hcov t).mp ht
      rw [ite_eq_left ht, Finset.sum_eq_single i, ite_eq_left hi]
      · exact fun j _ hji => ite_eq_right fun hj => Set.disjoint_left.mp (hdis j i hji) hj hi
      · simp
    · rw [ite_eq_right ht, Finset.sum_eq_zero]
      exact fun j _ => ite_eq_right fun hj => ht ((hcov t).mpr ⟨j, hj⟩)
  simp only [chiOf_S D hD, chiOf_S _ (hC _), chi_b, hind, map_sum]

private def refineConePiece {e : ℕ} (P : ConePiece e) {D : Set (Fin P.k → GammaU)}
    (hD : IsRelOpenRatCone D) : ConePiece e :=
  { P with D := D, D_cone := hD }

private theorem conePartitionPresentation {e K : ℕ}
    {S : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    {ρ : GammaGroundMap S (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))}
    (P : Fin K → ConePiece e) (hP : IsConePresentation S ρ P)
    {N : Fin K → ℕ} (C : ∀ i, Fin (N i) → Set (Fin (P i).k → GammaU))
    (hC : ∀ i j, IsRelOpenRatCone (C i j))
    (hdis : ∀ i j j', j ≠ j' → Disjoint (C i j) (C i j'))
    (hcov : ∀ i t, t ∈ (P i).D ↔ ∃ j, t ∈ C i j)
    {L : ℕ} (b : Fin L ≃ (Σ i, Fin (N i))) :
    IsConePresentation S ρ (fun l => refineConePiece (P (b l).1) (hC (b l).1 (b l).2)) := by
  intro T D hD
  obtain ⟨V, d, X, hb, hV, hVol⟩ := hP T D hD
  let B (i : Fin K) := (hb i).some
  let W (i : Fin K) (j : Fin (N i)) :
      GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P i).m + (P i).k)) :=
    ⟨{x | x ∈ (V i).carrier ∧ (fun u => vrv ((P i).uPart x u)) ∈ C i j},
      (V i).definable.inter (gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc _
        (GammaRelationLogic.preimage_definable_base S_base _ (contactConeDefinable (hC i j))
          (Fin.natAdd (P i).m)))).definable⟩
  have hW (i : Fin K) (j : Fin (N i)) : (W i j).carrier ⊆ (V i).carrier := fun _ hx => hx.1
  let U (i : Fin K) (j : Fin (N i)) := (B i).map.preimage (W i j)
  have hU (i : Fin K) (j : Fin (N i)) : (U i j).carrier ⊆ (X i).domain.carrier :=
    (B i).map.preimage_subset (W i j)
  let Y (i : Fin K) (j : Fin (N i)) := (X i).restrict (U i j) (hU i j)
  have hcover (i : Fin K) (x : Fin (X i).arity → RV0U) :
      x ∈ (X i).domain.carrier ↔ ∃ j, x ∈ (U i j).carrier := by
    refine ⟨fun hx => ?_, fun ⟨j, hj⟩ => hU i j hj⟩
    let y := (B i).map ⟨x, hx⟩
    have hy := (Set.ext_iff.mp (hV i) y.val).mp y.property
    obtain ⟨j, hj⟩ := (hcov i _).mp hy.2.1
    exact ⟨j, ⟨⟨x, hx⟩, rfl, y.property, hj⟩⟩
  have hdisj (i : Fin K) (j j' : Fin (N i)) (hj : j ≠ j') :
      Disjoint (U i j).carrier (U i j').carrier := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u, rfl, hu⟩ ⟨v, hv, hv'⟩
    have e : v = u := Subtype.ext hv
    subst v
    exact Set.disjoint_left.mp (hdis i j j' hj) hu.2 hv'.2
  have hbij (i : Fin K) (j : Fin (N i)) : GammaGroundBijection (Y i j).domain (W i j) := by
    let F := (B i).map.restrict (hU i j)
    have hF (u : (Y i j).domain) : (F u).val ∈ (W i j).carrier := by
      obtain ⟨v, hv, hmem⟩ := u.property
      have he : v = ⟨u.val, hU i j u.property⟩ := Subtype.ext hv
      change ((B i).map ⟨u.val, hU i j u.property⟩).val ∈ (W i j).carrier
      simpa only [he] using hmem
    refine ⟨F.corestrict hF, ?_, ?_⟩
    · intro u v huv
      have he : ((B i).map ⟨u.val, hU i j u.property⟩).val =
          ((B i).map ⟨v.val, hU i j v.property⟩).val :=
        congrArg (fun w : W i j => w.val) huv
      exact Subtype.ext (congrArg (fun w : (X i).domain => w.val)
        ((B i).bijective.1 (Subtype.ext he)))
    · intro w
      obtain ⟨u, hu⟩ := (B i).bijective.2 ⟨w.val, hW i j w.property⟩
      have hw : ((B i).map u).val ∈ (W i j).carrier := by rw [hu]; exact w.property
      refine ⟨⟨u.val, ⟨u, rfl, hw⟩⟩, Subtype.ext ?_⟩
      exact congrArg (fun v : V i => v.val) hu
  refine ⟨fun l => W (b l).1 (b l).2, fun l => d (b l).1, fun l => Y (b l).1 (b l).2,
    fun l => ⟨hbij (b l).1 (b l).2⟩, ?_, ?_⟩
  · intro l
    let i := (b l).1
    let j := (b l).2
    ext x
    change (x ∈ (V i).carrier ∧ (fun u => vrv ((P i).uPart x u)) ∈ C i j) ↔
      _ ∧ (fun u => vrv ((P i).uPart x u)) ∈ C i j ∧ _
    rw [hV i]
    exact ⟨fun ⟨⟨hz, _, ht⟩, hu⟩ => ⟨hz, hu, ht⟩,
      fun ⟨hz, hu, ht⟩ => ⟨⟨hz, (hcov i _).mpr ⟨j, hu⟩, ht⟩, hu⟩⟩
  · rw [hVol]
    calc
      _ = ∑ i, ∑ j, ThetaEquiv (Eb S_context (rvModPClass (Y i j))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← map_sum]
        exact congrArg ThetaEquiv (nativeGroundRVEvaluation_finite_partition S_context.model00
          Section5.GammaQE.gamma_piecewise_rational_affine S_context.uncountable.le S_context.saturated
          ambient.hc S_base S_context.small_real S_context.small_gamma S_context.nontrivial_definable_gamma
          EulerKind.bounded (X i) (U i) (hdisj i) (hcover i))
      _ = ∑ l : (Σ i, Fin (N i)), ThetaEquiv (Eb S_context (rvModPClass (Y l.1 l.2))) := by
        rw [Fintype.sum_sigma]
      _ = _ := (b.sum_comp fun l => ThetaEquiv (Eb S_context (rvModPClass (Y l.1 l.2)))).symm

private theorem primitiveFactorMultiplicity {k : ℕ} {a b : Fin k → ℤ} {e : ℕ+}
    (ha : a = (e : ℤ) • b) (hb : IsPrimitiveVector b) :
    Finset.univ.gcd (fun i => (a i).natAbs) = (e : ℕ) := by
  let d := Finset.univ.gcd (fun i => (b i).natAbs)
  have hdiv : b = (d : ℤ) • (fun i => b i / (d : ℤ)) := by
    funext i
    exact (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
      (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (b j).natAbs)))).symm
  have hd : d = 1 := by
    rcases hb (d : ℤ) _ hdiv with h | h <;> omega
  have hea (i : Fin k) : (a i).natAbs = (e : ℕ) * (b i).natAbs := by
    have h := congrFun ha i
    change a i = ((e : ℕ) : ℤ) * b i at h
    rw [h, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [hea, Finset.gcd_mul_left]
  change normalize (e : ℕ) * d = (e : ℕ)
  simp [hd]

private theorem contactKummerObjectEq (P : ConePiece 2) (m e : ℕ+)
    (X Y : DiagonalConstructible.Object) (hX : X.arity = P.m + 1) (hY : Y.arity = P.m + 1)
    (hw : ∀ j : Fin (P.m + 1), X.weights (j.cast hX.symm) = Y.weights (j.cast hY.symm))
    (hx : X.domain = contactKummerDomain P m e hX)
    (hy : Y.domain = contactKummerDomain P m e hY) : X = Y := by
  cases X with
  | mk k w D hD hI =>
    cases Y with
    | mk k' w' D' hD' hI' =>
      have he : k' = k := hY.trans hX.symm
      subst k'
      have hweights : w = w' := by
        funext i
        simpa using hw (i.cast hX)
      have hdomain : D = D' := hx.trans hy.symm
      subst w'
      subst D'
      rfl

private theorem conePartitionContactFormula {K : ℕ} {q : ℚ} {c : ℂ}
    (P : Fin K → ConePiece 2) (hP : ContactFormula A g f q c P)
    {N : Fin K → ℕ} (C : ∀ i, Fin (N i) → Set (Fin (P i).k → GammaU))
    (hC : ∀ i j, IsRelOpenRatCone (C i j))
    (hdis : ∀ i j j', j ≠ j' → Disjoint (C i j) (C i j'))
    (hcov : ∀ i t, t ∈ (P i).D ↔ ∃ j, t ∈ C i j)
    {L : ℕ} (b : Fin L ≃ (Σ i, Fin (N i))) :
    ContactFormula A g f q c (fun l => refineConePiece (P (b l).1) (hC (b l).1 (b l).2)) := by
  intro m e a₀ he hprim X hr hw hx
  have hindex (i : Fin K) : Nonempty (Fin (N i)) := by
    obtain ⟨t, ht⟩ := (P i).D_cone.1
    obtain ⟨j, _⟩ := (hcov i t).mp ht
    exact ⟨j⟩
  let j₀ (i : Fin K) := (hindex i).some
  let l₀ (i : Fin K) := b.symm ⟨i, j₀ i⟩
  let Y (i : Fin K) := X (l₀ i)
  let e₀ (i : Fin K) := e (l₀ i)
  have hfactors' (l : Fin L) :
      ∃ a₁ : Fin (P (b l).1).k → ℤ, (m : ℤ) • (P (b l).1).a 0 + (P (b l).1).a 1 =
        (e l : ℤ) • a₁ ∧ IsPrimitiveVector a₁ := ⟨a₀ l, he l, hprim l⟩
  have hfactors (i : Fin K) (j : Fin (N i)) :
      ∃ a₁ : Fin (P i).k → ℤ, (m : ℤ) • (P i).a 0 + (P i).a 1 =
        (e (b.symm ⟨i, j⟩) : ℤ) • a₁ ∧ IsPrimitiveVector a₁ := by
    let l := b.symm ⟨i, j⟩
    have hi : (b l).1 = i := by simp [l]
    change ∃ a₁ : Fin (P i).k → ℤ, (m : ℤ) • (P i).a 0 + (P i).a 1 =
      (e l : ℤ) • a₁ ∧ IsPrimitiveVector a₁
    exact hi ▸ hfactors' l
  choose a₁ ha₁ hprim₁ using hfactors
  have heq (i : Fin K) (j : Fin (N i)) : e (b.symm ⟨i, j⟩) = e₀ i := by
    apply Subtype.ext
    exact (primitiveFactorMultiplicity (ha₁ i j) (hprim₁ i j)).symm.trans
      (primitiveFactorMultiplicity (ha₁ i (j₀ i)) (hprim₁ i (j₀ i)))
  have hr' (i : Fin K) (j : Fin (N i)) : (X (b.symm ⟨i, j⟩)).arity = (P i).m + 1 := by
    simpa only [refineConePiece, Equiv.apply_symm_apply] using hr (b.symm ⟨i, j⟩)
  have hw' (i : Fin K) (j : Fin (N i)) (u : Fin ((P i).m + 1)) :
      (X (b.symm ⟨i, j⟩)).weights (u.cast (hr' i j).symm) =
        Fin.append (fun _ : Fin (P i).m => (0 : ℚ)) (fun _ : Fin 1 => 1 / ((e₀ i : ℕ) : ℚ)) u := by
    let l := b.symm ⟨i, j⟩
    have hi : (b l).1 = i := by simp [l]
    have h : ∀ (p : Fin K) (_ : p = (b l).1) (h : (X l).arity = (P p).m + 1)
        (v : Fin ((P p).m + 1)), (X l).weights (v.cast h.symm) =
          Fin.append (fun _ : Fin (P p).m => (0 : ℚ)) (fun _ : Fin 1 => 1 / ((e l : ℕ) : ℚ)) v := by
      rintro p rfl h v
      exact hw l v
    rw [← heq i j]
    exact h i hi.symm (hr' i j) u
  have hx' (i : Fin K) (j : Fin (N i)) :
      (X (b.symm ⟨i, j⟩)).domain = contactKummerDomain (P i) m (e₀ i) (hr' i j) := by
    let l := b.symm ⟨i, j⟩
    have hi : (b l).1 = i := by simp [l]
    have h := hx l
    have hr₀ := hr l
    change (X l).arity = (P (b l).1).m + 1 at hr₀
    change (X l).domain = contactKummerDomain (P (b l).1) m (e l) hr₀ at h
    rw [← heq i j]
    revert h
    generalize (b l).1 = i' at hi hr₀
    subst i'
    exact id
  have hXeq (i : Fin K) (j : Fin (N i)) : X (b.symm ⟨i, j⟩) = Y i :=
    contactKummerObjectEq (P i) m (e₀ i) _ _ (hr' i j) (hr' i (j₀ i))
      (fun u => (hw' i j u).trans (hw' i (j₀ i) u).symm) (hx' i j) (hx' i (j₀ i))
  let a (i : Fin K) := (m : ℤ) • (P i).a 0 + (P i).a 1
  have hchi (i : Fin K) :
      chiOf S_base {t ∈ (P i).D | monomial t (a i) = ratVal 1} =
        ∑ j, chiOf S_base {t ∈ C i j | monomial t (a i) = ratVal 1} := by
    refine chiOfPartition _ _ (contactSliceDefinable (P i).D_cone _) (fun j => contactSliceDefinable (hC i j) _) ?_ ?_
    · exact fun j j' hj => Set.disjoint_left.mpr fun _ hjt hj't =>
        Set.disjoint_left.mp (hdis i j j' hj) hjt.1 hj't.1
    · intro t
      exact ⟨fun ⟨ht, hv⟩ => let ⟨j, hj⟩ := (hcov i t).mp ht; ⟨j, hj, hv⟩,
        fun ⟨j, hj, hv⟩ => ⟨(hcov i t).mpr ⟨j, hj⟩, hv⟩⟩
  rw [hP m e₀ (fun i => a₁ i (j₀ i)) (fun i => ha₁ i (j₀ i)) (fun i => hprim₁ i (j₀ i))
    Y (fun i => hr' i (j₀ i)) (fun i => hw' i (j₀ i)) (fun i => hx' i (j₀ i))]
  calc
    _ = ∑ i, ∑ j, (chiOf S_base {t ∈ C i j | monomial t (a i) = ratVal 1} : KMuHatVar) *
        dcClass (Y i) * torusVar ^ ((P i).k - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      change (chiOf S_base {t ∈ (P i).D | monomial t (a i) = ratVal 1} : KMuHatVar) * _ * _ = _
      rw [hchi, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ p : (Σ i, Fin (N i)),
        (chiOf S_base {t ∈ C p.1 p.2 | monomial t (a p.1) = ratVal 1} : KMuHatVar) *
          dcClass (X (b.symm p)) * torusVar ^ ((P p.1).k - 1) := by
      rw [Fintype.sum_sigma]
      simp only [hXeq]
    _ = _ := by
      rw [← b.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rfl

private theorem contactMonomialPositive {k : ℕ} (t : Fin k → GammaU) (m : ℕ+)
    (a b : Fin k → ℤ) (ha : 1 < monomial t a) (hb : 1 < monomial t b) :
    1 < monomial t ((m : ℤ) • a + b) := by
  have hpow : monomial t ((m : ℤ) • a) = monomial t a ^ (m : ℕ) := by
    rw [← zpow_natCast, monomial, monomial, ← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
  unfold monomial at *
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  exact one_lt_mul_of_le_of_lt' (hpow.symm ▸ (one_lt_pow' ha m.ne_zero).le) hb

section

open DiamondIntegral.Section8.GammaCells

private theorem contactRatVal_pos {u : ℚ} (hu : 0 < u) : 1 < ratVal u := by
  rw [← DiamondIntegral.Section8.Hm.qpow_zero' ambient]
  exact (DiamondIntegral.Section8.Hm.qpow_lt_iff ambient).mpr hu

private theorem contactRatVal_definable (u : ℚ) : GammaDefinableClosureAtBase S_base (ratVal u) :=
  (ratVal_definable_S u).mono subset_rfl (Set.empty_subset _)

private theorem contact_ratProd_definable {n : ℕ} (a : Fin n → ℚ) :
    GammaDefinableMaps.MapDefinable S_base (fun x : Fin n → GammaU => ∏ i, qpow (x i) (a i)) := by
  classical
  generalize h : (Finset.univ : Finset (Fin n)) = s
  clear h
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := n) S_base 1
        (GammaGroupNames.one_definable_base S_base)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact GammaDefinableMaps.mul_definable S_base _ _
      (qpow_map_definable S_base _ (GammaDefinableMaps.projection_definable S_base i) (a i)) ih

private theorem contact_ι_ratProd {n : ℕ} (c : Fin n → ℚ) (x : Fin n → GammaU) :
    ι (∏ i, qpow (x i) (c i)) = ∑ i, c i • ι (x i) := by
  rw [ι_prod]
  simp only [ι_qpow]

private def contactWeightedSlice {n : ℕ} (c : Fin n → ℚ) : Set (Fin n → GammaU) :=
  {x | (∀ i, 1 < x i) ∧ ∑ i, c i • ι (x i) = ι (ratVal 1)}

private theorem contactWeightedSlice_definable {n : ℕ} (c : Fin n → ℚ) :
    GammaOrderLogic.GammaDefinable S_base (contactWeightedSlice c) := by
  have hset : contactWeightedSlice c =
      (⋂ i, {x : Fin n → GammaU | 1 < x i}) ∩
        {x : Fin n → GammaU | (∏ i, qpow (x i) (c i)) = ratVal 1} := by
    ext x
    simp only [contactWeightedSlice, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      ← contact_ι_ratProd, ι_inj]
  rw [hset]
  refine GammaRelationLogic.inter_definable_base S_base _ _ ?_ ?_
  · refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun i => ?_
    exact GammaMapOrder.lt_maps_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base 1 (GammaGroupNames.one_definable_base S_base))
      (GammaDefinableMaps.projection_definable S_base i)
  · exact GammaDefinableMaps.equal_maps_definable S_base _ _ (contact_ratProd_definable c)
      (GammaDefinableMaps.constant_definable S_base _ (contactRatVal_definable 1))

private theorem contactWeightedSlice_zero_head {d : ℕ} (c : Fin (d + 1) → ℚ) (hc : c 0 = 0) :
    chiOf S_base (contactWeightedSlice c) = 0 := by
  let C := contactWeightedSlice fun i : Fin d => c i.succ
  have hset : contactWeightedSlice c = GammaCellUnboundedSections.upperRayCell C (fun _ => 1) := by
    ext x
    simp only [contactWeightedSlice, GammaCellUnboundedSections.upperRayCell, C, Set.mem_ofPred_eq,
      Fin.sum_univ_succ, hc, zero_smul, zero_add, Fin.tail, Fin.forall_fin_succ]
    tauto
  have hD := contactWeightedSlice_definable c
  have hR : GammaOrderLogic.GammaDefinable S_base (GammaCellUnboundedSections.upperRayCell C (fun _ => 1)) :=
    hset ▸ hD
  have h := GammaCellUnboundedSections.integrateFirst_upperRay S_context.model00
    S_context.uncountable.le S_context.saturated S_base S_context.small_real S_context.small_gamma
    EulerKind.bounded C (contactWeightedSlice_definable _) (fun _ => 1) hR
  rw [hset, chiOf_S _ hR, chi_b]
  change GammaIteratedIntegral.integrateAll S_context.model00 S_context.uncountable.le
    S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded d
    (GammaWeightedFamilies.integrateFirst S_context.model00 S_context.uncountable.le
      S_context.saturated S_base S_context.small_real S_context.small_gamma EulerKind.bounded d
      (GammaIndicators.indicatorFamily S_base _ hR)) = 0
  rw [h]
  simp [EulerKind.rayValue]

private theorem contactWeightedSlice_zero {d : ℕ} (c : Fin (d + 1) → ℚ)
    (j : Fin (d + 1)) (hj : c j = 0) : chiOf S_base (contactWeightedSlice c) = 0 := by
  let e := Equiv.swap 0 j
  let T (x : Fin (d + 1) → GammaU) := x ∘ e
  have haff : IsRationalAffineMap S_context T := by
    refine ⟨fun k i => if i = e k then 1 else 0, fun _ => 1,
      fun _ => GammaGroupNames.one_definable_base S_base, ?_⟩
    intro x k
    simp [T, ι_one, ite_smul]
  have hinj : Function.Injective T := fun x y h => by
    funext i
    simpa [T] using congrFun h (e.symm i)
  have himg : T '' contactWeightedSlice c = contactWeightedSlice (c ∘ e) := by
    have hmem (x : Fin (d + 1) → GammaU) :
        T x ∈ contactWeightedSlice (c ∘ e) ↔ x ∈ contactWeightedSlice c := by
      change ((∀ i, 1 < x (e i)) ∧ ∑ i, c (e i) • ι (x (e i)) = ι (ratVal 1)) ↔
        ((∀ i, 1 < x i) ∧ ∑ i, c i • ι (x i) = ι (ratVal 1))
      rw [Equiv.sum_comp e (fun i => c i • ι (x i))]
      have hforall : (∀ i, 1 < x (e i)) ↔ (∀ i, 1 < x i) := by
        exact ⟨fun h i => by simpa only [e.apply_symm_apply] using h (e.symm i), fun h i => h (e i)⟩
      rw [hforall]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).2 hy
    · intro hx
      have heq : T (x ∘ e.symm) = x := by
        funext i
        simp [T]
      exact ⟨x ∘ e.symm, (hmem _).1 (heq.symm ▸ hx), heq⟩
  have hS := contactWeightedSlice_definable c
  have hT := contactWeightedSlice_definable (c ∘ e)
  have hI : GammaOrderLogic.GammaDefinable S_base (T '' contactWeightedSlice c) := himg.symm ▸ hT
  have heq : chiOf S_base (contactWeightedSlice (c ∘ e)) = chiOf S_base (contactWeightedSlice c) := by
    rw [← himg, chiOf_S _ hI, chiOf_S _ hS]
    exact chi_b_rat_affine_inj S_context _ hS T haff hinj hI
  rw [← heq]
  apply contactWeightedSlice_zero_head
  simpa [e] using hj

private theorem contactWeightedSlice_pos {d : ℕ} (c : Fin (d + 1) → ℚ)
    (hc : ∀ i, 0 < c i) : chiOf S_base (contactWeightedSlice c) = (-1 : ℤ) ^ d := by
  let P : Set (Fin d → GammaU) :=
    {y | (∀ i, 1 < y i) ∧ ∑ i, c i.succ • ι (y i) < ι (ratVal 1)}
  let T (y : Fin d → GammaU) : Fin (d + 1) → GammaU :=
    Fin.cons (qpow (ratVal 1 * (∏ i : Fin d, qpow (y i) (c i.succ))⁻¹) (c 0)⁻¹) y
  have hπ : 0 < ι (tVal : GammaU) := pos_ι_of_one_lt (DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient)
  have hT0 (y : Fin d → GammaU) :
      ι (T y 0) = (c 0)⁻¹ • (ι (ratVal 1) - ∑ i, c i.succ • ι (y i)) := by
    simp only [T, Fin.cons_zero, ι_qpow, ι_mul, ι_inv, contact_ι_ratProd, sub_eq_add_neg]
  have haff : IsRationalAffineMap S_context T := by
    let b : Fin (d + 1) → GammaU := Fin.cons (ratVal (c 0)⁻¹) (fun _ => 1)
    refine ⟨Fin.cons (fun i => -(c 0)⁻¹ * c i.succ)
      (fun j i => if i = j then 1 else 0), b, ?_, ?_⟩
    · refine Fin.cases ?_ (fun _ => ?_)
      · simpa only [b, Fin.cons_zero] using contactRatVal_definable (c 0)⁻¹
      · exact GammaGroupNames.one_definable_base S_base
    · intro y j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hT0, smul_sub, sub_eq_neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
        simp only [b, Fin.cons_zero, ι_qpow, one_smul, smul_smul]
        simp only [← neg_smul, neg_mul]
      · simp [T, b, ι_one, ite_smul]
  have hinj : Function.Injective T := fun x y h => by
    funext i
    exact congrFun h i.succ
  have hpoly : IsFullDimBoundedOpenConvexPolyhedron S_context P := by
    refine ⟨⟨d + 1, Fin.cons (fun i => c i.succ) (fun j i => if i = j then -1 else 0),
      Fin.cons (ratVal 1) (fun _ => 1), ?_, ?_⟩, ?_⟩
    · exact Fin.cases (contactRatVal_definable 1) (fun _ => GammaGroupNames.one_definable_base S_base)
    · have hnegative (v : GammaU) : (-1 : ℚ) • ι v < 0 ↔ 1 < v := by
        rw [neg_one_smul ℚ (ι v), neg_lt_zero, ← ι_one (Γ := GammaU), ι_lt_iff]
      ext y
      simp only [P, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ι_one]
      simp only [hnegative]
      exact and_comm
    · let u : ℚ := ∑ i : Fin (d + 1), (c i)⁻¹
      refine ⟨1, ratVal u, fun y hy i => ⟨(hy.1 i).le, ?_⟩⟩
      have hle : c i.succ • ι (y i) ≤ ∑ j, c j.succ • ι (y j) :=
        Finset.single_le_sum (fun j _ => (smul_pos (hc j.succ) (pos_ι_of_one_lt (hy.1 j))).le)
          (Finset.mem_univ i)
      have hic : ι (y i) ≤ (c i.succ)⁻¹ • ι (ratVal 1) := by
        have hh := smul_le_smul_of_nonneg_left (hle.trans hy.2.le) (inv_nonneg.mpr (hc i.succ).le)
        simpa only [smul_smul, inv_mul_cancel₀ (hc i.succ).ne', one_smul] using hh
      have hu : (c i.succ)⁻¹ ≤ u :=
        Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hc j).le) (Finset.mem_univ i.succ)
      apply ι_le_iff.mp
      rw [ι_qpow]
      exact hic.trans (by
        rw [ratVal_one]
        exact smul_le_smul_of_nonneg_right hu hπ.le)
  have hPne : P.Nonempty := by
    let s : ℚ := ∑ i : Fin d, c i.succ
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (hc i.succ).le
    let q : ℚ := (s + 1)⁻¹
    have hq : 0 < q := inv_pos.mpr (by linarith)
    refine ⟨fun _ => ratVal q, fun _ => contactRatVal_pos hq, ?_⟩
    change (∑ i : Fin d, c i.succ • ι (ratVal q)) < ι (ratVal 1)
    rw [← Finset.sum_smul, ratVal_one, ι_qpow, smul_smul]
    have hlt : s * q < 1 := by
      change s * (s + 1)⁻¹ < 1
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    simpa only [one_smul] using (smul_lt_smul_iff_of_pos_right hπ).mpr hlt
  have hIm : contactWeightedSlice c = T '' P := by
    ext x
    constructor
    · intro hx
      have hxpos := hx.1
      have hxs := hx.2
      rw [Fin.sum_univ_succ] at hxs
      let y : Fin d → GammaU := Fin.tail x
      have hy : y ∈ P := by
        refine ⟨fun i => hxpos i.succ, ?_⟩
        change (∑ i : Fin d, c i.succ • ι (x i.succ)) < ι (ratVal 1)
        rw [← hxs]
        exact lt_add_of_pos_left _ (smul_pos (hc 0) (pos_ι_of_one_lt (hxpos 0)))
      refine ⟨y, hy, ?_⟩
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      apply ι_injective
      rw [hT0, ← hxs]
      change (c 0)⁻¹ • (c 0 • ι (x 0) + (∑ i : Fin d, c i.succ • ι (x i.succ)) -
        ∑ i : Fin d, c i.succ • ι (x i.succ)) = ι (x 0)
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (hc 0).ne', one_smul]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · refine Fin.cases ?_ hy.1
        rw [← ι_lt_iff, ι_one, hT0]
        exact smul_pos (inv_pos.mpr (hc 0)) (sub_pos.mpr hy.2)
      · rw [Fin.sum_univ_succ, hT0, smul_smul, mul_inv_cancel₀ (hc 0).ne', one_smul]
        simp only [T, Fin.cons_succ, sub_add_cancel]
  rw [chiOf_S _ (contactWeightedSlice_definable c)]
  exact chi_b_open_convex_polyhedron S_context d _ (contactWeightedSlice_definable c)
    ⟨P, T, hPne, hpoly, haff, hinj, hIm⟩

private theorem contact_nonnegative_weights {r : ℕ} (c : Fin r → ℚ)
    (hpos : ∀ x : Fin r → GammaU, (∀ i, 1 < x i) → 0 < ∑ i, c i • ι (x i)) :
    ∀ j, 0 ≤ c j := by
  intro j
  by_contra! hj
  classical
  let s : ℚ := ∑ i ∈ Finset.univ.erase j, c i
  let w (i : Fin r) : ℚ := if i = j then (|s| + 1) / (-c j) else 1
  have hw (i : Fin r) : 0 < w i := by
    by_cases hi : i = j
    · simp only [w, ite_eq_left hi]
      exact div_pos (by linarith [abs_nonneg s]) (neg_pos.mpr hj)
    · simp [w, hi]
  have h := hpos (fun i => ratVal (w i)) (fun i => contactRatVal_pos (hw i))
  simp only [ι_qpow, smul_smul, ← Finset.sum_smul] at h
  have hπ : 0 < ι (tVal : GammaU) := pos_ι_of_one_lt (DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient)
  have hsum : 0 < ∑ i, c i * w i :=
    (smul_lt_smul_iff_of_pos_right hπ).mp (by simpa only [zero_smul] using h)
  have hrest : ∑ i ∈ Finset.univ.erase j, c i * w i = s := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [w, (Finset.mem_erase.mp hi).1]
  have hhead : c j * w j = -(|s| + 1) := by
    have hwj : w j = (|s| + 1) / (-c j) := ite_eq_left rfl
    rw [hwj]
    field_simp [hj.ne]
  rw [← Finset.sum_erase_add Finset.univ (fun i => c i * w i) (Finset.mem_univ j), hrest, hhead]
    at hsum
  linarith [le_abs_self s]

private theorem contact_ι_monomial {k : ℕ} (a : Fin k → ℤ) (x : Fin k → GammaU) :
    ι (monomial x a) = ∑ i, (a i : ℚ) • ι (x i) := by
  simp only [monomial, ι_prod, ι_zpow_rat]

private theorem simplicial_coefficient {k r : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsSimplicialCone D r) (hDcone : IsRelOpenRatCone D)
    (a : Fin k → ℤ) (hpos : ∀ t ∈ D, 1 < monomial t a) :
    chiOf S_base {t ∈ D | monomial t a = ratVal 1} ≠ 0 →
    chiOf S_base {t ∈ D | monomial t a = ratVal 1} = (-1 : ℤ) ^ (r - 1) := by
  obtain ⟨G, hG, hD⟩ := hD
  let T (x : Fin r → GammaU) (i : Fin k) := ∏ j, x j ^ G j i
  let c (j : Fin r) : ℚ := ∑ i, (a i : ℚ) * (G j i : ℚ)
  have hT (x : Fin r → GammaU) (i : Fin k) :
      ι (T x i) = ∑ j, (G j i : ℚ) • ι (x j) := by
    simp only [T, ι_prod, ι_zpow_rat]
  have hTa (x : Fin r → GammaU) :
      ι (monomial (T x) a) = ∑ j, c j • ι (x j) := by
    simp only [contact_ι_monomial, hT, Finset.smul_sum, smul_smul, c, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hTmem (x : Fin r → GammaU) (hx : ∀ j, 1 < x j) : T x ∈ D :=
    hD.symm ▸ ⟨x, hx, fun _ => rfl⟩
  have hc : ∀ j, 0 ≤ c j := by
    apply contact_nonnegative_weights
    intro x hx
    rw [← hTa]
    exact pos_ι_of_one_lt (hpos (T x) (hTmem x hx))
  let J := {t ∈ D | monomial t a = ratVal 1}
  have hJ : GammaOrderLogic.GammaDefinable S_base J := contactSliceDefinable hDcone a
  have hIm : T '' contactWeightedSlice c = J := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hTmem y hy.1, ι_injective ((hTa y).trans hy.2)⟩
    · rintro ⟨hx, hxa⟩
      rw [hD] at hx
      obtain ⟨y, hpy, hy⟩ := hx
      have heq : T y = x := funext fun i => (hy i).symm
      exact ⟨y, ⟨hpy, (hTa y).symm.trans (by rw [heq, hxa])⟩, heq⟩
  have hI := contactWeightedSlice_definable c
  have hTI : GammaOrderLogic.GammaDefinable S_base (T '' contactWeightedSlice c) := hIm.symm ▸ hJ
  have haff : IsRationalAffineMap S_context T := by
    refine ⟨fun i j => (G j i : ℚ), fun _ => 1, fun _ => GammaGroupNames.one_definable_base S_base,
      fun x i => ?_⟩
    simpa only [ι_one, add_zero] using hT x i
  have hinj : Function.Injective T := simplicialMap_injective G hG
  have hChi : chiOf S_base J = chiOf S_base (contactWeightedSlice c) := by
    rw [← hIm, chiOf_S _ hTI, chiOf_S _ hI]
    exact chi_b_rat_affine_inj S_context _ hI T haff hinj hTI
  change chiOf S_base J ≠ 0 → chiOf S_base J = (-1 : ℤ) ^ (r - 1)
  rw [hChi]
  intro hne
  cases r with
  | zero =>
    let x : Fin 0 → GammaU := Fin.elim0
    have hnone := hpos (T x) (hTmem x (fun j => Fin.elim0 j))
    have hzero := pos_ι_of_one_lt hnone
    rw [hTa, Finset.univ_eq_empty, Finset.sum_empty] at hzero
    exact (lt_irrefl _ hzero).elim
  | succ d =>
    by_cases hcp : ∀ j, 0 < c j
    · simpa only [Nat.succ_sub_one] using contactWeightedSlice_pos c hcp
    · obtain ⟨j, hj⟩ := not_forall.mp hcp
      exact (hne (contactWeightedSlice_zero c j (le_antisymm (le_of_not_gt hj) (hc j)))).elim

end

/-- **Proposition 7.5 (b), volume form.** A weaker form of Proposition 7.5 (b): it gives some
pieces as in `proposition_7_5_a_volume` with simplicial cones, not a subdivision of the pieces of
(a); the paper's form is `proposition_7_5_b` (`ContactSubdivision`). There are pieces as in
`proposition_7_5_a_volume` whose cones `D_ν` are simplicial of dimension `r_ν`, and
`χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} ∈ {0, (−1)^{r_ν − 1}}` for every `m ∈ ℤ⁺`. -/
theorem proposition_7_5_b_volume (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) :
    ∃ (K : ℕ) (P : Fin K → ConePiece 2) (r : Fin K → ℕ),
      IsConePresentation (contactDomain A g f q c) (contactLabels A g f q c) P ∧
      (∀ ν, ∀ t ∈ (P ν).D, 1 < monomial t ((P ν).a 0) ∧ 1 < monomial t ((P ν).a 1)) ∧
      ContactFormula A g f q c P ∧
      (∀ ν, IsSimplicialCone (P ν).D (r ν)) ∧
      ∀ (m : ℕ+) ν,
        chiOf S_base {t ∈ (P ν).D | monomial t ((m : ℤ) • (P ν).a 0 + (P ν).a 1) = ratVal 1} ≠ 0 →
        chiOf S_base {t ∈ (P ν).D | monomial t ((m : ℤ) • (P ν).a 0 + (P ν).a 1) = ratVal 1} =
          (-1 : ℤ) ^ (r ν - 1) := by
  obtain ⟨K, P, hP, hpos, hformula⟩ := proposition_7_5_a_volume A g f q hq c hc hg
  choose N C r hC hsimp hdis hcov using fun i => coneSubdivision (P i).D_cone
  let J := Σ i : Fin K, Fin (N i)
  let b : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun l => refineConePiece (P (b l).1) (hC (b l).1 (b l).2),
    fun l => r (b l).1 (b l).2, conePartitionPresentation P hP C hC hdis hcov b,
    ?_, conePartitionContactFormula A g f P hformula C hC hdis hcov b,
    fun l => hsimp (b l).1 (b l).2, ?_⟩
  · intro l t ht
    exact hpos (b l).1 t ((hcov (b l).1 t).mpr ⟨(b l).2, ht⟩)
  · intro m l
    have hp (t : Fin (P (b l).1).k → GammaU) (ht : t ∈ C (b l).1 (b l).2) :=
      hpos (b l).1 t ((hcov (b l).1 t).mpr ⟨(b l).2, ht⟩)
    exact simplicial_coefficient (hsimp (b l).1 (b l).2) (hC (b l).1 (b l).2)
      ((m : ℤ) • (P (b l).1).a 0 + (P (b l).1).a 1)
      (fun t ht => contactMonomialPositive t m _ _ (hp t ht).1 (hp t ht).2)

end AllExponent.Section7
