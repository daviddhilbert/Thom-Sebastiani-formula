import AllExponentSection3.Homogeneous

/-! # Section 3: Lemma 3.3 for sets in `RV₀^n`

The last sentence of Lemma 3.3: sets in `RV₀^n` are reduced to sets in `(RV^×)^n` by a finite
partition according to the vanishing coordinates. The statements here give the resulting
decomposition for a set `U ⊆ RV₀^n` and a map `f : U → RV₀^r`, both definable over `ℂ` (or with
rational value parameters).

* `zeroExtend e y`: for an order embedding `e : Fin K ↪o Fin N` and `y ∈ (RV^×)^K`, the tuple of
  `RV₀^N` whose coordinate at `e j` is `y_j` and whose other coordinates are `0`
  (`zeroExtend_apply_emb`, `zeroExtend_apply_of_notMem`); `zeroExtend e` is injective.
* `graphSet0 U f ⊆ RV₀^{n + r}`: the graph `{(x, f(x))}` of a map `f : U → RV₀^r`, `U ⊆ RV₀^n`.
* `lemma_3_3_RV0`: over `ℂ`, the graph of `f` is a finite disjoint union of definable sets
  `zeroExtend e '' P`. On such a set the coordinates outside the image of `e` vanish, and the
  others form a piece `P ⊆ (RV^×)^K` of a homogeneous decomposition (Lemma 3.3 (a), (b)), with a
  relatively open rational polyhedral cone. `lemma_3_3_RV0_rational`: the same with rational value
  parameters (over `𝕊₀`), with relatively open rational polyhedra. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

/-- Extension by zero: for an order embedding `e : Fin K ↪o Fin N` and `y ∈ (RV^×)^K`, the tuple
of `RV₀^N` whose coordinate at `e j` is `y_j` and whose coordinates outside the image of `e`
are `0`. -/
def zeroExtend {K N : ℕ} (e : Fin K ↪o Fin N) (y : Fin K → RVU) : Fin N → RV0U :=
  Function.extend e (fun j => (y j : RV0U)) 0

@[simp] theorem zeroExtend_apply_emb {K N : ℕ} (e : Fin K ↪o Fin N) (y : Fin K → RVU) (j : Fin K) :
    zeroExtend e y (e j) = (y j : RV0U) :=
  e.injective.extend_apply _ _ j

theorem zeroExtend_apply_of_notMem {K N : ℕ} (e : Fin K ↪o Fin N) (y : Fin K → RVU) {i : Fin N}
    (hi : i ∉ Set.range e) : zeroExtend e y i = 0 :=
  Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi ⟨j, hj⟩)

theorem zeroExtend_injective {K N : ℕ} (e : Fin K ↪o Fin N) : Function.Injective (zeroExtend e) := by
  intro y y' h
  funext j
  apply Units.ext
  have := congrFun h (e j)
  simpa only [zeroExtend_apply_emb] using this

/-- The graph `{(x, f(x))} ⊆ RV₀^{n + r}` of a map `f : U → RV₀^r` on a set `U ⊆ RV₀^n`. -/
def graphSet0 {B : Base (M := 𝕌)} {n r : ℕ}
    (U : GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) r))) :
    Set (Fin (n + r) → RV0U) :=
  {y | ∃ x : U, y = Fin.append x.val (f x).val}

/-! ## Private helpers -/

private theorem rvValues_decode {m : ℕ} (c : (rawRVSpace (M := 𝕌) m).domain) :
    rvValues ((rawRVSpace (M := 𝕌) m).decode c) = c.val :=
  Space.ofEmbedding_decode rvValues rvValues_injective (rawRVSpace (M := 𝕌) m).domain_definable c

private def rvSplitGlobalMap (S : Set 𝕌) (n r : ℕ) :
    Map (DefSet.univ (rawRVSpace (M := 𝕌) (n + r)) S)
      (DefSet.univ ((rawRVSpace (M := 𝕌) n).prod (rawRVSpace (M := 𝕌) r)) S) := by
  let f : (Fin (n + r) → RV0U) → (Fin n → RV0U) × (Fin r → RV0U) :=
    fun y => (fun i => y (Fin.castAdd r i), fun j => y (Fin.natAdd n j))
  let F : (Fin (n + r) → 𝕌) → (Fin n ⊕ Fin r → 𝕌) :=
    fun z => Sum.elim (fun i => z (Fin.castAdd r i)) (fun j => z (Fin.natAdd n j))
  have hFdef : S.DefinableMap LRV F := by
    intro s
    cases s with
    | inl i => exact Set.DefinableFun.proj LRV (i := Fin.castAdd r i)
    | inr j => exact Set.DefinableFun.proj LRV (i := Fin.natAdd n j)
  have hCode (c : (rawRVSpace (M := 𝕌) (n + r)).domain) :
      F c.val = Sum.elim (rvValues (f ((rawRVSpace (M := 𝕌) (n + r)).decode c)).1)
        (rvValues (f ((rawRVSpace (M := 𝕌) (n + r)).decode c)).2) := by
    have hdec := rvValues_decode c
    funext s
    cases s with
    | inl i => exact (congrFun hdec (Fin.castAdd r i)).symm
    | inr j => exact (congrFun hdec (Fin.natAdd n j)).symm
  have hdom (c : (rawRVSpace (M := 𝕌) (n + r)).domain) :
      F c.val ∈ ((rawRVSpace (M := 𝕌) n).prod (rawRVSpace (M := 𝕌) r)).domain := by
    change (F c.val ∘ Sum.inl ∈ (rawRVSpace (M := 𝕌) n).domain) ∧
      (F c.val ∘ Sum.inr ∈ (rawRVSpace (M := 𝕌) r).domain)
    rw [hCode c]
    exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩
  refine Map.ofCodes _ f F hFdef hdom ?_
  intro c
  apply Prod.ext
  · apply rvValues_injective
    exact (rvValues_decode _).trans
      (congrArg (fun z : Fin n ⊕ Fin r → 𝕌 => z ∘ Sum.inl) (hCode c))
  · apply rvValues_injective
    exact (rvValues_decode _).trans
      (congrArg (fun z : Fin n ⊕ Fin r → 𝕌 => z ∘ Sum.inr) (hCode c))

private theorem graphSet0_definable {B : Base (M := 𝕌)} {n r : ℕ}
    (U : GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) r))) :
    GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) (n + r)) (graphSet0 U f) := by
  have hpre := f.graph_definable.preimage (rvSplitGlobalMap B.real n r)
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
    have hdec := rvUnitValues_decode c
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
  exact (rvValues_decode _).trans (hCode c)

private def toRVUnitZeroMap {B : Base (M := 𝕌)} {K : ℕ}
    (X : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) K)) :
    GammaGroundMap X (GammaGroundDefSet.univ ambient.hc B (rawRVUnitSpace (M := 𝕌) 0)) where
  toFun _ := ⟨Fin.elim0, Set.mem_univ _⟩
  graph_definable := by
    have hX := X.definable.preimage
      (universalProductFst (rawRVUnitSpace (M := 𝕌) K) (rawRVUnitSpace (M := 𝕌) 0) B.real)
    apply hX.congr
    intro z
    constructor
    · intro hz
      refine ⟨⟨z.1, hz⟩, rfl, ?_⟩
      funext i
      exact i.elim0
    · rintro ⟨a, ha, -⟩
      change z.1 ∈ X.carrier
      exact ha ▸ a.property

private theorem graphSet_toRVUnitZeroMap {B : Base (M := 𝕌)} {K : ℕ}
    (X : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) K)) :
    graphSet X (toRVUnitZeroMap X) = X.carrier := by
  ext y
  change (∃ x : X, y = Fin.append x.val Fin.elim0) ↔ y ∈ X.carrier
  have h_app (x : Fin K → RVU) : Fin.append x (Fin.elim0 : Fin 0 → RVU) = x := by
    funext i
    have hi : Fin.castAdd 0 i = i := Fin.ext rfl
    simpa only [hi] using Fin.append_left x (Fin.elim0 : Fin 0 → RVU) i
  constructor
  · rintro ⟨x, rfl⟩
    rw [h_app]
    exact x.property
  · intro hy
    exact ⟨⟨y, hy⟩, (h_app y).symm⟩

private theorem zeroExtend_ne_zero_iff {K M : ℕ} (e : Fin K ↪o Fin M) (y : Fin K → RVU) (i : Fin M) :
    zeroExtend e y i ≠ 0 ↔ i ∈ Set.range e := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (zeroExtend_apply_of_notMem e y hnot)
  · rintro ⟨j, rfl⟩
    rw [zeroExtend_apply_emb]
    exact Units.ne_zero (y j)

private theorem decompose_rv0_set {B : Base (M := 𝕌)} {M : ℕ}
    {PropD : ∀ {k : ℕ}, Set (Fin k → GammaU) → Prop}
    (hdecomp : ∀ {K : ℕ} (X : GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) K)),
      ∃ (L : ℕ) (P : Fin L → HomogeneousPiece B K),
        (∀ l, PropD (P l).D) ∧
        (∀ a b, a ≠ b → Disjoint (P a).carrier.carrier (P b).carrier.carrier) ∧
        (⋃ l, (P l).carrier.carrier) = X.carrier)
    (G : GammaGroundDefSet ambient.hc B (rawRVSpace (M := 𝕌) M)) :
    ∃ (N : ℕ) (K : Fin N → ℕ) (e : ∀ j, Fin (K j) ↪o Fin M)
      (P : ∀ j, HomogeneousPiece B (K j)),
      (∀ j, PropD (P j).D) ∧
      (∀ j, GammaGroundDefinable ambient.hc B (rawRVSpace (M := 𝕌) M)
        (zeroExtend (e j) '' (P j).carrier.carrier)) ∧
      (∀ i j, i ≠ j → Disjoint (zeroExtend (e i) '' (P i).carrier.carrier)
        (zeroExtend (e j) '' (P j).carrier.carrier)) ∧
      (⋃ j, zeroExtend (e j) '' (P j).carrier.carrier) = G.carrier := by
  let emb (S : Finset (Fin M)) : Fin S.card ↪o Fin M := S.orderEmbOfFin rfl
  let X (S : Finset (Fin M)) :
      GammaGroundDefSet ambient.hc B (rawRVUnitSpace (M := 𝕌) S.card) :=
    ⟨zeroExtend (emb S) ⁻¹' G.carrier,
      G.definable.preimage (zeroExtendGlobalMap B.real (emb S))⟩
  choose L P hPD hPdis hPcov using fun S : Finset (Fin M) => hdecomp (X S)
  let J := (S : Finset (Fin M)) × Fin (L S)
  let _ : Fintype J := Fintype.ofFinite J
  let eqv : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => (eqv j).1.card, fun j => emb (eqv j).1,
    fun j => P (eqv j).1 (eqv j).2, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hPD (eqv j).1 (eqv j).2
  · intro j
    exact (P (eqv j).1 (eqv j).2).carrier.definable.image
      (zeroExtendGlobalMap B.real (emb (eqv j).1))
  · intro a b hab
    have hne : eqv a ≠ eqv b := fun h => hab (eqv.injective h)
    by_cases hS : (eqv a).1 = (eqv b).1
    · cases ea : eqv a with
      | mk S₁ l₁ =>
        cases eb : eqv b with
        | mk S₂ l₂ =>
          rw [ea, eb] at hS hne
          dsimp only at hS
          subst hS
          have hl : l₁ ≠ l₂ := fun hl => hne (by subst hl; rfl)
          dsimp only
          rw [ea, eb]
          exact Set.disjoint_image_of_injective (zeroExtend_injective (emb S₁)) (hPdis S₁ l₁ l₂ hl)
    · apply Set.disjoint_left.mpr
      rintro x ⟨y₁, -, rfl⟩ ⟨y₂, -, hy₂⟩
      apply hS
      ext i
      have h1 : i ∈ (eqv a).1 ↔ zeroExtend (emb (eqv a).1) y₁ i ≠ 0 := by
        rw [zeroExtend_ne_zero_iff, Finset.range_orderEmbOfFin]
        rfl
      have h2 : i ∈ (eqv b).1 ↔ zeroExtend (emb (eqv b).1) y₂ i ≠ 0 := by
        rw [zeroExtend_ne_zero_iff, Finset.range_orderEmbOfFin]
        rfl
      rw [h1, h2, hy₂]
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, y, hy, rfl⟩
      have hyX : y ∈ (X (eqv j).1).carrier := by
        rw [← hPcov (eqv j).1]
        exact Set.mem_iUnion.mpr ⟨(eqv j).2, hy⟩
      exact hyX
    · intro hx
      let S : Finset (Fin M) := Finset.univ.filter (fun i => x i ≠ 0)
      have hne (k : Fin S.card) : x (emb S k) ≠ 0 := by
        have hk : emb S k ∈ S := S.orderEmbOfFin_mem rfl k
        exact (Finset.mem_filter.mp hk).2
      let y : Fin S.card → RVU := fun k => Units.mk0 (x (emb S k)) (hne k)
      have hyx : zeroExtend (emb S) y = x := by
        funext i
        by_cases hi : i ∈ Set.range (emb S)
        · obtain ⟨k, rfl⟩ := hi
          rw [zeroExtend_apply_emb]
          rfl
        · rw [zeroExtend_apply_of_notMem (emb S) y hi]
          have hiS : i ∉ S := by
            rwa [Finset.range_orderEmbOfFin] at hi
          have hnot : ¬ (x i ≠ 0) := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact (not_not.mp hnot).symm
      have hyX : y ∈ (X S).carrier := by
        change zeroExtend (emb S) y ∈ G.carrier
        rwa [hyx]
      rw [← hPcov S, Set.mem_iUnion] at hyX
      obtain ⟨l, hl⟩ := hyX
      refine ⟨eqv.symm ⟨S, l⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨y, hl, hyx⟩

/-- **Lemma 3.3 for sets in `RV₀^n`** (over `ℂ`). For a set `U ⊆ RV₀^n` and a map
`f : U → RV₀^r`, both definable over `ℂ`, the graph of `f` is a finite disjoint union of sets
`zeroExtend e_j '' P_j`, each definable over `ℂ`: the coordinates outside the image of `e_j`
vanish, and the others form a piece `P_j ⊆ (RV^×)^{K_j}` of a homogeneous decomposition with a
relatively open rational polyhedral cone. -/
theorem lemma_3_3_RV0 {n r : ℕ} (U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) r))) :
    ∃ (N : ℕ) (K : Fin N → ℕ) (e : ∀ j, Fin (K j) ↪o Fin (n + r))
      (P : ∀ j, HomogeneousPiece C_base (K j)),
      (∀ j, IsRelOpenRatCone (P j).D) ∧
      (∀ j, GammaGroundDefinable ambient.hc C_base (rawRVSpace (M := 𝕌) (n + r))
        (zeroExtend (e j) '' (P j).carrier.carrier)) ∧
      (∀ i j, i ≠ j → Disjoint (zeroExtend (e i) '' (P i).carrier.carrier)
        (zeroExtend (e j) '' (P j).carrier.carrier)) ∧
      (⋃ j, zeroExtend (e j) '' (P j).carrier.carrier) = graphSet0 U f :=
  decompose_rv0_set
    (fun X => by
      obtain ⟨L, P, hD, hdis, hcov⟩ := lemma_3_3 X (toRVUnitZeroMap X)
      rw [graphSet_toRVUnitZeroMap] at hcov
      exact ⟨L, P, hD, hdis, hcov⟩)
    ⟨graphSet0 U f, graphSet0_definable U f⟩

/-- **Lemma 3.3 for sets in `RV₀^n`, with rational value parameters** (over `𝕊₀ = ℂ ∪ ℚ`): the
same decomposition, with relatively open rational polyhedra. -/
theorem lemma_3_3_RV0_rational {n r : ℕ}
    (U : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) n))
    (f : GammaGroundMap U (GammaGroundDefSet.univ ambient.hc S0_base (rawRVSpace (M := 𝕌) r))) :
    ∃ (N : ℕ) (K : Fin N → ℕ) (e : ∀ j, Fin (K j) ↪o Fin (n + r))
      (P : ∀ j, HomogeneousPiece S0_base (K j)),
      (∀ j, IsRelOpenRatPolyhedron (P j).D) ∧
      (∀ j, GammaGroundDefinable ambient.hc S0_base (rawRVSpace (M := 𝕌) (n + r))
        (zeroExtend (e j) '' (P j).carrier.carrier)) ∧
      (∀ i j, i ≠ j → Disjoint (zeroExtend (e i) '' (P i).carrier.carrier)
        (zeroExtend (e j) '' (P j).carrier.carrier)) ∧
      (⋃ j, zeroExtend (e j) '' (P j).carrier.carrier) = graphSet0 U f :=
  decompose_rv0_set
    (fun X => by
      obtain ⟨L, P, hD, hdis, hcov⟩ := lemma_3_3_rational X (toRVUnitZeroMap X)
      rw [graphSet_toRVUnitZeroMap] at hcov
      exact ⟨L, P, hD, hdis, hcov⟩)
    ⟨graphSet0 U f, graphSet0_definable U f⟩

end AllExponent.Section3
