import AllExponentSection7.ContactPieces

/-! # Section 7: presentations of the contact domain (Proposition 7.5 (a))

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ`, a slope `q = p/r` and `c ∈ ℂ`, the proof of
Proposition 7.5 applies Lemma 3.2 to `{g ≠ 0, 0 < v(U − c) < ∞}` (`contactDomain`) with the
leading-term map `(rv(g), rv(U − c))` (`contactLabels`), then Lemma 3.3 to the resulting `RV`-data.

* `ContactPresentation A g f q c`: the data so obtained. A finite partition of the domain into
  parts `A_ν`, definable over `ℂ`, with definable bijections `A_ν → 𝕃 U_ν` onto the lifts of
  objects `U_ν` of `RV[*]` over `ℂ` (Lemma 3.2), and definable bijections `U_ν → Z_ν × D_ν^♯`
  (Lemma 3.3: `Z_ν ⊆ (𝕂^×)^{m_ν}` nonempty and definable over `ℂ`, `D_ν ⊆ Γ^{k_ν}` a relatively open
  rational cone spanning `ℚ^{k_ν}`), under which the labels `(rv(g), rv(U − c))` become the
  functions `G_ν = z^{α_{ν,0}} u^{a_{ν,0}}` and `H_ν = z^{α_{ν,1}} u^{a_{ν,1}}` of the piece
  (`ConePiece.coord`).
* `contactPresentation_nonempty`: such a presentation exists.
* `ContactPresentation.isConePresentation`: every such presentation computes the motivic volumes
  of the subsets `{x : (rv(g(x)), rv(U(x) − c)) ∈ T}` as in `IsConePresentation`.
* Proposition 7.5 (a) for every presentation (`ContactPresentation.contactFormula`; the
  existential form is `contactPresentation_formula`): for every such presentation and every
  `m ∈ ℤ⁺`,
  `C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)` (`ContactFormula`), where
  `α_ν(t) = a_{ν,0} · t`, `e_ν(t) = a_{ν,1} · t` are the value functions of `G_ν`, `H_ν` and
  `E_ν(m)` is the class of Corollary 4.3 for `G_ν^m H_ν`. The pieces and the functions do not
  depend on `m`.

Proposition 7.5 (b) for these presentations, and the statements `proposition_7_5_a`,
`proposition_7_5_b` of Proposition 7.5 in the paper's form, are in `ContactSubdivision`. -/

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

/-- A presentation of `{x ∈ A : g(x) ≠ 0, 0 < v(U(x) − c) < ∞}` by pieces `Z_ν × D_ν^♯` as in
Lemma 3.3, with functions `G_ν`, `H_ν` representing `rv(g)` and `rv(U − c)`, as obtained from
Lemma 3.2 over `ℂ` followed by Lemma 3.3 over `ℂ`:

* the domain is the disjoint union of parts `A_ν` (`part`), definable over `ℂ`;
* each `A_ν` is in definable bijection (`lift`) with the lift `𝕃 U_ν` of an object `U_ν` of
  `RV[d_ν]` defined over `ℂ` (`obj`);
* each `U_ν` is in definable bijection (`chart`) with `Z_ν × D_ν^♯ ⊆ (RV^×)^{m_ν + k_ν}`
  (`chartSet`), where `Z_ν ⊆ (𝕂^×)^{m_ν}` is nonempty and defined over `ℂ` and `D_ν ⊆ Γ^{k_ν}` is a
  relatively open rational cone spanning `ℚ^{k_ν}` (`piece`);
* under these bijections the labels `(rv(g), rv(U − c))` become `(G_ν, H_ν)`, the functions
  `F_{ν,0} = z^{α_{ν,0}} u^{a_{ν,0}}` and `F_{ν,1} = z^{α_{ν,1}} u^{a_{ν,1}}` of the piece
  (`label`). -/
structure ContactPresentation (q : ℚ) (c : ℂ) where
  /-- The number of pieces. -/
  K : ℕ
  /-- The pieces `Z_ν × D_ν^♯` with the functions `G_ν = F_{ν,0}` and `H_ν = F_{ν,1}`. -/
  piece : Fin K → ConePiece 2
  /-- `Z_ν` is nonempty. -/
  Z_nonempty : ∀ ν, (piece ν).Z.carrier.Nonempty
  /-- `D_ν` spans `ℚ^{k_ν}`. -/
  D_spans : ∀ ν, SpansCharacters (piece ν).D
  /-- The set `Z_ν × D_ν^♯ ⊆ (RV^×)^{m_ν + k_ν}`, definable over `ℂ`. -/
  chartSet : ∀ ν, GammaGroundDefSet ambient.hc C_base
    (rawRVUnitSpace (M := 𝕌) ((piece ν).m + (piece ν).k))
  chartSet_eq : ∀ ν, (chartSet ν).carrier =
    {x | (piece ν).zPart x ∈ (piece ν).Z.carrier ∧
      (fun j => vrv ((piece ν).uPart x j)) ∈ (piece ν).D}
  /-- The degree `d_ν` of `U_ν`. -/
  deg : Fin K → ℕ
  /-- The objects `U_ν` of `RV[d_ν]`, defined over `ℂ`. -/
  obj : ∀ ν, RVObjectOver C_base (deg ν)
  /-- The definable bijections `U_ν → Z_ν × D_ν^♯`. -/
  chart : ∀ ν, GammaGroundBijection (obj ν).domain (chartSet ν)
  /-- The parts `A_ν` of the domain, definable over `ℂ`. -/
  part : Fin K → GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
  part_subset : ∀ ν, (part ν).carrier ⊆ (contactDomain A g f q c).carrier
  part_disjoint : ∀ ν μ, ν ≠ μ → Disjoint (part ν).carrier (part μ).carrier
  part_cover : ∀ x ∈ (contactDomain A g f q c).carrier, ∃ ν, x ∈ (part ν).carrier
  /-- The definable bijections `A_ν → 𝕃 U_ν`. -/
  lift : ∀ ν, GammaGroundBijection (part ν) (gammaGroundObjectLift (obj ν))
  /-- On `A_ν`, `(rv(g), rv(U − c)) = (G_ν, H_ν) ∘ chart_ν ∘ pr_{U_ν} ∘ lift_ν`. -/
  label : ∀ ν (a : part ν), ∃ u : (obj ν).domain, u.val = ((lift ν).map a).val.2 ∧
    (contactLabels A g f q c ⟨a.val, part_subset ν a.property⟩).val =
      fun j => ((piece ν).coord j ((chart ν).map u).val : RV0U)

private theorem definable_S_of_C {k : ℕ} (sn : Fin k → SortTag) (S : Set (Fin k → 𝕌))
    (hS : DefinableOverBase C_base sn S) :
    DefinableOverBase S_base sn S :=
  hS.eliminate_definable_params
    (fun _ ha => (subset_closureBase S_base).1
      (DiamondIntegral.Section8.Remark815.CC_sub_real ambient ha))
    (fun _ h => h.elim)

open SpecialTransformations.DefinableGeometry in
private def prependEmptyVFC (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q C_base.real)
      (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) C_base.real) :=
  ((universalEmptyVFMap Q C_base.real).pair (Map.id (DefSet.univ Q C_base.real))).toUniv

private theorem emptyVF_prod_eta {T : Type} (q : (Fin 0 → VFU) × T) :
    (Fin.elim0, q.2) = q :=
  Prod.ext (Subsingleton.elim _ _) rfl

open SpecialTransformations.DefinableGeometry in
private def emptyVFSliceC {Q : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc C_base ((rawVFSpace (M := 𝕌) 0).prod Q)) :
    GammaGroundDefSet ambient.hc C_base Q :=
  ⟨{q | (Fin.elim0, q) ∈ D.carrier}, D.definable.preimage (prependEmptyVFC Q)⟩

open SpecialTransformations.DefinableGeometry in
private def emptyVFSliceMapC {Q R : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc C_base ((rawVFSpace (M := 𝕌) 0).prod Q))
    (f : ((rawVFSpace (M := 𝕌) 0).prod Q).Carrier → R.Carrier)
    (hf : GammaGroundDefinable ambient.hc C_base (((rawVFSpace (M := 𝕌) 0).prod Q).prod R)
      {z | z.1 ∈ D.carrier ∧ f z.1 = z.2}) :
    GammaGroundMap (emptyVFSliceC D) (GammaGroundDefSet.univ ambient.hc C_base R) where
  toFun u := ⟨f (Fin.elim0, u.val), Set.mem_univ _⟩
  graph_definable := by
    apply (hf.preimage (Map.prodUnivMap (prependEmptyVFC Q) (Map.id (DefSet.univ R C_base.real)))).congr
    intro z
    change ((Fin.elim0, z.1) ∈ D.carrier ∧ f (Fin.elim0, z.1) = z.2) ↔ _
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨hu ▸ u.property, hu ▸ he⟩

open SpecialTransformations.DefinableGeometry in
private theorem valueLiftsC {m e : ℕ}
    (S : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
    (ρ : GammaGroundMap S (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (U : ∀ i, RVObjectOver C_base (d i))
      (label : ∀ i, GammaGroundMap (U i).domain
        (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
      (part : Fin N → GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0))
      (hpart : ∀ i, (part i).carrier ⊆ S.carrier)
      (f : ∀ i, GammaGroundBijection (part i) (gammaGroundObjectLift (U i))),
      (∀ i j, i ≠ j → Disjoint (part i).carrier (part j).carrier) ∧
      (∀ x, x ∈ S.carrier ↔ ∃ i, x ∈ (part i).carrier) ∧
      ∀ i (a : part i), ∃ u : (U i).domain, u.val = ((f i).map a).val.2 ∧
        (label i u).val = (ρ ⟨a.val, hpart i a.property⟩).val := by
  let sourceProj := universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawMixedSpace m 0) C_base.real
  let paramS : GammaGroundDefSet ambient.hc C_base (AllExponent.Section3.paramMixedSpace 0 m 0) :=
    ⟨{x | x.2 ∈ S.carrier}, S.definable.preimage sourceProj⟩
  let forgetParam : GammaGroundMap paramS S :=
    GammaGroundMap.ofGlobal paramS S sourceProj (fun x => x.property)
  obtain ⟨N, pieces, hdisjoint, hcover⟩ := AllExponent.Section3.lemma_3_2_C paramS (ρ.comp forgetParam)
  let F (i : Fin N) := (pieces i).family
  let part (i : Fin N) := emptyVFSliceC (pieces i).piece
  have hpart (i : Fin N) : (part i).carrier ⊆ S.carrier :=
    fun _ hx => (pieces i).piece_subset hx
  let volume (i : Fin N) :=
    emptyVFSliceMapC (R := rawRVSpace (F i).k) (F i).domain (F i).volume (F i).volume_definable
  let U (i : Fin N) : RVObjectOver C_base (F i).k :=
    { arity := (F i).arity
      domain := emptyVFSliceC (F i).domain
      volume := volume i
      finite := fun y => by
        apply (((F i).volume_finite Fin.elim0 y.val).preimage Subtype.val_injective.injOn).subset
        intro u hu
        exact ⟨u.property, congrArg Subtype.val hu⟩
      nonzero := fun u j => (F i).volume_ne_zero _ u.property j }
  let label (i : Fin N) :=
    emptyVFSliceMapC (R := rawRVSpace e) (F i).domain (F i).label (F i).label_definable
  have hlift (i : Fin N) (q : (rawMixedSpace (M := 𝕌) (F i).k (F i).arity).Carrier) :
      q ∈ (gammaGroundObjectLift (U i)).carrier ↔ (Fin.elim0, q) ∈ (F i).liftCarrier := by
    constructor
    · rintro ⟨u, hu, he⟩
      change (Fin.elim0, q.2) ∈ (F i).domain.carrier ∧
        (F i).volume (Fin.elim0, q.2) = DiamondIntegral.Section2.tupleRV 𝕌 q.1
      rw [← hu]
      exact ⟨u.property, he⟩
    · rintro ⟨hu, he⟩
      exact ⟨⟨q.2, hu⟩, rfl, he⟩
  let liftMap (i : Fin N) : GammaGroundMap (part i) (gammaGroundObjectLift (U i)) := by
    let Q := rawMixedSpace (M := 𝕌) (F i).k (F i).arity
    let R := (rawVFSpace (M := 𝕌) 0).prod Q
    let f := emptyVFSliceMapC (R := R) (pieces i).piece (pieces i).map (pieces i).map_definable
    let proj := GammaGroundMap.ofGlobal (GammaGroundDefSet.univ ambient.hc C_base R)
      (GammaGroundDefSet.univ ambient.hc C_base Q)
      (universalProductSnd (rawVFSpace (M := 𝕌) 0) Q C_base.real) (fun _ => Set.mem_univ _)
    refine (proj.comp f).corestrict ?_
    intro x
    apply (hlift i _).mpr
    change (Fin.elim0, ((pieces i).map (Fin.elim0, x.val)).2) ∈ (F i).liftCarrier
    rw [emptyVF_prod_eta, ← (pieces i).map_image]
    exact ⟨(Fin.elim0, x.val), x.property, rfl⟩
  have liftMap_val (i : Fin N) (x : part i) :
      (liftMap i x).val = ((pieces i).map (Fin.elim0, x.val)).2 := rfl
  let bij (i : Fin N) : GammaGroundBijection (part i) (gammaGroundObjectLift (U i)) :=
    { map := liftMap i
      bijective := by
        constructor
        · intro x x' hx
          have hs := congrArg Subtype.val hx
          rw [liftMap_val, liftMap_val] at hs
          have hmap := Prod.ext (Subsingleton.elim _ _) hs
          exact Subtype.ext (congrArg Prod.snd ((pieces i).map_injOn x.property x'.property hmap))
        · intro q
          have hq := (hlift i q.val).mp q.property
          rw [← (pieces i).map_image] at hq
          obtain ⟨x, hx, hmap⟩ := hq
          have hx' : (Fin.elim0, x.2) ∈ (pieces i).piece.carrier := by
            rwa [emptyVF_prod_eta]
          refine ⟨⟨x.2, hx'⟩, Subtype.ext ?_⟩
          rw [liftMap_val]
          change ((pieces i).map (Fin.elim0, x.2)).2 = q.val
          rw [emptyVF_prod_eta, hmap] }
  refine ⟨N, fun i => (F i).k, U, label, part, hpart, bij, ?_, ?_, ?_⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdisjoint i j hne) hi hj
  · intro x
    change (Fin.elim0, x) ∈ paramS.carrier ↔ ∃ i, (Fin.elim0, x) ∈ (pieces i).piece.carrier
    rw [← hcover, Set.mem_iUnion]
  · intro i x
    have hq := (hlift i _).mp (liftMap i x).property
    refine ⟨⟨(liftMap i x).val.2, hq.1⟩, rfl, ?_⟩
    have he := ((pieces i).map_label (Fin.elim0, x.val) x.property).symm
    have hparam := emptyVF_prod_eta ((pieces i).map (Fin.elim0, x.val))
    change (F i).label (Fin.elim0, (liftMap i x).val.2) = _
    rw [liftMap_val]
    exact (congrArg (fun q => (F i).label (q.1, q.2.2)) hparam).trans he

open SpecialTransformations.DefinableGeometry in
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
  exact ((Space.ofEmbedding_decode rvValues rvValues_injective (rawRVSpace M).domain_definable _)).trans (hCode c)

private def sortedTransferRVUnitDomainC {N : ℕ}
    (U : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) N)) :
    GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) N) where
  carrier := U.carrier
  definable :=
    (gammaGroundRVUnit_definable_iff U.carrier).mpr
      (definable_S_of_C _ _ ((gammaGroundRVUnit_definable_iff U.carrier).mp U.definable))

open SpecialTransformations.DefinableGeometry in
private def rvProdUnitEmbed (S : Set 𝕌) (m r : ℕ) :
    Map (DefSet.univ ((rawRVSpace (M := 𝕌) m).prod (rawRVUnitSpace (M := 𝕌) r)) S)
      (DefSet.univ (rawRVSpace (M := 𝕌) (m + r)) S) :=
  (rvAppendMap S m r).comp
    (Map.prodUnivMap (Map.id (DefSet.univ (rawRVSpace (M := 𝕌) m) S))
      (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) r) S)))

open SpecialTransformations.DefinableGeometry in
private theorem rvProdUnitEmbed_injective {S : Set 𝕌} {m r : ℕ}
    {z₁ z₂ : (rawRVSpace (M := 𝕌) m).Carrier × (rawRVUnitSpace (M := 𝕌) r).Carrier}
    (h : (rvProdUnitEmbed S m r ⟨z₁, Set.mem_univ _⟩).val =
      (rvProdUnitEmbed S m r ⟨z₂, Set.mem_univ _⟩).val) : z₁ = z₂ := by
  have hpair := rvAppend_injective (a₁ := (z₁.1, fun i => (z₁.2 i : RV0U)))
    (a₂ := (z₂.1, fun i => (z₂.2 i : RV0U))) h
  refine Prod.ext (Prod.mk.inj hpair).1 ?_
  funext i
  exact Units.ext (congrFun (Prod.mk.inj hpair).2 i)

open SpecialTransformations.DefinableGeometry DiamondIntegral.Section5 in
private def sortedTransferRVToUnitMapC {m r : ℕ}
    {U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) m)}
    {V : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) r)}
    (f : GammaGroundMap U V) :
    GammaGroundMap (sortedTransferRVDomain definable_S_of_C U) (sortedTransferRVUnitDomainC V) where
  toFun u := ⟨(f ⟨u.val, u.property⟩).val, (f ⟨u.val, u.property⟩).property⟩
  graph_definable := by
    let G : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) (m + r)) :=
      ⟨_, f.graph_definable.image (rvProdUnitEmbed C_base.real m r)⟩
    let G_S := sortedTransferRVDomain definable_S_of_C G
    apply (G_S.definable.preimage (rvProdUnitEmbed S_base.real m r)).congr
    intro z
    constructor
    · rintro ⟨w, ⟨a, ha, hfa⟩, hw⟩
      have hwz : w = z := rvProdUnitEmbed_injective (S := C_base.real) hw
      subst hwz
      exact ⟨⟨a.val, a.property⟩, ha, hfa⟩
    · rintro ⟨a, ha, hfa⟩
      exact ⟨z, ⟨⟨a.val, a.property⟩, ha, hfa⟩, rfl⟩

open DiamondIntegral.Section5 in
private def sortedTransferRVToUnitBijectionC {m r : ℕ}
    {U : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) m)}
    {V : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) r)}
    (f : GammaGroundBijection U V) :
    GammaGroundBijection (sortedTransferRVDomain definable_S_of_C U)
      (sortedTransferRVUnitDomainC V) where
  map := sortedTransferRVToUnitMapC f.map
  bijective := by
    constructor
    · intro x y hxy
      have h := f.bijective.1 (Subtype.ext (congrArg Subtype.val hxy))
      exact Subtype.ext (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := f.bijective.2 ⟨y.val, y.property⟩
      exact ⟨⟨x.val, x.property⟩, Subtype.ext (congrArg Subtype.val hx)⟩

open DiamondIntegral.Section5 in
private theorem transferredMixedBijectionC_val {a b c d : ℕ}
    {X : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) a b)}
    {Y : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) c d)}
    (f : GammaGroundBijection X Y) (x : sortedTransferMixedDomain definable_S_of_C X) :
    ((sortedTransferMixedBijection definable_S_of_C f).map x).val =
      (f.map ⟨x.val, x.property⟩).val := by
  change ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y)).symm
    (nativeMixedDomainEquiv Y (f.map ((nativeMixedDomainEquiv X).symm
      (nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C X) x))))).val = _
  rw [show nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C X) x =
    nativeMixedDomainEquiv X ⟨x.val, x.property⟩ from rfl, Equiv.symm_apply_apply]
  change ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y)).symm
    ((nativeMixedDomainEquiv (sortedTransferMixedDomain definable_S_of_C Y))
      ⟨_, (f.map ⟨x.val, x.property⟩).property⟩)).val = _
  rw [Equiv.symm_apply_apply]

private def conePieceCoordMatrix {e : ℕ} (P : ConePiece e) :
    Matrix (Fin e) (Fin (P.m + P.k)) ℤ :=
  fun j => Fin.append (P.α j) (P.a j)

private theorem monomial_conePieceCoordMatrix {e : ℕ} (P : ConePiece e)
    (x : Fin (P.m + P.k) → RVU) (j : Fin e) :
    monomial x (conePieceCoordMatrix P j) = P.coord j x := by
  simp only [monomial, ConePiece.coord, ConePiece.zPart, ConePiece.uPart,
    conePieceCoordMatrix, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply]

open SpecialTransformations.DefinableGeometry in
private def conePieceCoordMapS {e : ℕ} (P : ConePiece e)
    (CS : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))) :
    GammaGroundMap CS (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :=
  (GammaGroundMap.ofGlobal _ _
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) e) S_base.real))
    (fun _ => Set.mem_univ _)).comp
    (gammaGroundRVUnitRectangularMonomialMap CS (conePieceCoordMatrix P))

private theorem conePieceCoordMapS_val {e : ℕ} (P : ConePiece e)
    (CS : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k)))
    (x : CS) :
    (conePieceCoordMapS P CS x).val = fun j => (P.coord j x.val : RV0U) := by
  funext j
  change ((monomial x.val (conePieceCoordMatrix P j) : RVU) : RV0U) = _
  rw [monomial_conePieceCoordMatrix]

private theorem monomial_add_p {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a b : Fin N → ℤ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, zpow_add, Finset.prod_mul_distrib]

private theorem monomial_neg_p {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a : Fin N → ℤ) : monomial x (-a) = (monomial x a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem monomial_smul_p {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (c : ℤ) (a : Fin N → ℤ) : monomial x (c • a) = (monomial x a) ^ c := by
  rw [monomial, monomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem monomial_map_p {G H : Type*} [CommGroup G] [CommGroup H] {N : ℕ}
    (h : G →* H) (x : Fin N → G) (a : Fin N → ℤ) :
    h (monomial x a) = monomial (fun i => h (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem monomial_value_p {N : ℕ} (x : Fin N → RVU) (a : Fin N → ℤ) :
    vrv (monomial x a) = monomial (fun i => vrv (x i)) a :=
  monomial_map_p vrv x a

private theorem ratVal_zero_p : ratVal 0 = 1 := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, zero_smul,
    DiamondIntegral.Section8.GammaCells.ι_one]

private theorem ratVal_zpow_p (q : ℚ) (c : ℤ) : ratVal q ^ c = ratVal (c * q) := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
    DiamondIntegral.Section8.GammaCells.ι_qpow, mul_smul, Int.cast_smul_eq_zsmul]

private theorem ratVal_neg_p (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  simpa using (ratVal_zpow_p q (-1)).symm

private theorem rvScalarT_one_p : rvScalarT 1 = Section2.rv 𝕌 tElem := by
  simp only [rvScalarT, cVF, map_one, one_mul]

private theorem rvU_zero_p : rvU 0 = 0 :=
  map_zero RVOperations.rvHom

private theorem rvU_mul_p (x y : VFU) : rvU (x * y) = rvU x * rvU y :=
  RVOperations.rv_mul x y

private theorem rvU_pow_p (x : VFU) (k : ℕ) : rvU (x ^ k) = rvU x ^ k :=
  map_pow RVOperations.rvHom x k

private theorem rv_tElem_ne_zero_p : Section2.rv 𝕌 tElem ≠ 0 := by
  intro hz
  have hval : (Section2.rv 𝕌 tElem).val = iRVZero :=
    (congrArg Subtype.val hz).trans RVOperations.zero_val
  have hv : Values.vrv (Section2.rv 𝕌 tElem) = (ratVal 1).val := by
    change Values.vfValueHom tElem = (ratVal 1).val
    rw [DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]
  exact (ratVal 1).property (hv.symm.trans ((Values.vrv_eq_infinity_iff _).mpr hval))

private theorem isRationalPolyhedralSet_univ_p {k : ℕ} :
    IsRationalPolyhedralSet (Set.univ : Set (Fin k → GammaU)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

private theorem isRationalPolyhedralSet_ratHalfspace_p {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet (ratHalfspace a q) := by
  refine ⟨1, fun _ => a, fun _ => q, fun b => b 0, ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_compl_p {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRationalPolyhedralSet D) : IsRationalPolyhedralSet Dᶜ := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  refine ⟨N, a, q, fun b => !(β b), ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_inter_p {k : ℕ} {D₁ D₂ : Set (Fin k → GammaU)}
    (h₁ : IsRationalPolyhedralSet D₁) (h₂ : IsRationalPolyhedralSet D₂) :
    IsRationalPolyhedralSet (D₁ ∩ D₂) := by
  obtain ⟨N, a, q, β, rfl⟩ := h₁
  obtain ⟨M, a', q', β', rfl⟩ := h₂
  refine ⟨N + M, Fin.append a a', Fin.append q q',
    fun b => β (b ∘ Fin.castAdd M) && β' (b ∘ Fin.natAdd N), ?_⟩
  ext s
  simp [Function.comp_def]

private theorem isRationalPolyhedralSet_biInter_p {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin k → GammaU)) (hF : ∀ i ∈ s, IsRationalPolyhedralSet (F i)) :
    IsRationalPolyhedralSet (⋂ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      isRationalPolyhedralSet_univ_p
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact isRationalPolyhedralSet_inter_p (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem isRationalPolyhedralSet_monomial_eq_p {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | monomial s a = ratVal q} := by
  have hset : {s : Fin k → GammaU | monomial s a = ratVal q} =
      ratHalfspace a q ∩ ratHalfspace (-a) (-q) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ratHalfspace, monomial_neg_p, ratVal_neg_p,
      inv_le_inv_iff, le_antisymm_iff]
  rw [hset]
  exact isRationalPolyhedralSet_inter_p
    (isRationalPolyhedralSet_ratHalfspace_p a q) (isRationalPolyhedralSet_ratHalfspace_p (-a) (-q))

private theorem isRationalPolyhedralSet_one_lt_monomial_p {k : ℕ} (a : Fin k → ℤ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | 1 < monomial s a} := by
  have hset : {s : Fin k → GammaU | 1 < monomial s a} = (ratHalfspace a 0)ᶜ := by
    ext s
    simp [ratHalfspace, ratVal_zero_p]
  rw [hset]
  exact isRationalPolyhedralSet_compl_p (isRationalPolyhedralSet_ratHalfspace_p a 0)

private theorem isRationalPolyhedralSet_of_relOpenRatCone_p {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : IsRationalPolyhedralSet D := by
  obtain ⟨-, EqSet, IneqSet, rfl⟩ := hD
  have hset :
      {s : Fin k → GammaU | (∀ a ∈ EqSet, monomial s a = 1) ∧ ∀ c ∈ IneqSet, 1 < monomial s c} =
        (⋂ a ∈ EqSet, {s : Fin k → GammaU | monomial s a = ratVal 0}) ∩
          (⋂ c ∈ IneqSet, {s : Fin k → GammaU | 1 < monomial s c}) := by
    ext s
    simp [ratVal_zero_p]
  rw [hset]
  exact isRationalPolyhedralSet_inter_p
    (isRationalPolyhedralSet_biInter_p EqSet _ fun a _ => isRationalPolyhedralSet_monomial_eq_p a 0)
    (isRationalPolyhedralSet_biInter_p IneqSet _ fun c _ => isRationalPolyhedralSet_one_lt_monomial_p c)

private theorem isRationalPolyhedralSet_contactSlice_p {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (b : Fin k → ℤ) :
    IsRationalPolyhedralSet {t ∈ D | monomial t b = ratVal 1} :=
  isRationalPolyhedralSet_inter_p (isRationalPolyhedralSet_of_relOpenRatCone_p hD)
    (isRationalPolyhedralSet_monomial_eq_p b 1)

open DiamondIntegral.Section4 in
private theorem chiOf_empty_p {k : ℕ} :
    chiOf S_base (∅ : Set (Fin k → GammaU)) = 0 := by
  unfold chiOf
  split
  next h =>
    have he : GammaIndicators.indicatorFamily S_base ∅ h.1 = 0 := by
      apply Subtype.ext
      funext x
      simp [GammaIndicators.indicatorFamily]
    rw [he, map_zero]
  next => rfl

open SpecialTransformations.DefinableGeometry in
private theorem rvMonomial_eq_t_definable_p {k : ℕ} (a : Fin k → ℤ) :
    GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) k)
      {x | (monomial x a).val = Section2.rv 𝕌 tElem} := by
  have hT : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => Section2.rv 𝕌 tElem} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  let h := (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 1) S_base.real)).comp
    (rvUnitRectangularMonomialMap S_base.real (fun _ : Fin 1 => a))
  refine (hT.preimage h).congr fun x => ?_
  change (fun _ : Fin 1 => (monomial x a).val) ∈
    ({fun _ : Fin 1 => Section2.rv 𝕌 tElem} : Set (Fin 1 → RV0U)) ↔ _
  rw [Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  rfl

open SpecialTransformations.DefinableGeometry in
private def contactTarget_p (m : ℕ+) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  let U : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 2) :=
    ⟨{u | (monomial u ![(m : ℤ), 1]).val = Section2.rv 𝕌 tElem},
      rvMonomial_eq_t_definable_p ![(m : ℤ), 1]⟩
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 2) S_base.real))
    (fun _ => Set.mem_univ _)).image

private theorem mem_contactTarget_p (m : ℕ+) (y : Fin 2 → RV0U) :
    y ∈ (contactTarget_p m).carrier ↔ y 0 ^ (m : ℕ) * y 1 = Section2.rv 𝕌 tElem := by
  change (∃ u : {u : Fin 2 → RVU | (monomial u ![(m : ℤ), 1]).val = Section2.rv 𝕌 tElem},
      (fun i : Fin 2 => (u.val i : RV0U)) = y) ↔ _
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    simpa only [Set.mem_ofPred_eq, monomial, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zpow_natCast, zpow_one, Units.val_mul,
      Units.val_pow_eq_pow_val] using hu
  · intro hy
    have hy0 : y 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow m.ne_zero, zero_mul] at hy
      exact rv_tElem_ne_zero_p hy.symm
    have hy1 : y 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero] at hy
      exact rv_tElem_ne_zero_p hy.symm
    let u : Fin 2 → RVU := ![Units.mk0 (y 0) hy0, Units.mk0 (y 1) hy1]
    refine ⟨⟨u, ?_⟩, ?_⟩
    · simpa only [Set.mem_ofPred_eq, monomial, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zpow_natCast, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, u,
        Units.val_mk0] using hy
    · funext i
      fin_cases i <;> rfl

private theorem contactFormula_of_cone {q : ℚ} {c : ℂ} {K : ℕ}
    (P : Fin K → ConePiece 2)
    (hvol : IsConePresentation (contactDomain A g f q c) (contactLabels A g f q c) P) :
    ContactFormula A g f q c P := by
  intro m e a₀ ha ha₀ X hr hw hdom
  let D := milnorSlice (mixedToS (setCToS0 (contactSet A g f q c)))
    (vfMapToS (mapCToS0 ((contactMap A g f q c (m : ℕ)).restrict (contactSet_subset A g f q c))))
  have hD : ∀ x, x ∈ D.carrier ↔
      ∃ a : contactDomain A g f q c, a.val = x ∧
        (contactLabels A g f q c a).val ∈ (contactTarget_p m).carrier := by
    intro x
    constructor
    · rintro ⟨a, rfl, hrv⟩
      obtain ⟨a₁, ha₁_eq, hg₁, hpos₁⟩ := a.property
      have ha_sub : (⟨a.val, contactSet_subset A g f q c a.property⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      change rvU ((g ⟨a.val, contactSet_subset A g f q c a.property⟩).val 0 ^ (m : ℕ) *
          ((ratioMap A g f q ⟨a.val, contactSet_subset A g f q c a.property⟩).val 0 - cVF c)) =
        Section2.rv 𝕌 tElem at hrv
      rw [ha_sub] at hrv
      have huc₁ : (ratioMap A g f q a₁).val 0 - cVF c ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hrv
        exact rv_tElem_ne_zero_p (hrv.symm.trans rvU_zero_p)
      have hmem : a.val ∈ (contactDomain A g f q c).carrier :=
        ⟨a₁, ha₁_eq, hg₁, huc₁, hpos₁⟩
      refine ⟨⟨a.val, hmem⟩, rfl, ?_⟩
      rw [mem_contactTarget_p]
      have ha_sub' : (⟨a.val, contactDomain_subset A g f q c hmem⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      change rvU ((g ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0) ^ (m : ℕ) *
          rvU ((ratioMap A g f q ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0 - cVF c) =
        Section2.rv 𝕌 tElem
      rw [ha_sub', ← rvU_pow_p, ← rvU_mul_p]
      exact hrv
    · rintro ⟨a, rfl, hT⟩
      obtain ⟨a₁, ha₁_eq, hg₁, -, hpos₁⟩ := a.property
      have hmem : a.val ∈ (contactSet A g f q c).carrier := ⟨a₁, ha₁_eq, hg₁, hpos₁⟩
      refine ⟨⟨a.val, hmem⟩, rfl, ?_⟩
      rw [mem_contactTarget_p] at hT
      have ha_sub : (⟨a.val, contactDomain_subset A g f q c a.property⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      have ha_sub' : (⟨a.val, contactSet_subset A g f q c hmem⟩ : A) = a₁ :=
        Subtype.ext ha₁_eq.symm
      change rvU ((g ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0) ^ (m : ℕ) *
          rvU ((ratioMap A g f q ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0 - cVF c) =
        Section2.rv 𝕌 tElem at hT
      change rvU ((g ⟨a.val, contactSet_subset A g f q c hmem⟩).val 0 ^ (m : ℕ) *
          ((ratioMap A g f q ⟨a.val, contactSet_subset A g f q c hmem⟩).val 0 - cVF c)) =
        Section2.rv 𝕌 tElem
      rw [ha_sub] at hT
      rw [ha_sub', rvU_mul_p, rvU_pow_p]
      exact hT
  obtain ⟨V, d, Y, hbij, hV, hsum⟩ := hvol (contactTarget_p m) D hD
  change VolObj (vfSetObject D) = _
  rw [hsum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  let Pν := P ν
  let E : Set (Fin Pν.k → GammaU) :=
    {t ∈ Pν.D | monomial t ((m : ℤ) • Pν.a 0 + Pν.a 1) = ratVal 1}
  have hV' : (V ν).carrier =
      {x : Fin (Pν.m + Pν.k) → RVU | Pν.zPart x ∈ Pν.Z.carrier ∧ Pν.uPart x ∈ sharp E ∧
        (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
          monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)).val = rvScalarT 1} := by
    rw [hV ν]
    ext x
    simp only [Set.mem_ofPred_eq, mem_contactTarget_p, rvScalarT_one_p]
    have hprod : (Pν.coord 0 x : RV0U) ^ (m : ℕ) * (Pν.coord 1 x : RV0U) =
        (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
          monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)).val := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      change (monomial (Pν.zPart x) (Pν.α 0) * monomial (Pν.uPart x) (Pν.a 0)) ^ (m : ℕ) *
          (monomial (Pν.zPart x) (Pν.α 1) * monomial (Pν.uPart x) (Pν.a 1)) = _
      rw [mul_pow, mul_mul_mul_comm, ← zpow_natCast, ← zpow_natCast,
        ← monomial_smul_p, ← monomial_smul_p, ← monomial_add_p, ← monomial_add_p]
    rw [hprod]
    constructor
    · rintro ⟨hz, hDmem, hEq⟩
      have hv1 : monomial (fun i => vrv (Pν.uPart x i)) ((m : ℤ) • Pν.a 0 + Pν.a 1) = ratVal 1 := by
        have hz1 : ∀ l, vrv (Pν.zPart x l) = 1 := Pν.Z_subset hz
        have hval : vrv (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
            monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)) =
            monomial (fun i => vrv (Pν.uPart x i)) ((m : ℤ) • Pν.a 0 + Pν.a 1) := by
          rw [map_mul, monomial_value_p, monomial_value_p]
          simp [monomial, hz1]
        rw [← hval]
        apply Subtype.ext
        change Values.vrv _ = (ratVal 1).val
        rw [hEq]
        change Values.vfValueHom tElem = (ratVal 1).val
        rw [DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]
      exact ⟨hz, ⟨hDmem, hv1⟩, hEq⟩
    · rintro ⟨hz, ⟨hDmem, -⟩, hEq⟩
      exact ⟨hz, hDmem, hEq⟩
  obtain ⟨eY⟩ := hbij ν
  by_cases hne : E.Nonempty
  · let Q : PreparedPiece :=
      { m := Pν.m
        k := Pν.k
        Z := Pν.Z
        Z_subset := Pν.Z_subset
        E := E
        E_nonempty := hne
        E_poly := isRationalPolyhedralSet_contactSlice_p Pν.D_cone ((m : ℤ) • Pν.a 0 + Pν.a 1)
        J := 1
        h := fun _ => gammaGroundRVUnitRectangularMonomialMap Pν.Z
          (fun _ : Fin 1 => (m : ℤ) • Pν.α 0 + Pν.α 1)
        h_residue := fun _ z => by
          change vrv (monomial z.val ((m : ℤ) • Pν.α 0 + Pν.α 1)) = 1
          rw [monomial_value_p]
          have hz1 : ∀ l, vrv (z.val l) = 1 := Pν.Z_subset z.property
          simp [monomial, hz1]
        a := fun _ => (m : ℤ) • Pν.a 0 + Pν.a 1
        a_const := fun _ s₁ hs₁ s₂ hs₂ => hs₁.2.trans hs₂.2.symm }
    have hV_prep : (V ν).carrier =
        {x | x ∈ Q.carrier ∧ (Q.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
      rw [hV']
      ext x
      simp only [Set.mem_ofPred_eq, PreparedPiece.carrier, PreparedPiece.H, Q]
      change (Pν.zPart x ∈ Pν.Z.carrier ∧ Pν.uPart x ∈ sharp E ∧
          (monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
            monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)).val = rvScalarT 1) ↔
        ((Pν.zPart x ∈ Pν.Z.carrier ∧ Pν.uPart x ∈ sharp E) ∧
          (if hz : Pν.zPart x ∈ Pν.Z.carrier then
            monomial (Pν.zPart x) ((m : ℤ) • Pν.α 0 + Pν.α 1) *
              monomial (Pν.uPart x) ((m : ℤ) • Pν.a 0 + Pν.a 1)
            else 1).val = rvScalarT 1)
      constructor
      · rintro ⟨hz, hu, hEq⟩
        exact ⟨⟨hz, hu⟩, by simp only [hz, ↓reduceDIte]; exact hEq⟩
      · rintro ⟨⟨hz, hu⟩, hEq⟩
        simp only [hz, ↓reduceDIte] at hEq
        exact ⟨hz, hu, hEq⟩
    have hdom_eq : kummerSingleDomain Q ⟨0, Nat.zero_lt_one⟩ (e ν) (hr ν) =
        contactKummerDomain Pν m (e ν) (hr ν) := by
      have hQh (z : Q.Z) : (Q.h ⟨0, Nat.zero_lt_one⟩ z).val 0 =
          monomial z.val ((m : ℤ) • Pν.α 0 + Pν.α 1) := rfl
      ext w
      simp only [kummerSingleDomain, contactKummerDomain, hQh, Set.mem_ofPred_eq, Subtype.exists,
        exists_prop]
      rfl
    exact corollary_4_3 Q rfl (fun t ht => ht.2) (e ν) (a₀ ν) (ha ν) (ha₀ ν) 1 one_ne_zero
      (V ν) hV_prep (Y ν) eY (X ν) (hr ν) (hw ν) ((hdom ν).trans hdom_eq.symm)
  · have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hY_empty : (Y ν).domain.carrier = ∅ := by
      ext x
      refine ⟨fun hx => ?_, False.elim⟩
      let v : V ν := eY.map ⟨x, hx⟩
      have hv := (Set.ext_iff.mp hV' v.val).mp v.property
      exact hne ⟨_, hv.2.1⟩
    change ThetaEquiv (Eb S_context (rvModPClass (Y ν))) =
      (chiOf S_base E : KMuHatVar) * dcClass (X ν) * torusVar ^ (Pν.k - 1)
    rw [hE_empty, chiOf_empty_p, Int.cast_zero, zero_mul, zero_mul,
      rvModPClass, AllExponent.Section2.rvClass,
      gammaGroundRVSemiringClass_of_empty (Y ν) hY_empty,
      map_zero, map_zero, map_zero, map_zero]

/-- Presentations as in `ContactPresentation` exist (Lemma 3.2 over `ℂ` followed by Lemma 3.3
over `ℂ`). -/
theorem contactPresentation_nonempty (q : ℚ) (c : ℂ) :
    Nonempty (ContactPresentation A g f q c) := by
  let S := contactDomain A g f q c
  let ρ := contactLabels A g f q c
  have hρ : ∀ a : S, ∀ i : Fin 2, (ρ a).val i ≠ 0 := by
    intro a i
    obtain ⟨a₀, ha₀_eq, hg₀, huc₀, -⟩ := a.property
    have ha_sub : (⟨a.val, contactDomain_subset A g f q c a.property⟩ : A) = a₀ :=
      Subtype.ext ha₀_eq.symm
    fin_cases i
    · change rvU ((g ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0) ≠ 0
      rw [ha_sub]
      exact (RVOperations.rv_ne_zero _).mpr hg₀
    · change rvU ((ratioMap A g f q ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0 - cVF c) ≠ 0
      rw [ha_sub]
      exact (RVOperations.rv_ne_zero _).mpr huc₀
  obtain ⟨N, d, U, label, part₀, hpart₀, bij₀, hdis₀, hcov₀, hlabel₀⟩ := valueLiftsC S ρ
  have hlabel_ne (i : Fin N) (u : (U i).domain) (r : Fin 2) : (label i u).val r ≠ 0 := by
    obtain ⟨y, hy⟩ := DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) ((U i).volume u).val
    let q₀ : gammaGroundObjectLift (U i) := ⟨(y, u.val), u, rfl, hy.symm⟩
    obtain ⟨a, ha⟩ := (bij₀ i).bijective.2 q₀
    obtain ⟨u', hu', hlabel'⟩ := hlabel₀ i a
    rw [ha] at hu'
    have hu : u' = u := Subtype.ext hu'
    rw [← hu, hlabel']
    exact hρ ⟨a.val, hpart₀ i a.property⟩ r
  choose L K' emb Q hD hG hd hc using fun i => lemma_3_3_RV0 (U i).domain (label i)
  have hgraph (i : Fin N) (j : Fin (L i)) {y : Fin (K' i j) → RVU}
      (hy : y ∈ (Q i j).carrier.carrier) :
      ∃ u : (U i).domain, zeroExtend (emb i j) y = Fin.append u.val (label i u).val := by
    show zeroExtend (emb i j) y ∈ graphSet0 (U i).domain (label i)
    rw [← hc i]
    exact Set.mem_iUnion.mpr ⟨j, y, hy, rfl⟩
  have hw (i : Fin N) (j : Fin (L i)) (r : Fin 2) : ∃ l, emb i j l = Fin.natAdd (U i).arity r := by
    obtain ⟨y, hy⟩ := (Q i j).nonempty
    obtain ⟨u, hu⟩ := hgraph i j hy
    by_contra hn
    have he := congrFun hu (Fin.natAdd (U i).arity r)
    rw [zeroExtend_apply_of_notMem _ _ hn, Fin.append_right] at he
    exact hlabel_ne i u r he.symm
  let w (i : Fin N) (j : Fin (L i)) (r : Fin 2) := Classical.choose (hw i j r)
  have hw' (i : Fin N) (j : Fin (L i)) (r : Fin 2) :
      emb i j (w i j r) = Fin.natAdd (U i).arity r :=
    Classical.choose_spec (hw i j r)
  choose α a ha using fun (i : Fin N) (j : Fin (L i)) (r : Fin 2) => (Q i j).coord (w i j r)
  let P (i : Fin N) (j : Fin (L i)) : ConePiece 2 :=
    ⟨(Q i j).resArity, (Q i j).valArity, (Q i j).Z, (Q i j).Z_subset, (Q i j).D, hD i j, α i j, a i j⟩
  have hZne (i : Fin N) (j : Fin (L i)) : (P i j).Z.carrier.Nonempty := by
    obtain ⟨y, hy⟩ := (Q i j).nonempty
    have hm : ((fun l => monomial y ((Q i j).basis (.inl l))),
        (fun l => monomial y ((Q i j).basis (.inr l)))) ∈ (Q i j).Z.carrier ×ˢ sharp (Q i j).D := by
      rw [← (Q i j).image]
      exact ⟨y, hy, rfl⟩
    exact ⟨_, hm.1⟩
  let left (i : Fin N) := rvSelectCoordinates (Fin.castAdd 2)
    (SpecialTransformations.DefinableGeometry.DefSet.univ
      (rawRVSpace (M := 𝕌) ((U i).arity + 2)) C_base.real)
  let F (i : Fin N) (j : Fin (L i)) := zeroExtendGlobalMap C_base.real (emb i j)
  let g_map (i : Fin N) (j : Fin (L i)) : GammaGroundMap (Q i j).carrier
      (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) (U i).arity)) :=
    GammaGroundMap.ofGlobal _ _ ((left i).comp (F i j)) (fun _ => Set.mem_univ _)
  have hg_map (i : Fin N) (j : Fin (L i)) (y : (Q i j).carrier) :
      ∃ u : (U i).domain, (g_map i j y).val = u.val ∧
        zeroExtend (emb i j) y.val = Fin.append u.val (label i u).val := by
    obtain ⟨u, hu⟩ := hgraph i j y.property
    refine ⟨u, ?_, hu⟩
    change zeroExtend (emb i j) y.val ∘ Fin.castAdd 2 = u.val
    funext l
    simp [Function.comp_apply, hu]
  have hgi (i : Fin N) (j : Fin (L i)) : Function.Injective (g_map i j) := by
    intro y z hyz
    obtain ⟨u, hu, huy⟩ := hg_map i j y
    obtain ⟨v, hv, hvz⟩ := hg_map i j z
    have huv : u = v := Subtype.ext (hu.symm.trans ((congrArg Subtype.val hyz).trans hv))
    subst v
    exact Subtype.ext (zeroExtend_injective (emb i j) (huy.trans hvz.symm))
  have hg_sub (i : Fin N) (j : Fin (L i)) :
      (g_map i j).image.carrier ⊆ (U i).domain.carrier := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨u, hu, -⟩ := hg_map i j y
    change (g_map i j y).val ∈ (U i).domain.carrier
    rw [hu]
    exact u.property
  have hg_dis (i : Fin N) (j₁ j₂ : Fin (L i)) (hne : j₁ ≠ j₂) :
      Disjoint (g_map i j₁).image.carrier (g_map i j₂).image.carrier := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy⟩ ⟨z, hz⟩
    obtain ⟨u, hu, huy⟩ := hg_map i j₁ y
    obtain ⟨v, hv, hvz⟩ := hg_map i j₂ z
    have huv : u = v := Subtype.ext (hu.symm.trans (hy.trans (hz.symm.trans hv)))
    subst v
    exact Set.disjoint_left.mp (hd i j₁ j₂ hne) ⟨y.val, y.property, huy⟩ ⟨z.val, z.property, hvz⟩
  have hg_cov (i : Fin N) (x : Fin (U i).arity → RV0U) :
      x ∈ (U i).domain.carrier → ∃ j, x ∈ (g_map i j).image.carrier := by
    intro hx
    let u : (U i).domain := ⟨x, hx⟩
    have hmem : Fin.append u.val (label i u).val ∈ graphSet0 (U i).domain (label i) := ⟨u, rfl⟩
    rw [← hc i] at hmem
    obtain ⟨j, y, hy, he⟩ := Set.mem_iUnion.mp hmem
    refine ⟨j, ⟨y, hy⟩, ?_⟩
    change zeroExtend (emb i j) y ∘ Fin.castAdd 2 = x
    rw [he]
    exact funext (Fin.append_left x (label i u).val)
  let M (i : Fin N) (j : Fin (L i)) : Matrix (Fin ((P i j).m + (P i j).k)) (Fin (K' i j)) ℤ :=
    fun r => Fin.addCases (fun l => (Q i j).basis (.inl l)) (fun l => (Q i j).basis (.inr l)) r
  let q_map (i : Fin N) (j : Fin (L i)) :=
    gammaGroundRVUnitRectangularMonomialMap (Q i j).carrier (M i j)
  have hq_map (i : Fin N) (j : Fin (L i)) (y : (Q i j).carrier) :
      (q_map i j y).val = Fin.append (fun l => monomial y.val ((Q i j).basis (.inl l)))
        (fun l => monomial y.val ((Q i j).basis (.inr l))) := by
    funext r
    refine Fin.addCases (fun l => ?_) (fun l => ?_) r
    · rw [Fin.append_left]
      change monomial y.val (M i j (Fin.castAdd (P i j).k l)) = _
      rw [show M i j (Fin.castAdd (P i j).k l) = (Q i j).basis (.inl l) from Fin.addCases_left l]
    · rw [Fin.append_right]
      change monomial y.val (M i j (Fin.natAdd (P i j).m l)) = _
      rw [show M i j (Fin.natAdd (P i j).m l) = (Q i j).basis (.inr l) from Fin.addCases_right l]
  have hqi (i : Fin N) (j : Fin (L i)) : Function.Injective (q_map i j) := by
    intro y z he
    have hv := congrArg Subtype.val he
    rw [hq_map, hq_map] at hv
    apply Subtype.ext
    funext r
    obtain ⟨b₀, c₀, hbc⟩ := (Q i j).coord r
    rw [hbc y.val y.property, hbc z.val z.property]
    congr 1
    · congr 1
      funext l
      exact (Fin.append_left _ _ l).symm.trans
        ((congrFun hv (Fin.castAdd (P i j).k l)).trans (Fin.append_left _ _ l))
    · congr 1
      funext l
      exact (Fin.append_right _ _ l).symm.trans
        ((congrFun hv (Fin.natAdd (P i j).m l)).trans (Fin.append_right _ _ l))
  have hq_img (i : Fin N) (j : Fin (L i)) :
      (q_map i j).image.carrier =
        {x | (P i j).zPart x ∈ (P i j).Z.carrier ∧
          (fun r => vrv ((P i j).uPart x r)) ∈ (P i j).D} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hm : ((fun l => monomial y.val ((Q i j).basis (.inl l))),
          (fun l => monomial y.val ((Q i j).basis (.inr l)))) ∈ (Q i j).Z.carrier ×ˢ sharp (Q i j).D := by
        rw [← (Q i j).image]
        exact ⟨y.val, y.property, rfl⟩
      change (P i j).zPart (q_map i j y).val ∈ (P i j).Z.carrier ∧
        (fun r => vrv ((P i j).uPart (q_map i j y).val r)) ∈ (P i j).D
      rw [hq_map]
      exact ⟨by simpa [ConePiece.zPart, P, Function.comp_def] using hm.1,
        by simpa [ConePiece.uPart, P, sharp, Function.comp_def] using hm.2⟩
    · rintro ⟨hz, hu⟩
      have hm : ((P i j).zPart x, (P i j).uPart x) ∈ (Q i j).Z.carrier ×ˢ sharp (Q i j).D :=
        ⟨hz, hu⟩
      rw [← (Q i j).image] at hm
      obtain ⟨y, hy, he⟩ := hm
      have hx' : Fin.append (fun l => monomial y ((Q i j).basis (.inl l)))
          (fun l => monomial y ((Q i j).basis (.inr l))) = x := by
        have h₁ : (fun l => monomial y ((Q i j).basis (.inl l))) = (P i j).zPart x :=
          congrArg Prod.fst he
        have h₂ : (fun l => monomial y ((Q i j).basis (.inr l))) = (P i j).uPart x :=
          congrArg Prod.snd he
        exact (congrArg₂ Fin.append h₁ h₂).trans Fin.append_castAdd_natAdd
      exact ⟨⟨y, hy⟩, (hq_map i j ⟨y, hy⟩).trans hx'⟩
  let obj (i : Fin N) (j : Fin (L i)) : RVObjectOver C_base (d i) :=
    (U i).restrict (g_map i j).image (hg_sub i j)
  let g_bij (i : Fin N) (j : Fin (L i)) : GammaGroundBijection (Q i j).carrier (obj i j).domain :=
    ⟨(g_map i j).toImage, (g_map i j).toImage_bijective (hgi i j)⟩
  let q_bij (i : Fin N) (j : Fin (L i)) : GammaGroundBijection (Q i j).carrier (q_map i j).image :=
    ⟨(q_map i j).toImage, (q_map i j).toImage_bijective (hqi i j)⟩
  let chart (i : Fin N) (j : Fin (L i)) : GammaGroundBijection (obj i j).domain (q_map i j).image :=
    (q_bij i j).comp (g_bij i j).symm
  have hlift_iff (i : Fin N) (j : Fin (L i))
      (q' : (rawMixedSpace (M := 𝕌) (d i) (U i).arity).Carrier) :
      q' ∈ (gammaGroundObjectLift (obj i j)).carrier ↔
        q' ∈ (gammaGroundObjectLift (U i)).carrier ∧ q'.2 ∈ (g_map i j).image.carrier := by
    constructor
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨⟨u.val, hg_sub i j u.property⟩, hu, hv⟩, hu ▸ u.property⟩
    · rintro ⟨⟨u, hu, hv⟩, hq'⟩
      have hu' : u.val ∈ (g_map i j).image.carrier := hu.symm ▸ hq'
      exact ⟨⟨u.val, hu'⟩, hu, hv⟩
  let part (i : Fin N) (j : Fin (L i)) :=
    (bij₀ i).inverseImage (gammaGroundObjectLift (obj i j))
  let lift (i : Fin N) (j : Fin (L i)) :
      GammaGroundBijection (part i j) (gammaGroundObjectLift (obj i j)) :=
    (bij₀ i).restrictTarget (gammaGroundObjectLift (obj i j))
      (fun q' hq' => ((hlift_iff i j q').mp hq').1)
  have hpart_iff (i : Fin N) (j : Fin (L i)) (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
      x ∈ (part i j).carrier ↔
        ∃ a : part₀ i, a.val = x ∧ ((bij₀ i).map a).val.2 ∈ (g_map i j).image.carrier := by
    constructor
    · rintro ⟨a, rfl, ha⟩
      exact ⟨a, rfl, ((hlift_iff i j _).mp ha).2⟩
    · rintro ⟨a, rfl, ha⟩
      exact ⟨a, rfl, (hlift_iff i j _).mpr ⟨((bij₀ i).map a).property, ha⟩⟩
  have hpart_sub (i : Fin N) (j : Fin (L i)) : (part i j).carrier ⊆ S.carrier :=
    fun _ hx => hpart₀ i ((bij₀ i).inverseImage_subset _ hx)
  have hlabel_ij (i : Fin N) (j : Fin (L i)) (a : part i j) :
      ∃ u : (obj i j).domain, u.val = ((lift i j).map a).val.2 ∧
        (ρ ⟨a.val, hpart_sub i j a.property⟩).val =
          fun r => ((P i j).coord r ((chart i j).map u).val : RV0U) := by
    let a₀ : part₀ i := ⟨a.val, (bij₀ i).inverseImage_subset _ a.property⟩
    have hu_mem : ((lift i j).map a).val.2 ∈ (g_map i j).image.carrier :=
      ((hlift_iff i j _).mp ((lift i j).map a).property).2
    let u : (obj i j).domain := ⟨((lift i j).map a).val.2, hu_mem⟩
    refine ⟨u, rfl, ?_⟩
    let y : (Q i j).carrier := (g_bij i j).symm.map u
    have hy_g : (g_map i j y).val = u.val :=
      congrArg Subtype.val ((g_bij i j).map.apply_inverse (g_bij i j).bijective u)
    have hchart_val : ((chart i j).map u).val = (q_map i j y).val := rfl
    obtain ⟨u₁, hu₁_eq, hy_ext⟩ := hg_map i j y
    obtain ⟨u₂, hu₂_eq, hlabel₂⟩ := hlabel₀ i a₀
    have hu12 : u₂ = u₁ :=
      Subtype.ext (hu₂_eq.trans (hy_g.symm.trans hu₁_eq))
    have hρ_eq : (ρ ⟨a.val, hpart_sub i j a.property⟩).val = (label i u₁).val := by
      rw [← hu12, hlabel₂]
    rw [hρ_eq, hchart_val, hq_map]
    funext r
    have hr := congrFun hy_ext (Fin.natAdd (U i).arity r)
    rw [Fin.append_right, ← hw' i j r, zeroExtend_apply_emb, ha i j r y.val y.property] at hr
    rw [← hr]
    simp [ConePiece.coord, ConePiece.zPart, ConePiece.uPart, P, Function.comp_def]
  let ι := Σ i : Fin N, Fin (L i)
  let b : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact ⟨{
    K := Fintype.card ι
    piece := fun ν => P (b ν).1 (b ν).2
    Z_nonempty := fun ν => hZne (b ν).1 (b ν).2
    D_spans := fun ν => (Q (b ν).1 (b ν).2).D_spans
    chartSet := fun ν => (q_map (b ν).1 (b ν).2).image
    chartSet_eq := fun ν => hq_img (b ν).1 (b ν).2
    deg := fun ν => d (b ν).1
    obj := fun ν => obj (b ν).1 (b ν).2
    chart := fun ν => chart (b ν).1 (b ν).2
    part := fun ν => part (b ν).1 (b ν).2
    part_subset := fun ν => hpart_sub (b ν).1 (b ν).2
    part_disjoint := fun ν μ hνμ => by
      have hb : b ν ≠ b μ := fun h => hνμ (b.injective h)
      rcases hν : b ν with ⟨i₁, j₁⟩
      rcases hμ : b μ with ⟨i₂, j₂⟩
      rw [hν, hμ] at hb
      dsimp only
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h => hb (by subst h; rfl)
        apply Set.disjoint_left.mpr
        intro x hx₁ hx₂
        obtain ⟨a₁, ha₁, h₁⟩ := (hpart_iff i₁ j₁ x).mp hx₁
        obtain ⟨a₂, ha₂, h₂⟩ := (hpart_iff i₁ j₂ x).mp hx₂
        have ha : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
        subst ha
        exact Set.disjoint_left.mp (hg_dis i₁ j₁ j₂ hj) h₁ h₂
      · apply Set.disjoint_left.mpr
        intro x hx₁ hx₂
        exact Set.disjoint_left.mp (hdis₀ i₁ i₂ hi)
          ((bij₀ i₁).inverseImage_subset _ hx₁) ((bij₀ i₂).inverseImage_subset _ hx₂)
    part_cover := fun x hx => by
      obtain ⟨i, hi⟩ := (hcov₀ x).mp hx
      let a₀ : part₀ i := ⟨x, hi⟩
      obtain ⟨u, hu, -⟩ := ((bij₀ i).map a₀).property
      obtain ⟨j, hj⟩ := hg_cov i u.val u.property
      have hmem : x ∈ (part i j).carrier :=
        (hpart_iff i j x).mpr ⟨a₀, rfl, hu ▸ hj⟩
      obtain ⟨ν, hν⟩ : ∃ ν, b ν = ⟨i, j⟩ := ⟨b.symm ⟨i, j⟩, b.apply_symm_apply _⟩
      exact ⟨ν, by rw [hν]; exact hmem⟩
    lift := fun ν => lift (b ν).1 (b ν).2
    label := fun ν a => hlabel_ij (b ν).1 (b ν).2 a
  }⟩

/-- A presentation computes motivic volumes: for every `T ⊆ RV^2` definable over `𝕊`, the volume
of `{x : g(x) ≠ 0, 0 < v(U(x) − c) < ∞, (rv(g(x)), rv(U(x) − c)) ∈ T}` is
`∑_ν Θ 𝔼_b([{(z, u) ∈ Z_ν × D_ν^♯ : (G_ν(z, u), H_ν(z, u)) ∈ T}])`. -/
theorem ContactPresentation.isConePresentation {q : ℚ} {c : ℂ}
    (PR : ContactPresentation A g f q c) :
    IsConePresentation (contactDomain A g f q c) (contactLabels A g f q c) PR.piece := by
  intro T D hD
  let CS (ν : Fin PR.K) := sortedTransferRVUnitDomainC (PR.chartSet ν)
  let coordS (ν : Fin PR.K) := conePieceCoordMapS (PR.piece ν) (CS ν)
  let V (ν : Fin PR.K) := (coordS ν).preimage T
  let chartS (ν : Fin PR.K) := sortedTransferRVToUnitBijectionC (PR.chart ν)
  let W (ν : Fin PR.K) := (chartS ν).inverseImage (V ν)
  let X (ν : Fin PR.K) : RVObjectOver S_base (PR.deg ν) :=
    (DiamondIntegral.Section5.sortedTransferRVObject definable_S_of_C (PR.obj ν)).restrict
      (W ν) ((chartS ν).inverseImage_subset (V ν))
  have hV_eq (ν : Fin PR.K) :
      (V ν).carrier = {x | (PR.piece ν).zPart x ∈ (PR.piece ν).Z.carrier ∧
        (fun j => vrv ((PR.piece ν).uPart x j)) ∈ (PR.piece ν).D ∧
        (fun j => ((PR.piece ν).coord j x : RV0U)) ∈ T.carrier} := by
    ext x
    constructor
    · rintro ⟨y, rfl, hT⟩
      rw [conePieceCoordMapS_val] at hT
      have hcs : y.val ∈ (PR.chartSet ν).carrier := y.property
      rw [PR.chartSet_eq ν] at hcs
      exact ⟨hcs.1, hcs.2, hT⟩
    · rintro ⟨hz, hu, hT⟩
      have hcs : x ∈ (CS ν).carrier := by
        change x ∈ (PR.chartSet ν).carrier
        rw [PR.chartSet_eq ν]
        exact ⟨hz, hu⟩
      refine ⟨⟨x, hcs⟩, rfl, ?_⟩
      rw [conePieceCoordMapS_val]
      exact hT
  have hW_mem (ν : Fin PR.K) (u : (PR.obj ν).domain) :
      u.val ∈ (W ν).carrier ↔
        (fun j => ((PR.piece ν).coord j ((PR.chart ν).map u).val : RV0U)) ∈ T.carrier := by
    constructor
    · rintro ⟨u', hu', hV⟩
      have hu : u' = ⟨u.val, u.property⟩ := Subtype.ext hu'
      rw [hu] at hV
      change ((PR.chart ν).map u).val ∈ (V ν).carrier at hV
      rw [hV_eq ν] at hV
      exact hV.2.2
    · intro hT
      refine ⟨⟨u.val, u.property⟩, rfl, ?_⟩
      change ((PR.chart ν).map u).val ∈ (V ν).carrier
      rw [hV_eq ν]
      have hcs := (Set.ext_iff.mp (PR.chartSet_eq ν) ((PR.chart ν).map u).val).mp
        ((PR.chart ν).map u).property
      exact ⟨hcs.1, hcs.2, hT⟩
  have hvolume (ν : Fin PR.K) (u : W ν) :
      ((X ν).volume u).val =
        ((PR.obj ν).volume ⟨u.val, (chartS ν).inverseImage_subset (V ν) u.property⟩).val :=
    DiamondIntegral.Section5.sortedTransferRVVolume_value definable_S_of_C (PR.obj ν)
      ⟨u.val, (chartS ν).inverseImage_subset (V ν) u.property⟩
  have hlift (ν : Fin PR.K)
      (q' : (rawMixedSpace (M := 𝕌) (PR.deg ν) (PR.obj ν).arity).Carrier) :
      q' ∈ (liftRV (X ν)).domain.carrier ↔
        q' ∈ (gammaGroundObjectLift (PR.obj ν)).carrier ∧ q'.2 ∈ (W ν).carrier := by
    constructor
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨⟨u.val, (chartS ν).inverseImage_subset (V ν) u.property⟩, hu,
        (hvolume ν u).symm.trans hv⟩, hu ▸ u.property⟩
    · rintro ⟨⟨u, hu, hv⟩, hq'⟩
      have huW : u.val ∈ (W ν).carrier := hu.symm ▸ hq'
      exact ⟨⟨u.val, huW⟩, hu, (hvolume ν ⟨u.val, huW⟩).trans hv⟩
  have hmem (ν : Fin PR.K) (a : PR.part ν) :
      a.val ∈ D.carrier ↔ ((PR.lift ν).map a).val.2 ∈ (W ν).carrier := by
    obtain ⟨u, hu, he⟩ := PR.label ν a
    rw [← hu, hW_mem, ← he, hD]
    constructor
    · rintro ⟨a', ha', hT⟩
      have ha : a' = ⟨a.val, PR.part_subset ν a.property⟩ := Subtype.ext ha'
      rwa [ha] at hT
    · exact fun hT => ⟨⟨a.val, PR.part_subset ν a.property⟩, rfl, hT⟩
  let fLift (ν : Fin PR.K) :=
    DiamondIntegral.Section5.sortedTransferMixedBijection definable_S_of_C (PR.lift ν)
  let piece (ν : Fin PR.K) := (fLift ν).inverseImage (liftRV (X ν)).domain
  have hpiece (ν : Fin PR.K) (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
      x ∈ (piece ν).carrier ↔ x ∈ (PR.part ν).carrier ∧ x ∈ D.carrier := by
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h := ((hlift ν _).mp ha).2
      rw [transferredMixedBijectionC_val (PR.lift ν) a] at h
      exact ⟨a.property, (hmem ν ⟨a.val, a.property⟩).mpr h⟩
    · rintro ⟨hp, hx⟩
      let a : DiamondIntegral.Section5.sortedTransferMixedDomain definable_S_of_C (PR.part ν) :=
        ⟨x, hp⟩
      refine ⟨a, rfl, (hlift ν _).mpr ⟨((fLift ν).map a).property, ?_⟩⟩
      rw [show ((fLift ν).map a).val = _ from transferredMixedBijectionC_val (PR.lift ν) a]
      exact (hmem ν ⟨x, hp⟩).mp hx
  have hdisjoint (ν μ : Fin PR.K) (hne : ν ≠ μ) : Disjoint (piece ν).carrier (piece μ).carrier :=
    Set.disjoint_left.mpr fun x hν hμ =>
      Set.disjoint_left.mp (PR.part_disjoint ν μ hne)
        ((hpiece ν x).mp hν).1 ((hpiece μ x).mp hμ).1
  have hcover (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
      x ∈ D.carrier ↔ ∃ ν, x ∈ (piece ν).carrier := by
    constructor
    · intro hx
      obtain ⟨a, ha, _⟩ := (hD x).mp hx
      obtain ⟨ν, hν⟩ := PR.part_cover x (ha ▸ a.property)
      exact ⟨ν, (hpiece ν x).mpr ⟨hν, hx⟩⟩
    · rintro ⟨ν, hν⟩
      exact ((hpiece ν x).mp hν).2
  have hint : hkIntegral S_context (vfClass (vfSetObject D)) = ∑ ν, rvModPClass (X ν) := by
    change hkIntegral S_context (DiamondIntegral.Section5.nativeVFClass (vfSetObject D)) = _
    rw [DiamondIntegral.Section5.nativeVFClass_finite_partition (vfSetObject D) piece
      hdisjoint hcover, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    let fν := (fLift ν).restrictTarget (liftRV (X ν)).domain
      (fun q' hq' => ((hlift ν q').mp hq').1)
    rw [DiamondIntegral.Section5.nativeVFClass_bijection _ (liftRV (X ν)) fν]
    exact hkIntegral_lift S_context (X ν)
  refine ⟨V, PR.deg, X,
    fun ν => ⟨(chartS ν).restrictTarget (V ν) ((coordS ν).preimage_subset T)⟩, hV_eq, ?_⟩
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, map_sum, map_sum]
  rfl

/-- **Proposition 7.5 (a), for every presentation.** For every presentation as in
`ContactPresentation` and every `m ∈ ℤ⁺`,
`C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)`, where `E_ν(m)` is the class given
by Corollary 4.3 for the function `G_ν^m H_ν`. -/
theorem ContactPresentation.contactFormula {q : ℚ} {c : ℂ}
    (PR : ContactPresentation A g f q c) :
    ContactFormula A g f q c PR.piece :=
  contactFormula_of_cone A g f PR.piece (ContactPresentation.isConePresentation A g f PR)

/-- **Proposition 7.5 (a), existential form** (see also `proposition_7_5_a`, which adds the
positivity of the value functions). Let `q = p/r ∈ ℚ⁺` and `c ∈ ℂ^×`. There are finitely many pieces
`Z_ν × D_ν^♯` as in Lemma 3.3, with functions `G_ν` and `H_ν` representing `rv(g)` and `rv(U − c)`
on `{g ≠ 0, 0 < v(U − c) < ∞}` (a `ContactPresentation`), all independent of `m`, such that for
every `m ∈ ℤ⁺`, `C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)`, where `α_ν`, `e_ν`
are the value functions of `G_ν`, `H_ν` and `E_ν(m)` is the class given by Corollary 4.3 for the
function `G_ν^m H_ν`. -/
theorem contactPresentation_formula (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0) :
    ∃ PR : ContactPresentation A g f q c, ContactFormula A g f q c PR.piece := by
  have _ := hq
  have _ := hc
  obtain ⟨PR⟩ := contactPresentation_nonempty A g f q c
  exact ⟨PR, ContactPresentation.contactFormula A g f PR⟩

end AllExponent.Section7
