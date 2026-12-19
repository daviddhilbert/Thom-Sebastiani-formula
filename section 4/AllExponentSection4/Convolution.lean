import AllExponentSection4.Presentation
import FubiniTheorems.Fubini.NativeVFPullbackValues
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundConstants
import Section4.VFAppend

/-! # Section 4.4: convolutions as volumes (Lemma 4.7)

For `A ⊆ VF^n` and `h₁, h₂ : A → VF` definable over `𝕊₀` with `v(h₁) = v(h₂) = 1` on `A`, and
`B = ∫^ac[A, (rv ∘ h₁, rv ∘ h₂)] ∈ K RV^ac_{(1,1)}[*] / (P − 1)`:

* (a) `Ψ̇(B) = 𝒮_{h₁ + h₂}([A])` (`lemma_4_7_a`);
* (b) `Ψ̈(B) = Vol({x ∈ A : rv(h₁(x)) = −rv(h₂(x))})` (`lemma_4_7_b`).

`pairLeadingTermMap h₁ h₂` is the leading-term map `(rv ∘ h₁, rv ∘ h₂)` with labels in
`1^♯ × 1^♯`, the label space of `RV^ac_{(1,1)}[*]`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section4

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2

variable {n : ℕ} {A : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}

private def vfSumMap : SpecialTransformations.DefinableGeometry.Map
    (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 2) S0_base.real)
    (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S0_base.real) := by
  let P := rawVFSpace (M := 𝕌) 2
  let Q := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : Q.Carrier := fun _ => x 0 + x 1
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFAdd (z 0) (z 1)
  have hF : S0_base.real.DefinableMap LRV F := by
    intro i
    exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfAdd)).comp
      (show S0_base.real.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 0, z 1]) from by
        intro j
        fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change iVFAdd (vfValues (P.decode c) 0) (vfValues (P.decode c) 1) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

/-- The graph of `x ↦ (h₁(x), h₂(x))` is definable over `𝕊₀`. -/
theorem pairMap_graph_definable
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc S0_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 2))
      {z | ∃ a : A, a.val = z.1 ∧ ![(h₁ a).val 0, (h₂ a).val 0] = z.2} := by
  let V := GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap S0_base.real 1 1) (fun _ => Set.mem_univ _)
  apply ((append.comp (h₁.pair h₂)).graph_definable).congr
  intro z
  have he (a : A) : vfAppend (h₁ a).val (h₂ a).val = ![(h₁ a).val 0, (h₂ a).val 0] := by
    funext i
    fin_cases i <;> rfl
  change (∃ a : A, a.val = z.1 ∧ vfAppend (h₁ a).val (h₂ a).val = z.2) ↔ _
  simp only [Set.mem_ofPred_eq, he]

/-- The map `x ↦ (h₁(x), h₂(x)) : A → VF²`. -/
def pairMap (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 2)) where
  toFun a := ⟨![(h₁ a).val 0, (h₂ a).val 0], Set.mem_univ _⟩
  graph_definable := pairMap_graph_definable h₁ h₂

private theorem oneOne_lam : (WeightSeq.oneOne.lam : ℕ) = 1 := by
  have hle : (WeightSeq.oneOne.lam : ℕ) ≤ 1 := Nat.find_min' WeightSeq.oneOne.exists_clearing_pos
    ⟨Nat.one_pos, fun _ => by change (1 : ℚ).den ∣ 1; simp⟩
  exact le_antisymm hle WeightSeq.oneOne.lam.pos

/-- For `v(h₁) = v(h₂) = 1` on `A`, `(rv ∘ h₁, rv ∘ h₂)` takes values in `1^♯ × 1^♯`, the label
space of `RV^ac_{(1,1)}[*]`. -/
theorem pairMap_mem (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hv₁ : ∀ x : A, Values.vfValueHom ((h₁ x).val 0) = Values.vfValueHom tElem)
    (hv₂ : ∀ x : A, Values.vfValueHom ((h₂ x).val 0) = Values.vfValueHom tElem) (x : A) :
    (fun i => Section2.rv 𝕌 ((pairMap h₁ h₂ x).val i)) ∈ (labelSpace WeightSeq.oneOne).carrier := by
  change Values.vfValueHom ((h₁ x).val 0) = (ratVal 1).val ∧
    Values.vfValueHom ((h₂ x).val 0) = (ratVal (1 / ((WeightSeq.oneOne.lam : ℕ) : ℚ))).val
  simpa only [oneOne_lam, Nat.cast_one, div_one, ratVal_one,
    DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val] using And.intro (hv₁ x) (hv₂ x)

/-- The leading-term map `(rv ∘ h₁, rv ∘ h₂)` with labels in `1^♯ × 1^♯`. -/
def pairLeadingTermMap
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hv₁ : ∀ x : A, Values.vfValueHom ((h₁ x).val 0) = Values.vfValueHom tElem)
    (hv₂ : ∀ x : A, Values.vfValueHom ((h₂ x).val 0) = Values.vfValueHom tElem) :
    LeadingTermMap A (labelSpace WeightSeq.oneOne) where
  h := pairMap h₁ h₂
  mem := pairMap_mem h₁ h₂ hv₁ hv₂

/-- The graph of `h₁ + h₂` is definable over `𝕊₀`. -/
theorem sumMap_graph_definable
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc S0_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧ (fun _ : Fin 1 => (h₁ a).val 0 + (h₂ a).val 0) = z.2} := by
  let add := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))
    vfSumMap (fun _ => Set.mem_univ _)
  exact (add.comp (pairMap h₁ h₂)).graph_definable

/-- The map `h₁ + h₂ : A → VF`. -/
def sumMap (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (h₁ a).val 0 + (h₂ a).val 0, Set.mem_univ _⟩
  graph_definable := sumMap_graph_definable h₁ h₂

/-- The antidiagonal locus `{x ∈ A : rv(h₁(x)) = −rv(h₂(x))}` is definable over `𝕊₀`. -/
theorem antidiagonalLocus_definable
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ Section2.rv 𝕌 ((h₁ a).val 0) = rvNeg (Section2.rv 𝕌 ((h₂ a).val 0))} := by
  let P := rawVFSpace (M := 𝕌) 2
  let T : Set P.Carrier := {x | Section2.rv 𝕌 (x 0) = Section2.rv 𝕌 (-x 1)}
  have hT : GammaGroundDefinable ambient.hc S0_base P T := by
    have hneg : S0_base.real.DefinableFun LRV (fun z : Fin 2 → 𝕌 => iVFNeg (z 1)) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfNeg)).comp
        (show S0_base.real.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 1]) from by
          intro i
          fin_cases i
          exact Set.DefinableFun.proj LRV)
    have hrvneg : S0_base.real.DefinableFun LRV (fun z : Fin 2 → 𝕌 => iRv (iVFNeg (z 1))) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
        (show S0_base.real.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![iVFNeg (z 1)]) from by
          intro i
          fin_cases i
          exact hneg)
    have he := (DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient S0_base.real
      (0 : Fin 2)).ofPred_eq hrvneg
    apply GammaGroundDefinable.of_real
    change S0_base.real.Definable LRV (P.preimage T)
    convert (P.definable_domain S0_base.real).inter he using 1
    ext z
    change (∃ hz : z ∈ P.domain, P.decode ⟨z, hz⟩ ∈ T) ↔
      (z ∈ P.domain ∧ iRv (z (0 : Fin 2)) = iRv (iVFNeg (z (1 : Fin 2))))
    have hdecode (hz : z ∈ P.domain) :
        P.decode ⟨z, hz⟩ ∈ T ↔ iRv (z (0 : Fin 2)) = iRv (iVFNeg (z (1 : Fin 2))) := by
      change Section2.rv 𝕌 (P.decode ⟨z, hz⟩ 0) = Section2.rv 𝕌 (-P.decode ⟨z, hz⟩ 1) ↔ _
      rw [Subtype.ext_iff]
      change iRv (vfValues (P.decode ⟨z, hz⟩) 0) = iRv (iVFNeg (vfValues (P.decode ⟨z, hz⟩) 1)) ↔ _
      rw [vfValues_decode ⟨z, hz⟩]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mpr h⟩⟩
  apply ((pairMap h₁ h₂).definable_preimage hT).congr
  intro x
  change (∃ a : A, a.val = x ∧ Section2.rv 𝕌 ((h₁ a).val 0) =
    Section2.rv 𝕌 (-(h₂ a).val 0)) ↔ _
  simp only [Set.mem_ofPred_eq, rvNeg_rv]

/-- The antidiagonal locus `{x ∈ A : rv(h₁(x)) = −rv(h₂(x))}`. -/
def antidiagonalLocus
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ Section2.rv 𝕌 ((h₁ a).val 0) = rvNeg (Section2.rv 𝕌 ((h₂ a).val 0))}
  definable := antidiagonalLocus_definable h₁ h₂

private theorem rv_add_eq_rv_t_iff (x y : VFU)
    (hx : Values.vfValueHom x = Values.vfValueHom tElem)
    (hy : Values.vfValueHom y = Values.vfValueHom tElem) :
    Section2.rv 𝕌 (x + y) = Section2.rv 𝕌 tElem ↔
      Section2.rv 𝕌 x ≠ rvNeg (Section2.rv 𝕌 y) ∧
        rvFibreAdd (Section2.rv 𝕌 x) (Section2.rv 𝕌 y) = Section2.rv 𝕌 tElem := by
  have ht : Values.vfValueHom tElem ≠ 0 := by
    rw [← Values.infinity_eq_zero]
    exact tVal.property
  have hx₀ : x ≠ 0 := by
    intro h
    exact ht (by rw [← hx, h, map_zero])
  have hy₀ : y ≠ 0 := by
    intro h
    exact ht (by rw [← hy, h, map_zero])
  have htRV : Section2.rv 𝕌 0 ≠ Section2.rv 𝕌 tElem := by
    intro h
    exact ht ((congrArg Values.vrv h).symm.trans (map_zero Values.vfValueHom))
  rw [rvFibreAdd_rv x y hx₀ (hx.trans hy.symm)]
  constructor
  · intro h
    have hv : Values.vfValueHom (x + y) = Values.vfValueHom x :=
      (congrArg Values.vrv h).trans hx.symm
    refine ⟨?_, by simpa only [hv, ↓reduceIte] using h⟩
    rw [rvNeg_rv]
    intro he
    have hclose := (CanonicalRV.encoded_eq_iff_close x.property (-y).property
      (fun h => hy₀ (neg_eq_zero.mp (Subtype.ext h)))).mp (congrArg Subtype.val he)
    change ¬ VFValued.predV (-y) (x - (-y)) at hclose
    rw [sub_neg_eq_add, Values.vf_pred_iff_gamma_le,
      SpecialTransformations.Section9.vfValue_neg, hy, hv, hx] at hclose
    exact hclose le_rfl
  · rintro ⟨_, he⟩
    split_ifs at he
    · exact he
    · exact (htRV he).elim

open DiamondIntegral.Section5 in
private theorem transferredMixedBijection_val {a b c d : ℕ}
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

private def presentationObject {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {L : LeadingTermMap A Λ} (P : Presentation L) (ν : Fin P.N) :
    RVObjectOver S0_base (P.deg ν) where
  arity := (P.obj ν).arity
  domain := (P.obj ν).domain
  volume := (P.obj ν).p
  finite y := (P.p_finite ν y.val).subset (fun _ h => congrArg Subtype.val h)
  nonzero := (P.obj ν).nonzero

private def restrictedPresentationObject {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {L : LeadingTermMap A Λ} (P : Presentation L) (ν : Fin P.N)
    (V : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (P.obj ν).arity))
    (hV : V.carrier ⊆ (P.obj ν).domain.carrier) : RVObjectOver S_base (P.deg ν) :=
  (DiamondIntegral.Section5.sortedTransferRVObject definable_S_of_S0 (presentationObject P ν)).restrict V hV

open DiamondIntegral.Section5 in
private theorem restrictedPresentationIntegral {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {L : LeadingTermMap A Λ} (P : Presentation L)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier)
    (V : ∀ ν : Fin P.N, GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (P.obj ν).arity))
    (hV : ∀ ν, (V ν).carrier ⊆ (P.obj ν).domain.carrier)
    (hmem : ∀ ν (x : P.part ν), x.val ∈ D.carrier ↔ ((P.bij ν).map x).val.2 ∈ (V ν).carrier) :
    hkIntegral S_context (vfClass (vfSetObject D)) =
      ∑ ν, rvModPClass (restrictedPresentationObject P ν (V ν) (hV ν)) := by
  let U (ν : Fin P.N) := restrictedPresentationObject P ν (V ν) (hV ν)
  have hvolume (ν : Fin P.N) (u : V ν) :
      ((U ν).volume u).val = ((P.obj ν).p ⟨u.val, hV ν u.property⟩).val :=
    sortedTransferRVVolume_value definable_S_of_S0 (presentationObject P ν) ⟨u.val, hV ν u.property⟩
  have hlift (ν : Fin P.N) (q : (rawMixedSpace (M := 𝕌) (P.deg ν) (P.obj ν).arity).Carrier) :
      q ∈ (liftRV (U ν)).domain.carrier ↔
        q ∈ (labelledLift (P.obj ν)).carrier ∧ q.2 ∈ (V ν).carrier := by
    constructor
    · rintro ⟨u, hu, hp⟩
      have hq : q.2 ∈ (V ν).carrier := hu ▸ u.property
      refine ⟨⟨hV ν hq, ?_⟩, hq⟩
      have he : (⟨q.2, hV ν hq⟩ : (P.obj ν).domain) = ⟨u.val, hV ν u.property⟩ :=
        Subtype.ext hu.symm
      rw [he]
      exact hp.symm.trans (hvolume ν u)
    · rintro ⟨⟨hu, he⟩, hq⟩
      exact ⟨⟨q.2, hq⟩, rfl, (hvolume ν ⟨q.2, hq⟩).trans he.symm⟩
  let f (ν : Fin P.N) := sortedTransferMixedBijection definable_S_of_S0 (P.bij ν)
  let piece (ν : Fin P.N) := (f ν).inverseImage (liftRV (U ν)).domain
  have hpiece (ν : Fin P.N) (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
      x ∈ (piece ν).carrier ↔ x ∈ (P.part ν).carrier ∧ x ∈ D.carrier := by
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h := ((hlift ν _).mp ha).2
      rw [transferredMixedBijection_val (P.bij ν) a] at h
      exact ⟨a.property, (hmem ν ⟨a.val, a.property⟩).mpr h⟩
    · rintro ⟨hx, hxD⟩
      let a : mixedToS (P.part ν) := ⟨x, hx⟩
      refine ⟨a, rfl, (hlift ν _).mpr ⟨((f ν).map a).property, ?_⟩⟩
      rw [show ((f ν).map a).val = _ from transferredMixedBijection_val (P.bij ν) a]
      exact (hmem ν ⟨x, hx⟩).mp hxD
  have hdisjoint (ν μ : Fin P.N) (hne : ν ≠ μ) : Disjoint (piece ν).carrier (piece μ).carrier :=
    Set.disjoint_left.mpr fun x hxν hxμ =>
      Set.disjoint_left.mp (P.disjoint ν μ hne) ((hpiece ν x).mp hxν).1 ((hpiece μ x).mp hxμ).1
  have hcover (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
      x ∈ D.carrier ↔ ∃ ν, x ∈ (piece ν).carrier := by
    constructor
    · intro hx
      have hxA := hD hx
      rw [← P.cover] at hxA
      obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hxA
      exact ⟨ν, (hpiece ν x).mpr ⟨hν, hx⟩⟩
    · rintro ⟨ν, hν⟩
      exact ((hpiece ν x).mp hν).2
  change hkIntegral S_context (nativeVFClass (vfSetObject D)) = _
  rw [nativeVFClass_finite_partition (vfSetObject D) piece hdisjoint hcover, map_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  let fν := (f ν).restrictTarget (liftRV (U ν)).domain (fun q hq => ((hlift ν q).mp hq).1)
  rw [nativeVFClass_bijection _ (liftRV (U ν)) fν]
  exact hkIntegral_lift S_context (U ν)

private theorem mem_antidiagonal_oneOne {k : ℕ} (X : RVACObject WeightSeq.oneOne k)
    (u : X.domain) :
    u.val ∈ (antidiagonal X le_rfl).carrier ↔ ac₁ X u = rvNeg (acStar X u) := by
  have hweight : WeightSeq.oneOne.scaledWeight ⟨1, by decide⟩ = 1 := by
    unfold WeightSeq.scaledWeight
    rw [oneOne_lam]
    decide
  change (∃ hu : u.val ∈ X.domain.carrier,
    ac₁ X ⟨u.val, hu⟩ = rvNeg (acStar X ⟨u.val, hu⟩ ^
      WeightSeq.oneOne.scaledWeight ⟨1, by decide⟩)) ↔ _
  rw [hweight]
  exact ⟨fun ⟨_, h⟩ => by simpa only [pow_one] using h,
    fun h => ⟨u.property, by simpa only [pow_one] using h⟩⟩

private theorem mem_evT_piDot {k : ℕ} (X : RVACObject WeightSeq.oneOne k) (u : X.domain) :
    u.val ∈ (evTObj (piDotObj X)).domain.carrier ↔
      ac₁ X u ≠ rvNeg (acStar X u) ∧ rvFibreAdd (ac₁ X u) (acStar X u) = Section2.rv 𝕌 tElem := by
  change (∃ _ : u.val ∈ (offAntidiagonal X le_rfl).carrier,
    rvFibreAdd (ac₁ X u) (acStar X u) = Section2.rv 𝕌 tElem) ↔ _
  constructor
  · rintro ⟨hu, hsum⟩
    exact ⟨fun h => hu.2 ((mem_antidiagonal_oneOne X u).2 h), hsum⟩
  · rintro ⟨hne, hsum⟩
    exact ⟨⟨u.property, fun h => hne ((mem_antidiagonal_oneOne X u).1 h)⟩, hsum⟩

private theorem presentation_pair_labels
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hv₁ : ∀ x : A, Values.vfValueHom ((h₁ x).val 0) = Values.vfValueHom tElem)
    (hv₂ : ∀ x : A, Values.vfValueHom ((h₂ x).val 0) = Values.vfValueHom tElem)
    (P : Presentation (pairLeadingTermMap h₁ h₂ hv₁ hv₂)) (ν : Fin P.N) (x : P.part ν) :
    ∃ hu : ((P.bij ν).map x).val.2 ∈ (P.obj ν).domain.carrier,
      let u : (P.obj ν).domain := ⟨((P.bij ν).map x).val.2, hu⟩
      let a : A := ⟨x.val, P.part_subset ν x.property⟩
      ac₁ (P.obj ν) u = Section2.rv 𝕌 ((h₁ a).val 0) ∧
      acStar (P.obj ν) u = Section2.rv 𝕌 ((h₂ a).val 0) := by
  obtain ⟨hu, he⟩ := P.label ν x
  exact ⟨hu, congrFun (congrArg Subtype.val he) 0, congrFun (congrArg Subtype.val he) 1⟩

/-- **Lemma 4.7 (a) (convolutions as volumes).** Let `A ⊆ VF^n` and `h₁, h₂ : A → VF` be
definable over `𝕊₀`, with `v(h₁) = v(h₂) = 1` on `A`, and let
`B = ∫^ac[A, (rv ∘ h₁, rv ∘ h₂)] ∈ K RV^ac_{(1,1)}[*] / (P − 1)`. Then `Ψ̇(B) = 𝒮_{h₁ + h₂}([A])`. -/
theorem lemma_4_7_a
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hv₁ : ∀ x : A, Values.vfValueHom ((h₁ x).val 0) = Values.vfValueHom tElem)
    (hv₂ : ∀ x : A, Values.vfValueHom ((h₂ x).val 0) = Values.vfValueHom tElem) :
    psiDot WeightSeq.oneOne le_rfl (intAc (pairLeadingTermMap h₁ h₂ hv₁ hv₂)) =
      milnorOp (mixedToS A) (vfMapToS (sumMap h₁ h₂)) := by
  let L := pairLeadingTermMap h₁ h₂ hv₁ hv₂
  let P := Classical.choice (presentation_exists L)
  let D := milnorSlice (mixedToS A) (vfMapToS (sumMap h₁ h₂))
  let V (ν : Fin P.N) := (evTObj (piDotObj (P.obj ν))).domain
  have hD : D.carrier ⊆ A.carrier := by
    rintro _ ⟨a, rfl, _⟩
    exact a.property
  have hV (ν : Fin P.N) : (V ν).carrier ⊆ (P.obj ν).domain.carrier := fun _ h => h.1.1
  have hmem (ν : Fin P.N) (x : P.part ν) :
      x.val ∈ D.carrier ↔ ((P.bij ν).map x).val.2 ∈ (V ν).carrier := by
    let a : A := ⟨x.val, P.part_subset ν x.property⟩
    obtain ⟨hu, h₀, h₁'⟩ := presentation_pair_labels h₁ h₂ hv₁ hv₂ P ν x
    let u : (P.obj ν).domain := ⟨((P.bij ν).map x).val.2, hu⟩
    change _ ↔ u.val ∈ (evTObj (piDotObj (P.obj ν))).domain.carrier
    rw [mem_evT_piDot (P.obj ν) u, h₀, h₁', ← rv_add_eq_rv_t_iff _ _ (hv₁ a) (hv₂ a)]
    change (∃ b : A, b.val = a.val ∧
      Section2.rv 𝕌 ((h₁ b).val 0 + (h₂ b).val 0) = Section2.rv 𝕌 tElem) ↔ _
    exact ⟨fun ⟨b, hb, h⟩ => (Subtype.ext hb : b = a) ▸ h, fun h => ⟨a, rfl, h⟩⟩
  change psiDot WeightSeq.oneOne le_rfl P.cls = VolObj (vfSetObject D)
  rw [Presentation.cls, map_sum, VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply,
    restrictedPresentationIntegral P D hD V hV hmem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change ThetaEquiv (Eb S_context (evT (piDot WeightSeq.oneOne le_rfl
    (labelledClass (P.obj ν))))) = _
  rw [piDot_oneOne_class, evT_class]
  exact congrArg (fun c => ThetaEquiv c)
    (Eb_depends_only_on_domain S_context (evTObj (piDotObj (P.obj ν)))
      (restrictedPresentationObject P ν (V ν) (hV ν)) (GammaGroundBijection.id (V ν)))

private def evT_piDdot_bijection {k : ℕ} (X : RVACObject WeightSeq.oneOne k) :
    GammaGroundBijection (DiamondIntegral.Section5.sortedTransferRVDomain definable_S_of_S0
      (antidiagonal X le_rfl))
      (evTObj (piDdotObj X)).domain := by
  let U := DiamondIntegral.Section5.sortedTransferRVDomain definable_S_of_S0 (antidiagonal X le_rfl)
  let r : Fin 1 → RV0U := fun _ => Section2.rv 𝕌 tElem
  have hr : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1) {r} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  have hrSharp : r ∈ oneSharp.carrier := by
    change Values.vfValueHom tElem = (ratVal 1).val
    rw [ratVal_one]
    rfl
  let f := gammaGroundRVAppendTargets.comp
    ((GammaGroundMap.id U).toUniv.pair (GammaGroundMap.const U r hr))
  have hf (u : U) : (f u).val = rvAppend u.val r := rfl
  have hinj : Function.Injective f := by
    intro u v he
    have happ := congrArg Subtype.val he
    rw [hf, hf] at happ
    have hpair : (u.val, r) = (v.val, r) := rvAppend_injective happ
    exact Subtype.ext (congrArg Prod.fst hpair)
  let pack := gammaGroundRVPackBijection (antidiagonal X le_rfl) oneSharp
  have hcarrier : f.image.carrier = (evTObj (piDdotObj X)).domain.carrier := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      let p : (antidiagonal X le_rfl).prod oneSharp := ⟨(u.val, r), u.property, hrSharp⟩
      change (pack.map p).val ∈ (evTObj (piDdotObj X)).domain.carrier
      refine ⟨(pack.map p).property, ?_⟩
      change (pack.map.inverse pack.bijective (pack.map p)).val.2 0 = _
      rw [GammaGroundMap.inverse_apply]
    · rintro ⟨hw, hl⟩
      let p := pack.map.inverse pack.bijective ⟨w, hw⟩
      change p.val.2 0 = Section2.rv 𝕌 tElem at hl
      have hp : p.val.2 = r := by
        funext i
        rw [Subsingleton.elim i 0]
        exact hl
      refine ⟨⟨p.val.1, p.property.1⟩, ?_⟩
      change rvAppend p.val.1 r = w
      rw [← hp]
      exact congrArg Subtype.val (pack.map.apply_inverse pack.bijective ⟨w, hw⟩)
  exact (GammaGroundBijection.ofCarrierEq hcarrier).comp ⟨f.toImage, f.toImage_bijective hinj⟩

/-- **Lemma 4.7 (b) (convolutions as volumes).** In the situation of Lemma 4.7,
`Ψ̈(B) = Vol({x ∈ A : rv(h₁(x)) = −rv(h₂(x))})`. -/
theorem lemma_4_7_b
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)))
    (hv₁ : ∀ x : A, Values.vfValueHom ((h₁ x).val 0) = Values.vfValueHom tElem)
    (hv₂ : ∀ x : A, Values.vfValueHom ((h₂ x).val 0) = Values.vfValueHom tElem) :
    psiDdot WeightSeq.oneOne le_rfl (intAc (pairLeadingTermMap h₁ h₂ hv₁ hv₂)) =
      VolObj (vfSetObject (mixedToS (antidiagonalLocus h₁ h₂))) := by
  let L := pairLeadingTermMap h₁ h₂ hv₁ hv₂
  let P := Classical.choice (presentation_exists L)
  let D := mixedToS (antidiagonalLocus h₁ h₂)
  let V (ν : Fin P.N) :=
    DiamondIntegral.Section5.sortedTransferRVDomain definable_S_of_S0 (antidiagonal (P.obj ν) le_rfl)
  have hD : D.carrier ⊆ A.carrier := by
    rintro _ ⟨a, rfl, _⟩
    exact a.property
  have hV (ν : Fin P.N) : (V ν).carrier ⊆ (P.obj ν).domain.carrier :=
    antidiagonal_subset (P.obj ν) le_rfl
  have hmem (ν : Fin P.N) (x : P.part ν) :
      x.val ∈ D.carrier ↔ ((P.bij ν).map x).val.2 ∈ (V ν).carrier := by
    let a : A := ⟨x.val, P.part_subset ν x.property⟩
    obtain ⟨hu, h₀, h₁'⟩ := presentation_pair_labels h₁ h₂ hv₁ hv₂ P ν x
    let u : (P.obj ν).domain := ⟨((P.bij ν).map x).val.2, hu⟩
    change _ ↔ u.val ∈ (antidiagonal (P.obj ν) le_rfl).carrier
    rw [mem_antidiagonal_oneOne (P.obj ν) u, h₀, h₁']
    change (∃ b : A, b.val = a.val ∧ Section2.rv 𝕌 ((h₁ b).val 0) =
      rvNeg (Section2.rv 𝕌 ((h₂ b).val 0))) ↔ _
    constructor
    · rintro ⟨b, hb, h⟩
      rw [show b = a from Subtype.ext hb] at h
      exact h
    · exact fun h => ⟨a, rfl, h⟩
  change psiDdot WeightSeq.oneOne le_rfl P.cls = VolObj (vfSetObject D)
  rw [Presentation.cls, map_sum, VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply,
    restrictedPresentationIntegral P D hD V hV hmem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change ThetaEquiv (Eb S_context (evT (piDdot WeightSeq.oneOne le_rfl
    (labelledClass (P.obj ν))))) = _
  rw [piDdot_oneOne_class, evT_class]
  exact congrArg (fun c => ThetaEquiv c)
    (Eb_depends_only_on_domain S_context (evTObj (piDdotObj (P.obj ν)))
      (restrictedPresentationObject P ν (V ν) (hV ν)) (evT_piDdot_bijection (P.obj ν)).symm)

end AllExponent.Section4
