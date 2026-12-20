import AllExponentSection9.Arrangement
import AllExponentSection4.Independence
import FubiniTheorems.Fubini.NativeVFPullbackValues
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundConstants

/-! # Section 9: the iterated convolutions of the classes `B_i` (Lemma 9.2)

For `M = m_2 < m_3 < … < m_ℓ`, a positive integer `N`, `q = N/M`, `d = gcd(N, M)` and
`3 ≤ i ≤ ℓ`:

* **Lemma 9.2 (a)** (`lemma_9_2_a`): `Ψ_{ϑ^{(i)}}(B_i) = A_i`;
* **Lemma 9.2 (b)** (`lemma_9_2_b`): `Ψ̈_{ϑ^{(i)}}(B_i) = ∑_{c^d = −1} D_q(c)` and
  `Ψ̇_{ϑ^{(i)}}(B_i) = ∑_{c^d = −1} D_q(c) − A_i`.

No hypothesis on the exact fibers, and none on `v(g)`, `v(f)`, is needed.

Proof (the paper's). Let `(U, p, ac₁ ⊕ ac*)` represent `B_i`, from a presentation of `S_i`, with
`ac₁ = rv(g^N)` and `ac* = rv(f^{b'_i})`. The first inductive step of Fichou–Yin, Definition 5.16
(Section 2's `piStepObj`), restricts to the antidiagonal locus `U'` of `ac₁ = −(ac*)^{M/b'_i}`, that
is, `rv(g^N) = −rv(f^M)`, adjoins a free coordinate `y_3` of value `m_3/m_i` as the new first label
and replaces `ac*` by a power. At each following step the current first label is a free coordinate
`y_j`, and the antidiagonal condition fixes it as `y_j = −rv(f^{m_j})`; projecting it away is a
label-preserving bijection. At the last step, for the weight sequence `(1, 1)`, the input is
represented by `(1^♯ × U', p ∘ pr_{U'}, pr_{1^♯} ⊕ φ)` with `φ = (ac*)^{λ_i} = rv(f^{m_i})`. Then
`ev_t Π̇` is in bijection with `{ξ ∈ U' : φ(ξ) ≠ rv(t)}` and `ev_t Π̈` with `U'`; since `𝔼_b` only
depends on underlying sets, `Ψ_{ϑ^{(i)}}(B_i) = Θ 𝔼_b([{ξ ∈ U' : φ(ξ) = rv(t)}])`, the volume of
`{v(f) = 1/m_i, gf ≠ 0, rv(g^N) = −rv(f^M), rv(f^{m_i}) = rv(t)}`, which is `A_i`.
`Ψ̈_{ϑ^{(i)}}(B_i) = Θ 𝔼_b([U'])` is the volume of the antidiagonal locus of `S_i`, the disjoint
union of the sets `Y^γ_q(c)`, `c^d = −1`, with `γ = r/m_i`; by Lemma 7.3 (a) its volume is
`∑_{c^d = −1} D_q(c)`. The last identity follows from `Ψ = Ψ̈ − Ψ̇`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section9

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7 AllExponent.Section8

open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section5
open DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation

private theorem iterated_den_dvd_lam (ϑ : WeightSeq) (i : Fin ϑ.len) :
    (ϑ.weights i).den ∣ (ϑ.lam : ℕ) :=
  (Nat.find_spec ϑ.exists_clearing_pos).2 i

private theorem iterated_lam_eq_lcm (ϑ : WeightSeq) :
    (ϑ.lam : ℕ) = Finset.univ.lcm (fun i : Fin ϑ.len => (ϑ.weights i).den) := by
  let L := Finset.univ.lcm (fun i : Fin ϑ.len => (ϑ.weights i).den)
  have hLpos : 0 < L := by
    refine Nat.pos_of_ne_zero (fun h => ?_)
    have h0 : ∃ i ∈ (Finset.univ : Finset (Fin ϑ.len)), (ϑ.weights i).den = 0 :=
      (Finset.lcm_eq_zero_iff (s := Finset.univ)).mp h
    obtain ⟨i, _, hi⟩ := h0
    exact (ϑ.weights i).den_nz hi
  have hLdvd : ∀ i : Fin ϑ.len, (ϑ.weights i).den ∣ L := fun i =>
    Finset.dvd_lcm (Finset.mem_univ i)
  have h1 : (ϑ.lam : ℕ) ≤ L := Nat.find_min' ϑ.exists_clearing_pos ⟨hLpos, hLdvd⟩
  have h2 : L ∣ (ϑ.lam : ℕ) := Finset.lcm_dvd fun i _ => iterated_den_dvd_lam ϑ i
  exact le_antisymm h1 (Nat.le_of_dvd ϑ.lam.pos h2)

private theorem iterated_lam_dvd_of_forall_den_dvd (ϑ : WeightSeq) {M : ℕ}
    (h : ∀ i : Fin ϑ.len, (ϑ.weights i).den ∣ M) : (ϑ.lam : ℕ) ∣ M := by
  rw [iterated_lam_eq_lcm]
  exact Finset.lcm_dvd fun i _ => h i

private theorem iterated_step_lam_dvd (ϑ : WeightSeq) (h3 : 3 ≤ ϑ.len) :
    ((ϑ.step h3).lam : ℕ) ∣ (ϑ.lam : ℕ) := by
  apply iterated_lam_dvd_of_forall_den_dvd
  intro j
  have hj_lt : j.val < ϑ.len - 1 := j.isLt
  change (if j.val = 0 then ϑ.weights ⟨2, h3⟩ else ϑ.weights ⟨j.val + 1, by omega⟩).den ∣ (ϑ.lam : ℕ)
  split_ifs <;> exact iterated_den_dvd_lam ϑ _

private theorem iterated_scaledWeight_rat (ϑ : WeightSeq) (i : Fin ϑ.len) :
    (ϑ.scaledWeight i : ℚ) = ((ϑ.lam : ℕ) : ℚ) * ϑ.weights i := by
  unfold WeightSeq.scaledWeight
  have hnum_pos : 0 < (ϑ.weights i).num := Rat.num_pos.mpr (ϑ.pos i)
  have hdiv_nonneg : 0 ≤ (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ) := Int.natCast_nonneg _
  have hprod_nonneg : 0 ≤ (ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ) :=
    mul_nonneg hnum_pos.le hdiv_nonneg
  have htoNat : (((ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ)).toNat : ℤ) =
      (ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hprod_nonneg
  have hdvd : (ϑ.weights i).den ∣ (ϑ.lam : ℕ) := iterated_den_dvd_lam ϑ i
  have hden_ne : ((ϑ.weights i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ϑ.weights i).den_nz
  calc ((((ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ)).toNat : ℕ) : ℚ)
      = ((((ϑ.weights i).num * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℤ)).toNat : ℤ) : ℚ) := by
          norm_cast
    _ = ((ϑ.weights i).num : ℚ) * (((ϑ.lam : ℕ) / (ϑ.weights i).den : ℕ) : ℚ) := by
          rw [htoNat]; push_cast; rfl
    _ = ((ϑ.weights i).num : ℚ) * (((ϑ.lam : ℕ) : ℚ) / ((ϑ.weights i).den : ℚ)) := by
          rw [Nat.cast_div hdvd hden_ne]
    _ = ((ϑ.lam : ℕ) : ℚ) * (((ϑ.weights i).num : ℚ) / ((ϑ.weights i).den : ℚ)) := by ring
    _ = ((ϑ.lam : ℕ) : ℚ) * ϑ.weights i := by rw [Rat.num_div_den]
private theorem rvOne_definableFun (S : Set 𝕌) {ι : Type} [Finite ι] :
    S.DefinableFun LRV (fun _ : ι → 𝕌 => (iRVOne : 𝕌)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvOne)).comp
    (show S.DefinableMap LRV (fun _ : ι → 𝕌 => Fin.elim0) from fun j => j.elim0)

private theorem rvMul_definableFun {S : Set 𝕌} {ι : Type} [Finite ι] {f g : (ι → 𝕌) → 𝕌}
    (hf : S.DefinableFun LRV f) (hg : S.DefinableFun LRV g) :
    S.DefinableFun LRV (fun z => iRVMul (f z) (g z)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMul)).comp
    (show S.DefinableMap LRV (fun z => ![f z, g z]) from fun i => by
      fin_cases i
      · exact hf
      · exact hg)
private def rvPowCode : ℕ → 𝕌 → 𝕌
  | 0, _ => iRVOne
  | m + 1, x => iRVMul (rvPowCode m x) x

private theorem rvPowCode_eq (m : ℕ) (u : RV0U) : rvPowCode m u.val = (u ^ m).val := by
  induction m with
  | zero =>
    rw [pow_zero, RVOperations.one_val]
    rfl
  | succ m ih =>
    rw [pow_succ, RVOperations.mul_val, rvPowCode, ih]

private theorem rvPowCode_definableFun {S : Set 𝕌} {ι : Type} [Finite ι] (m : ℕ)
    {f : (ι → 𝕌) → 𝕌} (hf : S.DefinableFun LRV f) :
    S.DefinableFun LRV (fun z => rvPowCode m (f z)) := by
  induction m with
  | zero => exact rvOne_definableFun S
  | succ m ih => exact rvMul_definableFun ih hf

private def iteratedTransferRVMap {n m : ℕ}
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

private theorem iterated_rv_t_definable :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => Section2.rv 𝕌 tElem} := by
  rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
  exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
    (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)

open DiamondIntegral.Section8.GammaCells in
private theorem iterated_ratVal_pow (q : ℚ) (k : ℕ) :
    ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem iterated_value_pow_iff (x : VFU) (hx : x ≠ 0) (k : ℕ) (hk : 0 < k) (q : ℚ) :
    Values.vfValueHom (x ^ k) = (ratVal ((k : ℚ) * q)).val ↔
      Values.vfValueHom x = (ratVal q).val := by
  let γ : GammaU := ⟨Values.vfValueHom x, by
    change Values.vrv (CanonicalRV.encodedRv x) ≠ Values.infinity
    exact fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp h))⟩
  have hpow (j : ℕ) : Values.vfValueHom (x ^ j) = (γ ^ j).val := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, map_one]
      exact (Values.gamma_val_one (M := 𝕌)).symm
    | succ j ih =>
      rw [pow_succ, pow_succ, map_mul, ih]
      exact (Values.gamma_val_mul (γ ^ j) γ).symm
  rw [hpow, ← iterated_ratVal_pow]
  constructor
  · intro h
    exact congrArg Subtype.val ((pow_left_strictMono (M := GammaU) hk.ne').injective (Subtype.ext h))
  · intro h
    exact congrArg (fun z : GammaU => (z ^ k).val) (show γ = ratVal q from Subtype.ext h)

private theorem iterated_rvNeg_value (u : RV0U) : Values.vrv (rvNeg u) = Values.vrv u := by
  obtain ⟨x, rfl⟩ := CanonicalRV.encodedRv_surjective u
  change Values.vrv (rvNeg (Section2.rv 𝕌 x)) = Values.vfValueHom x
  rw [rvNeg_rv]
  exact SpecialTransformations.Section9.vfValue_neg x

section PresentationRestriction

variable {n : ℕ} {E : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}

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
    {L : LeadingTermMap E Λ} (P : Presentation L) (ν : Fin P.N) :
    RVObjectOver S0_base (P.deg ν) where
  arity := (P.obj ν).arity
  domain := (P.obj ν).domain
  volume := (P.obj ν).p
  finite y := (P.p_finite ν y.val).subset (fun _ h => congrArg Subtype.val h)
  nonzero := (P.obj ν).nonzero

private def restrictedPresentationObject {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {L : LeadingTermMap E Λ} (P : Presentation L) (ν : Fin P.N)
    (V : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (P.obj ν).arity))
    (hV : V.carrier ⊆ (P.obj ν).domain.carrier) : RVObjectOver S_base (P.deg ν) :=
  (DiamondIntegral.Section5.sortedTransferRVObject definable_S_of_S0 (presentationObject P ν)).restrict V hV

open DiamondIntegral.Section5 in
private theorem restrictedPresentationIntegral {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)}
    {L : LeadingTermMap E Λ} (P : Presentation L)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ E.carrier)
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

end PresentationRestriction

/-- An angular object with a free first coordinate and a second label pulled back from `D`. -/
private structure FreeFirst {ϑ : WeightSeq} {k d : ℕ} (X : RVACObject ϑ k)
    (D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)) where
  bij : GammaGroundBijection X.domain ((ratSharp ϑ.w1).prod D)
  label : D → RV0U
  map_first : ∀ x : X.domain, (bij.map x).val.1 0 = ac₁ X x
  map_second : ∀ x : X.domain,
    label ⟨(bij.map x).val.2, (bij.map x).property.2⟩ = acStar X x

private theorem FreeFirst.label_value {ϑ : WeightSeq} {k d : ℕ} {X : RVACObject ϑ k}
    {D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)}
    (F : FreeFirst X D) (u : D) :
    Values.vrv (F.label u) = (ratVal (1 / ((ϑ.lam : ℕ) : ℚ))).val := by
  obtain ⟨z, hz⟩ := Values.vrv_surjective (ratVal ϑ.w1).val
  let w : (ratSharp ϑ.w1).prod D := ⟨(fun _ => z, u.val), hz, u.property⟩
  obtain ⟨x, hx⟩ := F.bij.bijective.2 w
  have hs := F.map_second x
  rw [hx] at hs
  exact (congrArg Values.vrv hs).trans (X.label x).property.2

private def FreeFirst.antidiagonalBijection {ϑ : WeightSeq} {k d : ℕ} {X : RVACObject ϑ k}
    {D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)}
    (F : FreeFirst X D) (h2 : 2 ≤ ϑ.len) : GammaGroundBijection (antidiagonal X h2) D := by
  let R := ratSharp ϑ.w1
  let j : Fin ϑ.len := ⟨1, by omega⟩
  let p := (GammaGroundMap.prodSnd R D).comp F.bij.map
  refine ⟨p.restrict (antidiagonal_subset X h2), ?_, ?_⟩
  · intro a b hab
    let x : X.domain := ⟨a.val, a.property.1⟩
    let y : X.domain := ⟨b.val, b.property.1⟩
    have hp : p x = p y := hab
    have hs (u : X.domain) : F.label (p u) = acStar X u := F.map_second u
    have ha : ac₁ X x = rvNeg (acStar X x ^ ϑ.scaledWeight j) := a.property.2
    have hb : ac₁ X y = rvNeg (acStar X y ^ ϑ.scaledWeight j) := b.property.2
    have hf : (F.bij.map x).val.1 0 = (F.bij.map y).val.1 0 := by
      rw [F.map_first, F.map_first, ha, hb, ← hs x, ← hs y, hp]
    have hxy : x = y := F.bij.bijective.1 (Subtype.ext (Prod.ext
      (funext fun i => (Subsingleton.elim i 0).symm ▸ hf)
      (congrArg (fun u : D => u.val) hp)))
    exact Subtype.ext (congrArg (fun u : X.domain => u.val) hxy)
  · intro u
    let z := rvNeg (F.label u ^ ϑ.scaledWeight j)
    have hw : ϑ.weights j = ϑ.w1 := (ϑ.first_eq_second h2).symm
    have hz : Values.vrv z = (ratVal ϑ.w1).val := by
      change Values.vrv (rvNeg (F.label u ^ ϑ.scaledWeight j)) = _
      rw [iterated_rvNeg_value]
      have hpow : Values.vrv (F.label u ^ ϑ.scaledWeight j) =
          Values.vrv (F.label u) ^ ϑ.scaledWeight j := RVOperations.vrvHom.map_pow _ _
      rw [hpow, F.label_value]
      change Values.gammaValHom (ratVal (1 / ((ϑ.lam : ℕ) : ℚ))) ^ ϑ.scaledWeight j =
        Values.gammaValHom (ratVal ϑ.w1)
      rw [← map_pow, iterated_ratVal_pow, iterated_scaledWeight_rat, hw]
      have hne : ((ϑ.lam : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ϑ.lam.ne_zero
      congr 2
      field_simp [hne]
    let w : R.prod D := ⟨(fun _ => z, u.val), hz, u.property⟩
    obtain ⟨x, hx⟩ := F.bij.bijective.2 w
    have hs := F.map_second x
    have hf := F.map_first x
    rw [hx] at hs hf
    have hanti : x.val ∈ (antidiagonal X h2).carrier := by
      refine ⟨x.property, ?_⟩
      rw [← hf, ← hs]
    refine ⟨⟨x.val, hanti⟩, ?_⟩
    change p x = u
    exact Subtype.ext (congrArg (fun v : R.prod D => v.val.2) hx)

private def iterated_piStepFreeFirst {ϑ : WeightSeq} {k : ℕ} (h3 : 3 ≤ ϑ.len)
    (X : RVACObject ϑ k) : FreeFirst (piStepObj h3 X) (antidiagonal X (by omega)) := by
  let R := ratSharp (ϑ.weights ⟨2, h3⟩)
  let U := antidiagonal X (by omega)
  let p := gammaGroundRVUnpack R U
  let q := (ϑ.lam : ℕ) / ((ϑ.step h3).lam : ℕ)
  refine ⟨(gammaGroundRVPackBijection R U).symm,
    fun u => acStar X ⟨u.val, u.property.1⟩ ^ q, ?_, ?_⟩
  · intro w
    change (p w).val.1 0 = (![(p w).val.1 0,
      acStar X ⟨(p w).val.2, (p w).property.2.1⟩ ^ q] : Fin 2 → RV0U) 0
    simp only [Matrix.cons_val_zero]
  · intro w
    change acStar X ⟨(p w).val.2, (p w).property.2.1⟩ ^ q =
      (![(p w).val.1 0, acStar X ⟨(p w).val.2, (p w).property.2.1⟩ ^ q] : Fin 2 → RV0U) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

private def FreeFirst.step {ϑ : WeightSeq} {k d : ℕ} {X : RVACObject ϑ k}
    {D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)}
    (F : FreeFirst X D) (h3 : 3 ≤ ϑ.len) : FreeFirst (piStepObj h3 X) D := by
  let R := ratSharp (ϑ.step h3).w1
  let E := iterated_piStepFreeFirst h3 X
  let G := F.antidiagonalBijection (by omega)
  let q := (ϑ.lam : ℕ) / ((ϑ.step h3).lam : ℕ)
  refine ⟨((GammaGroundBijection.id R).prodMap G).comp E.bij,
    fun u => F.label u ^ q, ?_, ?_⟩
  · exact E.map_first
  · intro w
    let u : antidiagonal X (by omega) := ⟨(E.bij.map w).val.2, (E.bij.map w).property.2⟩
    change F.label (G.map u) ^ q = acStar (piStepObj h3 X) w
    rw [← E.map_second w]
    change F.label (G.map u) ^ q = acStar X ⟨u.val, u.property.1⟩ ^ q
    rw [← F.map_second ⟨u.val, u.property.1⟩]
    rfl

-- Base case of the free first label calculation.

private theorem iterated_rvt_value : Values.vrv (Section2.rv 𝕌 tElem) = (ratVal 1).val := by
  change Values.vfValueHom tElem = (ratVal 1).val
  rw [ratVal_one]
  rfl

private theorem iterated_one_value_ne_zero : (ratVal 1).val ≠ 0 := by
  rw [← Values.infinity_eq_zero]
  exact (ratVal 1).property

private theorem iterated_vf_one_ne_zero {x : VFU}
    (hx : Values.vfValueHom x = (ratVal 1).val) : x ≠ 0 := by
  intro h
  rw [h, map_zero] at hx
  exact iterated_one_value_ne_zero hx.symm

private theorem iterated_oneOne_lam : (WeightSeq.oneOne.lam : ℕ) = 1 := by
  have h1 : (WeightSeq.oneOne.lam : ℕ) ≤ 1 := Nat.find_min' WeightSeq.oneOne.exists_clearing_pos
    ⟨Nat.one_pos, fun _ => by change (1 : ℚ).den ∣ 1; simp⟩
  have h2 : 1 ≤ (WeightSeq.oneOne.lam : ℕ) := WeightSeq.oneOne.lam.pos
  omega

private theorem iterated_oneOne_weight : WeightSeq.oneOne.scaledWeight ⟨1, by decide⟩ = 1 := by
  unfold WeightSeq.scaledWeight
  rw [iterated_oneOne_lam]
  decide

private theorem iterated_add_fibre_unique {u v : RV0U}
    (hu : Values.vrv u = (ratVal 1).val) (hv : Values.vrv v = (ratVal 1).val)
    (h : rvFibreAdd u v = Section2.rv 𝕌 tElem) :
    v ≠ Section2.rv 𝕌 tElem ∧ u = rvFibreAdd (Section2.rv 𝕌 tElem) (rvNeg v) := by
  obtain ⟨x, rfl⟩ := CanonicalRV.encodedRv_surjective u
  obtain ⟨y, rfl⟩ := CanonicalRV.encodedRv_surjective v
  change Values.vfValueHom x = (ratVal 1).val at hu
  change Values.vfValueHom y = (ratVal 1).val at hv
  change rvFibreAdd (Section2.rv 𝕌 x) (Section2.rv 𝕌 y) = _ at h
  rw [rvFibreAdd_rv x y (iterated_vf_one_ne_zero hu) (hu.trans hv.symm)] at h
  split_ifs at h with hs
  · have hval : Values.vfValueHom (x + y) = (ratVal 1).val := hs.trans hu
    constructor
    · intro he
      have hc := (CanonicalRV.encoded_eq_iff_close (x + y).property y.property
        (fun e => iterated_vf_one_ne_zero hv (Subtype.ext e))).mp
          (congrArg Subtype.val (h.trans he.symm))
      change ¬ VFValued.predV y (x + y - y) at hc
      rw [add_sub_cancel_right, Values.vf_pred_iff_gamma_le, hv, hu] at hc
      exact hc le_rfl
    · change Section2.rv 𝕌 x =
        rvFibreAdd (Section2.rv 𝕌 tElem) (rvNeg (Section2.rv 𝕌 y))
      rw [← h, rvNeg_rv, rvFibreAdd_rv (x + y) (-y) (iterated_vf_one_ne_zero hval)
        (by rw [SpecialTransformations.Section9.vfValue_neg, hv, hval]),
        ← sub_eq_add_neg, add_sub_cancel_right]
      simp only [hs, ↓reduceIte]
  · have he := congrArg Values.vrv h
    change Values.vfValueHom (0 : VFU) = Values.vrv (Section2.rv 𝕌 tElem) at he
    rw [map_zero, iterated_rvt_value] at he
    exact (iterated_one_value_ne_zero he.symm).elim

private theorem iterated_add_fibre_exists {v : RV0U}
    (hv : Values.vrv v = (ratVal 1).val) (hne : v ≠ Section2.rv 𝕌 tElem) :
    ∃ u : RV0U, Values.vrv u = (ratVal 1).val ∧ u ≠ rvNeg v ∧
      rvFibreAdd u v = Section2.rv 𝕌 tElem := by
  obtain ⟨y, rfl⟩ := CanonicalRV.encodedRv_surjective v
  change Values.vfValueHom y = (ratVal 1).val at hv
  have ht : Values.vfValueHom tElem = (ratVal 1).val := iterated_rvt_value
  have hy : y ≠ 0 := iterated_vf_one_ne_zero hv
  let x := tElem - y
  have hx : Values.vfValueHom x = (ratVal 1).val := by
    have hle := SpecialTransformations.Section9.vfValue_min_le_sub tElem y
    rw [ht, hv, min_self] at hle
    by_contra hneq
    have hc : ¬ VFValued.predV y (tElem - y) := by
      rw [Values.vf_pred_iff_gamma_le, hv]
      exact not_le_of_gt (lt_of_le_of_ne hle (Ne.symm hneq))
    exact hne (Subtype.ext ((CanonicalRV.encoded_eq_iff_close tElem.property y.property
      (fun e => hy (Subtype.ext e))).mpr hc)).symm
  have hsum : x + y = tElem := sub_add_cancel _ _
  refine ⟨Section2.rv 𝕌 x, hx, ?_, ?_⟩
  · change Section2.rv 𝕌 x ≠ rvNeg (Section2.rv 𝕌 y)
    rw [rvNeg_rv]
    intro he
    have hc := (CanonicalRV.encoded_eq_iff_close x.property (-y).property
      (fun e => hy (neg_eq_zero.mp (Subtype.ext e)))).mp (congrArg Subtype.val he)
    change ¬ VFValued.predV (-y) (x - (-y)) at hc
    rw [sub_neg_eq_add, hsum, Values.vf_pred_iff_gamma_le,
      SpecialTransformations.Section9.vfValue_neg, ht, hv] at hc
    exact hc le_rfl
  · change rvFibreAdd (Section2.rv 𝕌 x) (Section2.rv 𝕌 y) = _
    rw [rvFibreAdd_rv x y (iterated_vf_one_ne_zero hx) (hx.trans hv.symm)]
    simp only [hsum, ht, hx, ↓reduceIte]

open DiamondIntegral.Section5 in
private def freeFirst_ddot_bijection {k d : ℕ} {X : RVACObject WeightSeq.oneOne k}
    {D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)} (F : FreeFirst X D) :
    GammaGroundBijection (evTObj (piDdotObj X)).domain
      (sortedTransferRVDomain definable_S_of_S0 D) := by
  let U := antidiagonal X le_rfl
  let W := (evTObj (piDdotObj X)).domain
  let B := gammaGroundRVProductDomain U oneSharp
  let C := sortedTransferRVDomain definable_S_of_S0 U
  let unpack := gammaGroundRVUnpack U oneSharp
  let toPacked (w : W) : B := ⟨w.val, w.property.1⟩
  let p : GammaGroundMap W C :=
    (iteratedTransferRVMap ((GammaGroundMap.prodFst U oneSharp).comp unpack)).restrict
      (A' := W) (fun _ h => h.1)
  refine (sortedTransferRVBijection definable_S_of_S0 (F.antidiagonalBijection le_rfl)).comp
    ⟨p, ?_⟩
  constructor
  · intro w w' hw
    have hinj : Function.Injective unpack := (gammaGroundRVPackBijection U oneSharp).symm.bijective.injective
    apply Subtype.ext
    change (toPacked w).val = (toPacked w').val
    apply congrArg (fun z : B => z.val)
    apply hinj
    apply Subtype.ext
    apply Prod.ext (congrArg (fun z : C => z.val) hw)
    funext j
    rw [Subsingleton.elim j 0]
    exact w.property.2.trans w'.property.2.symm
  · intro u
    let r : oneSharp := ⟨fun _ => Section2.rv 𝕌 tElem, iterated_rvt_value⟩
    let w := gammaGroundRVPackPair U oneSharp ⟨u.val, u.property⟩ r
    have hw : w.val ∈ W.carrier := by
      refine ⟨w.property, ?_⟩
      change (gammaGroundRVUnpack U oneSharp w).val.2 0 = _
      rw [gammaGroundRVUnpack_pair]
    refine ⟨⟨w.val, hw⟩, Subtype.ext ?_⟩
    change (gammaGroundRVUnpack U oneSharp w).val.1 = u.val
    rw [gammaGroundRVUnpack_pair]

open DiamondIntegral.Section5 in
private def freeFirst_dot_bijection {k d : ℕ} {X : RVACObject WeightSeq.oneOne k}
    {D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)} (F : FreeFirst X D)
    (V : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) d))
    (hV : V.carrier = {u | ∃ hu : u ∈ D.carrier,
      F.label ⟨u, hu⟩ ^ (WeightSeq.oneOne.lam : ℕ) ≠ Section2.rv 𝕌 tElem}) :
    GammaGroundBijection (evTObj (piDotObj X)).domain V := by
  let R := ratSharp WeightSeq.oneOne.w1
  let W := (evTObj (piDotObj X)).domain
  let get (u : X.domain) : D := ⟨(F.bij.map u).val.2, (F.bij.map u).property.2⟩
  let incl (w : W) : X.domain := ⟨w.val, w.property.1.1⟩
  have hstar (u : X.domain) : F.label (get u) = acStar X u := F.map_second u
  have hmem (u : X.domain) : u.val ∈ W.carrier ↔
      ac₁ X u ≠ rvNeg (acStar X u) ∧ rvFibreAdd (ac₁ X u) (acStar X u) = Section2.rv 𝕌 tElem := by
    have hanti : u.val ∈ (antidiagonal X le_rfl).carrier ↔ ac₁ X u = rvNeg (acStar X u) := by
      change (∃ hu : u.val ∈ X.domain.carrier,
        ac₁ X ⟨u.val, hu⟩ = rvNeg (acStar X ⟨u.val, hu⟩ ^ _)) ↔ _
      rw [iterated_oneOne_weight]
      exact ⟨fun ⟨_, h⟩ => by simpa only [pow_one] using h,
        fun h => ⟨u.property, by simpa only [pow_one] using h⟩⟩
    change (∃ _ : u.val ∈ (offAntidiagonal X le_rfl).carrier,
      rvFibreAdd (ac₁ X u) (acStar X u) = Section2.rv 𝕌 tElem) ↔ _
    exact ⟨fun ⟨hu, hs⟩ => ⟨fun h => hu.2 (hanti.mpr h), hs⟩,
      fun ⟨hne, hs⟩ => ⟨⟨u.property, fun h => hne (hanti.mp h)⟩, hs⟩⟩
  have hstarValue (u : X.domain) : Values.vrv (F.label (get u)) = (ratVal 1).val := by
    rw [hstar]
    have h := (X.label u).property.2
    rwa [iterated_oneOne_lam, Nat.cast_one, div_one] at h
  have hqual (w : W) : F.label (get (incl w)) ≠ Section2.rv 𝕌 tElem ∧
      ac₁ X (incl w) = rvFibreAdd (Section2.rv 𝕌 tElem) (rvNeg (F.label (get (incl w)))) := by
    have hv := hstarValue (incl w)
    rw [hstar] at hv ⊢
    exact iterated_add_fibre_unique (X.label (incl w)).property.1 hv ((hmem (incl w)).mp w.property).2
  let p₀ := (iteratedTransferRVMap ((GammaGroundMap.prodSnd R D).comp F.bij.map)).restrict
      (A' := W) (fun _ h => h.1.1)
  let p : GammaGroundMap W V := p₀.corestrict (fun w => by
    change (get (incl w)).val ∈ V.carrier
    rw [hV]
    exact ⟨(get (incl w)).property, by simpa only [iterated_oneOne_lam, pow_one] using (hqual w).1⟩)
  refine ⟨p, ?_⟩
  constructor
  · intro w w' hw
    have hξ : get (incl w) = get (incl w') := Subtype.ext (congrArg (fun v : V => v.val) hw)
    have hp : F.bij.map (incl w) = F.bij.map (incl w') := by
      apply Subtype.ext
      apply Prod.ext _ (congrArg (fun v : D => v.val) hξ)
      funext j
      rw [Subsingleton.elim j 0, F.map_first, F.map_first, (hqual w).2, (hqual w').2, hξ]
    exact Subtype.ext (congrArg (fun u : X.domain => u.val) (F.bij.bijective.injective hp))
  · intro v
    obtain ⟨hD, hne⟩ := Eq.mp (congrArg (fun S : Set _ => v.val ∈ S) hV) v.property
    let ξ : D := ⟨v.val, hD⟩
    let pair (a : RV0U) (ha : Values.vrv a = (ratVal 1).val) : R.prod D :=
      ⟨(fun _ => a, ξ.val), ha, ξ.property⟩
    let pre (a : RV0U) (ha : Values.vrv a = (ratVal 1).val) : X.domain :=
      F.bij.map.inverse F.bij.bijective (pair a ha)
    have hover (a : RV0U) (ha : Values.vrv a = (ratVal 1).val) :
        F.bij.map (pre a ha) = pair a ha := GammaGroundMap.apply_inverse _ _ _
    have hget (a : RV0U) (ha : Values.vrv a = (ratVal 1).val) : get (pre a ha) = ξ :=
      Subtype.ext (congrArg (fun z : R.prod D => z.val.2) (hover a ha))
    have hval := F.label_value ξ
    rw [iterated_oneOne_lam, Nat.cast_one, div_one] at hval
    obtain ⟨a, ha, hanti, hsum⟩ := iterated_add_fibre_exists hval (by simpa only [iterated_oneOne_lam, pow_one] using hne)
    let u := pre a ha
    have h₁ : ac₁ X u = a := (F.map_first u).symm.trans
      (congrArg (fun z : R.prod D => z.val.1 0) (hover a ha))
    have h₂ : acStar X u = F.label ξ := (hstar u).symm.trans (congrArg F.label (hget a ha))
    have hu : u.val ∈ W.carrier := (hmem u).2 (by rw [h₁, h₂]; exact ⟨hanti, hsum⟩)
    refine ⟨⟨u.val, hu⟩, Subtype.ext ?_⟩
    change (get u).val = v.val
    exact congrArg (fun z : D => z.val) (hget a ha)

open DiamondIntegral.Section5 in
private theorem iterated_freeFirst_values :
    ∀ (s : ℕ) (ϑ : WeightSeq) (hlen : ϑ.len = s + 2) {k d a b : ℕ}
      (X : RVACObject ϑ k) {D : GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) d)}
      (F : FreeFirst X D) (V : RVObjectOver S_base a) (U : RVObjectOver S_base b)
      (_eV : GammaGroundBijection (sortedTransferRVDomain definable_S_of_S0 D) V.domain)
      (W : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) d))
      (_eU : GammaGroundBijection W U.domain)
      (_hW : W.carrier = {u | ∃ hu : u ∈ D.carrier,
        F.label ⟨u, hu⟩ ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem}),
      psiDdot ϑ (by omega) (labelledClass X) = ThetaEquiv (Eb S_context (rvModPClass V)) ∧
      psiDot ϑ (by omega) (labelledClass X) = ThetaEquiv (Eb S_context (rvModPClass U))
  | 0, ϑ, hlen, _, _, _, _, X, _, F, V, U, eV, W, eU, hW => by
      obtain rfl : ϑ = WeightSeq.oneOne := WeightSeq.eq_oneOne_of_len_two ϑ hlen
      change Vol_t (piDdot WeightSeq.oneOne le_rfl (labelledClass X)) = _ ∧
        Vol_t (piDot WeightSeq.oneOne le_rfl (labelledClass X)) = _
      rw [piDdot_oneOne_class, piDot_oneOne_class]
      change ThetaEquiv (Eb S_context (evT (labelledClass (piDdotObj X)))) = _ ∧
        ThetaEquiv (Eb S_context (evT (labelledClass (piDotObj X)))) = _
      rw [evT_class, evT_class]
      exact ⟨congrArg (fun c => ThetaEquiv c)
        (Eb_depends_only_on_domain S_context _ _ (eV.comp (freeFirst_ddot_bijection F))),
        congrArg (fun c => ThetaEquiv c)
          (Eb_depends_only_on_domain S_context _ _ (eU.comp (freeFirst_dot_bijection F W hW)))⟩
  | s + 1, ϑ, hlen, _, _, _, _, X, D, F, V, U, eV, W, eU, hW => by
      have h3 : 3 ≤ ϑ.len := by omega
      have hstep : (ϑ.step h3).len = s + 2 := by
        show ϑ.len - 1 = s + 2
        omega
      change Vol_t (piDdot ϑ (by omega) (labelledClass X)) = _ ∧
        Vol_t (piDot ϑ (by omega) (labelledClass X)) = _
      rw [piDdot_step_class ϑ h3 X, piDot_step_class ϑ h3 X]
      refine iterated_freeFirst_values s (ϑ.step h3) hstep (piStepObj h3 X) (F.step h3) V U eV W eU ?_
      rw [hW]
      ext u
      change (∃ hu : u ∈ D.carrier, F.label ⟨u, hu⟩ ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem) ↔
        (∃ hu : u ∈ D.carrier,
          (F.label ⟨u, hu⟩ ^ ((ϑ.lam : ℕ) / ((ϑ.step h3).lam : ℕ))) ^
            ((ϑ.step h3).lam : ℕ) ≠ Section2.rv 𝕌 tElem)
      simp only [← pow_mul, Nat.div_mul_cancel (iterated_step_lam_dvd ϑ h3)]

open DiamondIntegral.Section5 in
/-- After the first convolution step, evaluation at `rv(t)` gives the antidiagonal and its part
where the final power of the label differs from `rv(t)`, respectively. -/
private theorem iterated_antidiagonal_values {ϑ : WeightSeq} {k a b : ℕ} (h3 : 3 ≤ ϑ.len)
    (X : RVACObject ϑ k) (V : RVObjectOver S_base a) (U : RVObjectOver S_base b)
    (eV : GammaGroundBijection (sortedTransferRVDomain definable_S_of_S0
      (antidiagonal X (by omega))) V.domain)
    (W : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (eU : GammaGroundBijection W U.domain)
    (hW : W.carrier = {u | ∃ hu : u ∈ (antidiagonal X (by omega)).carrier,
      acStar X ⟨u, hu.1⟩ ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem}) :
    psiDdot ϑ (by omega) (labelledClass X) = ThetaEquiv (Eb S_context (rvModPClass V)) ∧
    psiDot ϑ (by omega) (labelledClass X) = ThetaEquiv (Eb S_context (rvModPClass U)) := by
  change Vol_t (piDdot ϑ (by omega) (labelledClass X)) = _ ∧
    Vol_t (piDot ϑ (by omega) (labelledClass X)) = _
  rw [piDdot_step_class ϑ h3 X, piDot_step_class ϑ h3 X]
  have hstep : (ϑ.step h3).len = (ϑ.len - 3) + 2 := by
    show ϑ.len - 1 = (ϑ.len - 3) + 2
    omega
  refine iterated_freeFirst_values (ϑ.len - 3) (ϑ.step h3) hstep (piStepObj h3 X)
    (iterated_piStepFreeFirst h3 X) V U eV W eU ?_
  rw [hW]
  ext u
  change (∃ hu : u ∈ (antidiagonal X (by omega)).carrier,
    acStar X ⟨u, hu.1⟩ ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem) ↔
    (∃ hu : u ∈ (antidiagonal X (by omega)).carrier,
      (acStar X ⟨u, hu.1⟩ ^ ((ϑ.lam : ℕ) / ((ϑ.step h3).lam : ℕ))) ^
        ((ϑ.step h3).lam : ℕ) ≠ Section2.rv 𝕌 tElem)
  simp only [← pow_mul, Nat.div_mul_cancel (iterated_step_lam_dvd ϑ h3)]


private def iteratedPowSecond (S : Set 𝕌) (k : ℕ) :
    Map (DefSet.univ (rawRVSpace (M := 𝕌) 2) S) (DefSet.univ (rawRVSpace (M := 𝕌) 1) S) := by
  let P := rawRVSpace (M := 𝕌) 2
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ => rvPowCode k (z 1)
  have hcode (c : P.domain) : rvValues (fun _ : Fin 1 => (P.decode c (1 : Fin 2)) ^ k) = F c.val := by
    have h := congrFun (rvValues_decode (M := 𝕌) (n := 2) c) 1
    funext i
    change ((P.decode c (1 : Fin 2)) ^ k).val = rvPowCode k (c.val (1 : Fin 2))
    rw [← rvPowCode_eq, show (P.decode c (1 : Fin 2)).val = c.val (1 : Fin 2) from h]
  refine Map.ofCodes _ (fun r _ => r 1 ^ k) F
    (fun _ => rvPowCode_definableFun k (Set.DefinableFun.proj LRV))
    (fun c => ⟨fun _ => (P.decode c (1 : Fin 2)) ^ k, hcode c⟩) (fun c => ?_)
  apply rvValues_injective
  exact (rvValues_decode _).trans (hcode c).symm

private def iteratedAntiRV {ϑ : WeightSeq} {k : ℕ} (X : RVACObject ϑ k) (h2 : 2 ≤ ϑ.len) :=
  sortedTransferRVDomain definable_S_of_S0 (antidiagonal X h2)

private def iteratedOffTFibre {ϑ : WeightSeq} {k : ℕ} (X : RVACObject ϑ k) (h2 : 2 ≤ ϑ.len) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity) where
  carrier := {u | ∃ hu : u ∈ (antidiagonal X h2).carrier,
    acStar X ⟨u, hu.1⟩ ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem}
  definable := by
    let V := iteratedAntiRV X h2
    let r : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 1) :=
      ⟨_, iterated_rv_t_definable⟩
    let proj := X.label.restrict (antidiagonal_subset X h2)
    let pw := GammaGroundMap.ofGlobal (sortedTransferRVDomain definable_S_of_S0 (labelSpace ϑ))
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace 1))
      (iteratedPowSecond S_base.real (ϑ.lam : ℕ)) (fun _ => Set.mem_univ _)
    let L : GammaGroundMap V _ := pw.comp (iteratedTransferRVMap proj)
    apply (V.sdiff (L.preimage r)).definable.congr
    intro u
    change (u ∈ V.carrier ∧ ¬ ∃ a : V, a.val = u ∧ (L a).val ∈ r.carrier) ↔ _
    have hval (a : V) : (L a).val ∈ r.carrier ↔
        acStar X ⟨a.val, a.property.1⟩ ^ (ϑ.lam : ℕ) = Section2.rv 𝕌 tElem := by
      change (fun _ : Fin 1 => acStar X ⟨a.val, a.property.1⟩ ^ (ϑ.lam : ℕ)) =
        (fun _ : Fin 1 => Section2.rv 𝕌 tElem) ↔ _
      exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu, fun he => h ⟨⟨u, hu⟩, rfl, (hval ⟨u, hu⟩).mpr he⟩⟩
    · rintro ⟨hu, hn⟩
      refine ⟨hu, ?_⟩
      rintro ⟨a, rfl, ha⟩
      exact hn ((hval a).mp ha)

private theorem iteratedVol_partition {n : ℕ}
    (D E : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hE : E.carrier ⊆ D.carrier) :
    VolObj (vfSetObject D) - VolObj (vfSetObject (D.sdiff E)) = VolObj (vfSetObject E) := by
  let F := vfSetObject D
  have h := congrArg (fun x => Vol (Algebra.GrothendieckAddGroup.of x))
    (groundVFClass_partition F E hE)
  change Vol (Algebra.GrothendieckAddGroup.of
    (gammaGroundVFSemiringClass (vfSetObject E) +
      gammaGroundVFSemiringClass (vfSetObject (D.sdiff E)))) = VolObj F at h
  rw [map_add, map_add] at h
  exact sub_eq_of_eq_add (by exact h.symm)

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

private theorem iterated_bPrime_pos (m : ℕ → ℕ+) {i : ℕ} (hi : 2 ≤ i) :
    0 < bPrime m i :=
  Nat.pos_of_dvd_of_pos (bPrime_dvd m hi) (m i).pos

private theorem iterated_theta_exponents (m : ℕ → ℕ+) (ℓ : ℕ)
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ) (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    bPrime m i * ((thetaSeq m ℓ hm i hi hiℓ).lam : ℕ) = (m i : ℕ) ∧
    bPrime m i * (thetaSeq m ℓ hm i hi hiℓ).scaledWeight ⟨1, by change 1 < i; omega⟩ =
      (m 2 : ℕ) := by
  let ϑ := thetaSeq m ℓ hm i hi hiℓ
  have hlam : bPrime m i * (ϑ.lam : ℕ) = (m i : ℕ) := by
    change bPrime m i * ((thetaSeq m ℓ hm i hi hiℓ).lam : ℕ) = (m i : ℕ)
    rw [lam_thetaSeq, Nat.mul_comm]
    exact Nat.div_mul_cancel (bPrime_dvd m hi)
  refine ⟨hlam, ?_⟩
  have hw : ϑ.weights ⟨1, by change 1 < i; omega⟩ = (m 2 : ℚ) / (m i : ℚ) := rfl
  have hlam' : (bPrime m i : ℚ) * ((ϑ.lam : ℕ) : ℚ) = (m i : ℚ) := by exact_mod_cast hlam
  have hmi : (m i : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (m i).pos)
  have hs : (bPrime m i : ℚ) * (ϑ.scaledWeight ⟨1, by change 1 < i; omega⟩ : ℚ) = (m 2 : ℚ) := by
    rw [iterated_scaledWeight_rat, hw, ← mul_assoc, hlam']
    field_simp
  exact_mod_cast hs

private theorem iterated_rv_pow (x : VFU) (k : ℕ) :
    Section2.rv 𝕌 (x ^ k) = Section2.rv 𝕌 x ^ k :=
  map_pow RVOperations.rvHom x k

private def iteratedAntiSlice (N : ℕ+) (m : ℕ → ℕ+) (i : ℕ) :
    GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) :=
  antidiagonalLocus
    ((mapCToS0 (powMap g (N : ℕ))).restrict (sliceS_subset A g f N m i))
    ((mapCToS0 (powMap f (m 2 : ℕ))).restrict (sliceS_subset A g f N m i))

private theorem iteratedAnti_mem (N : ℕ+) (m : ℕ → ℕ+) (i : ℕ) (hi : 2 ≤ i)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (iteratedAntiSlice A g f N m i).carrier ↔ ∃ a : A, a.val = x ∧
      (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
      Values.vfValueHom ((f a).val 0) = (ratVal (1 / (m i : ℚ))).val ∧
      Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (m 2 : ℕ))) := by
  have hfval (y : VFU) (hy : y ≠ 0) :
      Values.vfValueHom (y ^ bPrime m i) = (ratVal ((bPrime m i : ℚ) / (m i : ℚ))).val ↔
      Values.vfValueHom y = (ratVal (1 / (m i : ℚ))).val := by
    simpa only [div_eq_mul_inv, mul_one, one_mul] using
      iterated_value_pow_iff y hy (bPrime m i) (iterated_bPrime_pos m hi) (1 / (m i : ℚ))
  have hn (y : VFU) (k : ℕ) (hk : 0 < k) (q : ℚ)
      (hv : Values.vfValueHom (y ^ k) = (ratVal q).val) : y ≠ 0 := by
    intro h
    rw [h, zero_pow hk.ne', map_zero, ← Values.infinity_eq_zero] at hv
    exact (ratVal q).property hv.symm
  change (∃ b : sliceS A g f N m i, b.val = x ∧
    Section2.rv 𝕌 ((g ⟨b.val, sliceS_subset A g f N m i b.property⟩).val 0 ^ (N : ℕ)) =
      rvNeg (Section2.rv 𝕌 ((f ⟨b.val, sliceS_subset A g f N m i b.property⟩).val 0 ^ (m 2 : ℕ)))) ↔ _
  constructor
  · rintro ⟨b, rfl, hb⟩
    obtain ⟨a, ha, hg, hf⟩ := b.property
    have he : (⟨b.val, sliceS_subset A g f N m i b.property⟩ : A) = a := Subtype.ext ha.symm
    rw [he] at hb
    have hg₀ := hn _ _ N.pos _ hg
    have hf₀ := hn _ _ (iterated_bPrime_pos m hi) _ hf
    exact ⟨a, ha, hg₀, hf₀, hg, (hfval _ hf₀).mp hf, hb⟩
  · rintro ⟨a, rfl, _, hf₀, hg, hf, ha⟩
    let b : sliceS A g f N m i := ⟨a.val, a, rfl, hg, (hfval _ hf₀).mpr hf⟩
    exact ⟨b, rfl, ha⟩

private def iteratedExactSlice (N : ℕ+) (m : ℕ → ℕ+) (i : ℕ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 (antidiagSet A g f N (m 2))))
    (vfMapToS (mapCToS0 ((powMap f (m i)).restrict (antidiagSet_subset A g f N (m 2)))))

private theorem iteratedExact_mem (N : ℕ+) (m : ℕ → ℕ+) (i : ℕ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (iteratedExactSlice A g f N m i).carrier ↔ ∃ a : A, a.val = x ∧
      (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
      Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (m 2 : ℕ))) ∧
      Section2.rv 𝕌 ((f a).val 0 ^ (m i : ℕ)) = Section2.rv 𝕌 tElem := by
  change (∃ b : mixedToS (setCToS0 (antidiagSet A g f N (m 2))), b.val = x ∧
    Section2.rv 𝕌 ((f ⟨b.val, antidiagSet_subset A g f N (m 2) b.property⟩).val 0 ^ (m i : ℕ)) =
      Section2.rv 𝕌 tElem) ↔ _
  constructor
  · rintro ⟨b, rfl, hb⟩
    obtain ⟨a, ha, hg, hf, hc⟩ := b.property
    have he : (⟨b.val, antidiagSet_subset A g f N (m 2) b.property⟩ : A) = a :=
      Subtype.ext ha.symm
    rw [he] at hb
    exact ⟨a, ha, hg, hf, hc, hb⟩
  · rintro ⟨a, rfl, hg, hf, hc, hb⟩
    let b : mixedToS (setCToS0 (antidiagSet A g f N (m 2))) := ⟨a.val, a, rfl, hg, hf, hc⟩
    exact ⟨b, rfl, hb⟩

private theorem iteratedExact_subset (N : ℕ+) (m : ℕ → ℕ+) (i : ℕ) (hi : 2 ≤ i) :
    (iteratedExactSlice A g f N m i).carrier ⊆ (iteratedAntiSlice A g f N m i).carrier := by
  intro x hx
  obtain ⟨a, rfl, hg, hf, hanti, ht⟩ := (iteratedExact_mem A g f N m i x).mp hx
  have hmival : (m i : ℚ) * (1 / (m i : ℚ)) = 1 := by
    have hne : (m i : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (m i).pos)
    field_simp
  have hval := congrArg Values.vrv ht
  change Values.vfValueHom ((f a).val 0 ^ (m i : ℕ)) = Values.vfValueHom tElem at hval
  rw [← show (ratVal 1).val = Values.vfValueHom tElem by rw [ratVal_one]; rfl, ← hmival] at hval
  have hvf := (iterated_value_pow_iff _ hf (m i) (m i).pos (1 / (m i : ℚ))).mp hval
  have hvg := congrArg Values.vrv hanti
  rw [iterated_rvNeg_value] at hvg
  change Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) =
    Values.vfValueHom ((f a).val 0 ^ (m 2 : ℕ)) at hvg
  exact (iteratedAnti_mem A g f N m i hi a.val).mpr
    ⟨a, rfl, hg, hf, hvg.trans (by simpa only [div_eq_mul_inv, one_mul] using
      (iterated_value_pow_iff _ hf (m 2) (m 2).pos (1 / (m i : ℚ))).mpr hvf), hvf, hanti⟩

private theorem rvU_eq_zero_iff (x : VFU) : rvU x = 0 ↔ x = 0 := by
  change CanonicalRV.encodedRv x = 0 ↔ x = 0
  rw [Subtype.ext_iff, RVOperations.zero_val]
  exact CanonicalRV.encodedRv_zero_iff x

private theorem mem_negOneRoots_iff {d : ℕ} (hd : 0 < d) (c : ℂ) :
    c ∈ negOneRoots d ↔ c ^ d = -1 := by
  simp only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd]

private theorem rvU_cVF_inj {c₁ c₂ : ℂ} (h : rvU (cVF c₁) = rvU (cVF c₂)) : c₁ = c₂ := by
  by_contra hne
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    have h0 : cVF 0 = 0 := map_zero (ambientComplexFieldHom ambient.e)
    rw [h0, (rvU_eq_zero_iff 0).mpr rfl, rvU_eq_zero_iff] at h
    exact hne ((ambientComplexFieldHom ambient.e).injective (h.trans h0.symm))
  · let C := ambientComplexFieldHom ambient.e
    have hc₂VF : C c₂ ≠ 0 := fun e => hc₂ (C.injective (e.trans (map_zero C).symm))
    have hclose := (DiamondIntegral.Section6.rv_eq_iff_value_close hc₂VF).mp h
    change Values.vfValueHom (C c₂) < Values.vfValueHom (C c₁ - C c₂) at hclose
    rw [← map_sub C, DiamondIntegral.Section8.Milnor.complex_value ambient c₂ hc₂,
      DiamondIntegral.Section8.Milnor.complex_value ambient (c₁ - c₂) (sub_ne_zero.mpr hne)] at hclose
    exact lt_irrefl _ hclose

private theorem exists_negOneRoot_of_rvU_pow_eq_neg_one {d : ℕ} (hd : 0 < d) {u : VFU}
    (hvu : Values.vfValueHom u = 1) (hpow : rvU (u ^ d) = rvU (-1 : VFU)) :
    ∃ c ∈ negOneRoots d, rvU u = rvU (cVF c) := by
  let valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
    Values.presentationValuation (M := 𝕌)
  let cVFHom : ℂ →+* VFU := ambientComplexFieldHom ambient.e
  let Q : Polynomial ℂ := Polynomial.X ^ d + 1
  have hQ : Q ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [Q, zero_pow hd.ne'] at he
  have hvalU_le (x y : VFU) : valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
    (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)
  have hvy : valU u = 1 := by
    apply le_antisymm
    · have h := (hvalU_le u 1).mpr (by rw [map_one, hvu])
      simpa only [map_one] using h
    · have h := (hvalU_le 1 u).mpr (by rw [map_one, hvu])
      simpa only [map_one] using h
  have hval_eval_ne : valU (Polynomial.eval₂ cVFHom u Q) ≠ 1 := by
    have heval : Polynomial.eval₂ cVFHom u Q = u ^ d - (-1 : VFU) := by
      simp [Q, sub_neg_eq_add]
    rw [heval]
    have hclose : Values.vfValueHom (-1 : VFU) < Values.vfValueHom (u ^ d - (-1 : VFU)) :=
      (DiamondIntegral.Section6.rv_eq_iff_value_close (neg_ne_zero.mpr one_ne_zero)).mp hpow
    have hneg1 : Values.vfValueHom (-1 : VFU) = 1 := by
      have h : (-1 : VFU) = cVFHom (-1 : ℂ) := by rw [map_neg, map_one]
      rw [h]
      exact DiamondIntegral.Section8.Milnor.complex_value ambient (-1) (neg_ne_zero.mpr one_ne_zero)
    rw [hneg1] at hclose
    have hlt : valU (u ^ d - (-1 : VFU)) < 1 := by
      rw [← not_le]
      intro hle
      have hle' := (hvalU_le 1 (u ^ d - (-1 : VFU))).mp (by simpa only [map_one] using hle)
      rw [map_one] at hle'
      exact not_le.mpr hclose hle'
    exact hlt.ne
  let cO : ℂ →+* valU.valuationSubring :=
    cVFHom.codRestrict valU.valuationSubring complex_mem_valuationSubring
  let yO : valU.valuationSubring := ⟨u, (Valuation.mem_valuationSubring_iff valU u).mpr hvy.le⟩
  let zO : valU.valuationSubring := Polynomial.eval₂ cO yO Q
  have hzO_val : (zO : VFU) = Polynomial.eval₂ cVFHom u Q := by
    change valU.valuationSubring.subtype (Polynomial.eval₂ cO yO Q) = Polynomial.eval₂ cVFHom u Q
    rw [Polynomial.hom_eval₂]
    rfl
  have hres0 : IsLocalRing.residue valU.valuationSubring zO = 0 := by
    by_contra hres_ne
    exact hval_eval_ne (hzO_val ▸ (CanonicalResidue.residue_nonzero_iff valU zO).mp hres_ne)
  have heval0 : (Q.map cRes).IsRoot (IsLocalRing.residue valU.valuationSubring yO) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    change Polynomial.eval₂ ((IsLocalRing.residue valU.valuationSubring).comp cO)
      (IsLocalRing.residue valU.valuationSubring yO) Q = 0
    rw [← Polynomial.hom_eval₂]
    exact hres0
  have hmem : IsLocalRing.residue valU.valuationSubring yO ∈ (Q.map cRes).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hQ)).mpr heval0
  rw [(IsAlgClosed.splits Q).roots_map cRes, Multiset.mem_map] at hmem
  obtain ⟨c, hc_root, hcy⟩ := hmem
  have hc_mem : c ∈ negOneRoots d := by
    rw [mem_negOneRoots_iff hd]
    have hcr := (Polynomial.mem_roots hQ).mp hc_root
    rw [Polynomial.IsRoot.def] at hcr
    simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hcr
    exact eq_neg_of_add_eq_zero_left hcr
  have htoRV := congrArg SpecialTransformations.Section4.ResiduePurity.residueRV hcy
  rw [residueRV_cRes c] at htoRV
  have hy_rv : SpecialTransformations.Section4.ResiduePurity.residueRV
      (IsLocalRing.residue valU.valuationSubring yO) = rvU u := by
    change CanonicalResidue.toRV valU Values.presentation_compatible
      (IsLocalRing.residue valU.valuationSubring yO) = CanonicalRV.encodedRv u
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction]
    simp only [yO, hvy, ↓reduceIte]
  exact ⟨c, hc_mem, hy_rv.symm.trans htoRV.symm⟩

private theorem iterated_radial_volume (N : ℕ+) (m : ℕ → ℕ+) (i : ℕ)
    (T : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (hT : ∀ x, x ∈ T.carrier ↔ ∃ a : A, a.val = x ∧
      (g a).val 0 ≠ 0 ∧ (f a).val 0 ≠ 0 ∧
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = (ratVal ((m 2 : ℚ) / (m i : ℚ))).val ∧
      Values.vfValueHom ((f a).val 0) = (ratVal (1 / (m i : ℚ))).val ∧
      Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (m 2 : ℕ)))) :
    VolObj (vfSetObject (mixedToS T)) =
      ∑ c ∈ negOneRoots (Nat.gcd N (m 2)), dq A g f ((N : ℚ) / (m 2 : ℚ)) c := by
  let M := m 2
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  let γ : ℚ := (q.den : ℚ) / (m i : ℚ)
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hγ : 0 < γ := div_pos (Nat.cast_pos.mpr q.den_pos) (Nat.cast_pos.mpr (m i).pos)
  have hdp : d * q.num.natAbs = (N : ℕ) := slope_num N M
  have hdr : d * q.den = (M : ℕ) := slope_den N M
  have hgp (a : A) : ((g a).val 0 ^ q.num.natAbs) ^ d = (g a).val 0 ^ (N : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.num.natAbs d, hdp]
  have hfp (a : A) : ((f a).val 0 ^ q.den) ^ d = (f a).val 0 ^ (M : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.den d, hdr]
  have hvG (a : A) (hg : (g a).val 0 ≠ 0) :
      Values.vfValueHom ((g a).val 0 ^ (N : ℕ)) = (ratVal ((M : ℚ) / (m i : ℚ))).val ↔
        Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) = (ratVal γ).val := by
    have hcast : (d : ℚ) * (q.den : ℚ) = (M : ℚ) := by exact_mod_cast hdr
    have heq : (d : ℚ) * γ = (M : ℚ) / (m i : ℚ) := by
      dsimp [γ]
      rw [← mul_div_assoc, hcast]
    rw [← hgp a, ← heq]
    exact iterated_value_pow_iff _ (pow_ne_zero _ hg) d hd γ
  have hvF (a : A) (hf : (f a).val 0 ≠ 0) :
      Values.vfValueHom ((f a).val 0 ^ q.den) = (ratVal γ).val ↔
        Values.vfValueHom ((f a).val 0) = (ratVal (1 / (m i : ℚ))).val := by
    have heq : (q.den : ℚ) * (1 / (m i : ℚ)) = γ := by simp [γ, div_eq_mul_inv]
    rw [← heq]
    exact iterated_value_pow_iff _ hf q.den q.den_pos _
  have hanti (a : A) (hg : (g a).val 0 ≠ 0) :
      (Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) = rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (M : ℕ)))) ↔
        rvU (((ratioMap A g f q a).val 0) ^ d) = rvU (-1 : VFU) := by
    have hu : ((ratioMap A g f q a).val 0) ^ d * (g a).val 0 ^ (N : ℕ) =
        (f a).val 0 ^ (M : ℕ) := by
      change ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹) ^ d * (g a).val 0 ^ (N : ℕ) = _
      rw [mul_pow, inv_pow, hfp a, hgp a, inv_mul_cancel_right₀ (pow_ne_zero _ hg)]
    have rv_mul (x y : VFU) : rvU (x * y) = rvU x * rvU y := RVOperations.rv_mul x y
    have hu' := congrArg rvU hu
    rw [rv_mul] at hu'
    have hs : rvU (-1 : VFU) * rvU (-1 : VFU) = 1 := by
      rw [← rv_mul, neg_one_mul, neg_neg]
      exact map_one RVOperations.rvHom
    change (rvU ((g a).val 0 ^ (N : ℕ)) = rvU (-1 : VFU) * rvU ((f a).val 0 ^ (M : ℕ))) ↔ _
    constructor
    · intro h
      have he : rvU (-1 : VFU) * rvU ((g a).val 0 ^ (N : ℕ)) =
          rvU (-1 : VFU) * (rvU (-1 : VFU) * rvU ((f a).val 0 ^ (M : ℕ))) :=
        congrArg (fun z : RV0U => rvU (-1 : VFU) * z) h
      rw [← mul_assoc, hs, one_mul] at he
      exact mul_right_cancel₀ (fun h0 => (pow_ne_zero _ hg) ((rvU_eq_zero_iff _).mp h0))
        (hu'.trans he.symm)
    · intro h
      rw [← hu', h, ← mul_assoc, hs, one_mul]
  let U := vfSetObject (mixedToS T)
  let e : Fin (negOneRoots d).card ≃ negOneRoots d := (negOneRoots d).equivFin.symm
  let pieces : Fin (negOneRoots d).card →
      GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
    fun j => mixedToS (ySet A g f q (e j).val γ)
  have hdisj : ∀ j k, j ≠ k → Disjoint (pieces j).carrier (pieces k).carrier := by
    intro j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨a₁, rfl, _, _, _, _, h₁⟩ ⟨a₂, ha, _, _, _, _, h₂⟩
    have haeq : a₂ = a₁ := Subtype.ext ha
    subst haeq
    exact hjk (e.injective (Subtype.ext (rvU_cVF_inj (h₁.symm.trans h₂))))
  have hcover : ∀ x, x ∈ U.domain.carrier ↔ ∃ j, x ∈ (pieces j).carrier := by
    intro x
    change x ∈ T.carrier ↔ _
    rw [hT]
    constructor
    · rintro ⟨a, rfl, hg, hf, hv_g, hv_f, ha⟩
      have hvg := (hvG a hg).mp hv_g
      have hvf := (hvF a hf).mpr hv_f
      let u : VFU := (ratioMap A g f q a).val 0
      have hvu : Values.vfValueHom u = 1 := by
        have hmul : Values.vfValueHom u * Values.vfValueHom ((g a).val 0 ^ q.num.natAbs) =
            Values.vfValueHom ((f a).val 0 ^ q.den) := by
          rw [← map_mul]
          change Values.vfValueHom ((f a).val 0 ^ q.den * ((g a).val 0 ^ q.num.natAbs)⁻¹ *
            (g a).val 0 ^ q.num.natAbs) = _
          rw [inv_mul_cancel_right₀ (pow_ne_zero _ hg)]
        rw [hvg, hvf] at hmul
        have hne : (ratVal γ).val ≠ 0 := by
          rw [← Values.infinity_eq_zero]
          exact (ratVal γ).property
        exact mul_right_cancel₀ hne (hmul.trans (one_mul _).symm)
      obtain ⟨c, hc, hrc⟩ := exists_negOneRoot_of_rvU_pow_eq_neg_one hd hvu ((hanti a hg).mp ha)
      refine ⟨e.symm ⟨c, hc⟩, ?_⟩
      change a.val ∈ (ySet A g f q (e (e.symm ⟨c, hc⟩)).val γ).carrier
      rw [e.apply_symm_apply]
      exact ⟨a, rfl, hg, hf, hvg, hvf, hrc⟩
    · rintro ⟨j, a, rfl, hg, hf, hvg, hvf, hrc⟩
      have hcd : (e j).val ^ d = -1 := (mem_negOneRoots_iff hd _).mp (e j).property
      have hrv : rvU (((ratioMap A g f q a).val 0) ^ d) = rvU (-1 : VFU) := by
        have rv_pow (y : VFU) (k : ℕ) : rvU (y ^ k) = rvU y ^ k :=
          map_pow RVOperations.rvHom y k
        rw [rv_pow, hrc, ← rv_pow, ← map_pow (ambientComplexFieldHom ambient.e), hcd,
          map_neg, map_one]
      exact ⟨a, rfl, hg, hf, (hvG a hg).mpr hvg, (hvF a hf).mp hvf, (hanti a hg).mpr hrv⟩
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hdisj hcover, map_sum]
  calc ∑ j : Fin (negOneRoots d).card, VolObj (vfSetObject (pieces j))
      = ∑ j : Fin (negOneRoots d).card, dq A g f q (e j).val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : (e j).val ≠ 0 := by
            intro h0
            have hcd := (mem_negOneRoots_iff hd _).mp (e j).property
            rw [h0, zero_pow hd.ne'] at hcd
            exact one_ne_zero (neg_eq_zero.mp hcd.symm)
          exact lemma_7_3_a_gamma A g f q hq (e j).val hne γ hγ
    _ = ∑ c : negOneRoots d, dq A g f q c.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ c ∈ negOneRoots d, dq A g f q c := Finset.sum_coe_sort (negOneRoots d) _

/-- Restricting the presentation computes both iterated convolutions as volumes on the VF slice. -/
private theorem iteratedConvolutions (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ)
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ) (hi : 3 ≤ i) (hiℓ : i ≤ ℓ) :
    psiDdot (thetaSeq m ℓ hm i (by omega) hiℓ) (two_le_thetaSeq_len m ℓ hm i (by omega) hiℓ)
        (bClass A g f N m ℓ hm i (by omega) hiℓ) =
      VolObj (vfSetObject (mixedToS (iteratedAntiSlice A g f N m i))) ∧
    psiDot (thetaSeq m ℓ hm i (by omega) hiℓ) (two_le_thetaSeq_len m ℓ hm i (by omega) hiℓ)
        (bClass A g f N m ℓ hm i (by omega) hiℓ) =
      VolObj (vfSetObject ((mixedToS (iteratedAntiSlice A g f N m i)).sdiff
        (iteratedExactSlice A g f N m i))) := by
  let ϑ := thetaSeq m ℓ hm i (by omega) hiℓ
  have h3 : 3 ≤ ϑ.len := hi
  have h2 : 2 ≤ ϑ.len := by omega
  let S := sliceS A g f N m i
  let D := mixedToS (iteratedAntiSlice A g f N m i)
  let E := iteratedExactSlice A g f N m i
  let L := bLeadingTermMap A g f N m ℓ hm i (by omega) hiℓ
  obtain ⟨P⟩ := presentation_exists L
  let V (ν : Fin P.N) := iteratedAntiRV (P.obj ν) h2
  let W (ν : Fin P.N) := iteratedOffTFibre (P.obj ν) h2
  have hD : D.carrier ⊆ S.carrier := fun _ ⟨a, ha, _⟩ => ha ▸ a.property
  have hV (ν : Fin P.N) : (V ν).carrier ⊆ (P.obj ν).domain.carrier :=
    antidiagonal_subset (P.obj ν) h2
  have hW (ν : Fin P.N) : (W ν).carrier ⊆ (P.obj ν).domain.carrier := fun _ h => h.1.1
  obtain ⟨hlam, hweight⟩ := iterated_theta_exponents m ℓ hm i (by omega) hiℓ
  have hmem (ν : Fin P.N) (x : P.part ν) :
      (x.val ∈ D.carrier ↔ ((P.bij ν).map x).val.2 ∈ (V ν).carrier) ∧
      (x.val ∈ (D.sdiff E).carrier ↔ ((P.bij ν).map x).val.2 ∈ (W ν).carrier) := by
    let b : S := ⟨x.val, P.part_subset ν x.property⟩
    let a : A := ⟨b.val, sliceS_subset A g f N m i b.property⟩
    obtain ⟨hu, hlabel⟩ := P.label ν x
    let u : (P.obj ν).domain := ⟨((P.bij ν).map x).val.2, hu⟩
    have hfirst : ac₁ (P.obj ν) u = Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) :=
      congrFun (congrArg (fun z : labelSpace ϑ => z.val) hlabel) 0
    have hsecond : acStar (P.obj ν) u = Section2.rv 𝕌 ((f a).val 0 ^ bPrime m i) :=
      congrFun (congrArg (fun z : labelSpace ϑ => z.val) hlabel) 1
    have hp (p e : ℕ) (he : bPrime m i * p = e) :
        acStar (P.obj ν) u ^ p = Section2.rv 𝕌 ((f a).val 0 ^ e) := by
      rw [hsecond, ← iterated_rv_pow, ← pow_mul, he]
    have ha : x.val ∈ D.carrier ↔ Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) =
        rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (m 2 : ℕ))) := by
      change (∃ b' : S, b'.val = b.val ∧
        Section2.rv 𝕌 ((g ⟨b'.val, sliceS_subset A g f N m i b'.property⟩).val 0 ^ (N : ℕ)) =
          rvNeg (Section2.rv 𝕌 ((f ⟨b'.val, sliceS_subset A g f N m i b'.property⟩).val 0 ^
            (m 2 : ℕ)))) ↔ _
      refine ⟨?_, fun h => ⟨b, rfl, h⟩⟩
      rintro ⟨b', hb', h⟩
      rw [show b' = b from Subtype.ext hb'] at h
      exact h
    have hanti : x.val ∈ D.carrier ↔ u.val ∈ (V ν).carrier := by
      rw [ha]
      change _ ↔ ∃ h : u.val ∈ (P.obj ν).domain.carrier,
        ac₁ (P.obj ν) ⟨u.val, h⟩ = rvNeg (acStar (P.obj ν) ⟨u.val, h⟩ ^
          ϑ.scaledWeight ⟨1, by omega⟩)
      have heq : ac₁ (P.obj ν) u = rvNeg (acStar (P.obj ν) u ^ ϑ.scaledWeight ⟨1, by omega⟩) ↔
          Section2.rv 𝕌 ((g a).val 0 ^ (N : ℕ)) =
            rvNeg (Section2.rv 𝕌 ((f a).val 0 ^ (m 2 : ℕ))) := by
        rw [hfirst, hp _ _ hweight]
      exact ⟨fun h => ⟨hu, heq.mpr h⟩, fun ⟨_, h⟩ => heq.mp h⟩
    have hexact (hd : x.val ∈ D.carrier) : x.val ∈ E.carrier ↔
        Section2.rv 𝕌 ((f a).val 0 ^ (m i : ℕ)) = Section2.rv 𝕌 tElem := by
      change x.val ∈ (iteratedExactSlice A g f N m i).carrier ↔ _
      rw [iteratedExact_mem]
      obtain ⟨a', ha', hg, hf, _, _, _⟩ := (iteratedAnti_mem A g f N m i (by omega) x.val).mp hd
      have he : a' = a := Subtype.ext ha'
      subst a'
      exact ⟨fun ⟨z, hz, _, _, _, ht⟩ => (Subtype.ext hz : z = a) ▸ ht,
        fun ht => ⟨a, rfl, hg, hf, ha.mp hd, ht⟩⟩
    refine ⟨hanti, ?_⟩
    change (x.val ∈ D.carrier ∧ x.val ∉ E.carrier) ↔
      ∃ h : u.val ∈ (V ν).carrier,
        acStar (P.obj ν) ⟨u.val, h.1⟩ ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem
    constructor
    · rintro ⟨hd, he⟩
      refine ⟨hanti.mp hd, ?_⟩
      change acStar (P.obj ν) u ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem
      rw [hp _ _ hlam]
      exact fun ht => he ((hexact hd).mpr ht)
    · rintro ⟨hv, ht⟩
      have hd := hanti.mpr hv
      change acStar (P.obj ν) u ^ (ϑ.lam : ℕ) ≠ Section2.rv 𝕌 tElem at ht
      rw [hp _ _ hlam] at ht
      exact ⟨hd, fun he => ht ((hexact hd).mp he)⟩
  have hcls : bClass A g f N m ℓ hm i (by omega) hiℓ = P.cls := intAc_eq_ii ϑ L P
  rw [hcls, Presentation.cls, map_sum, map_sum]
  have eval (ν : Fin P.N) :=
    iterated_antidiagonal_values h3 (P.obj ν)
      (restrictedPresentationObject P ν (V ν) (hV ν))
      (restrictedPresentationObject P ν (W ν) (hW ν))
      (GammaGroundBijection.id (V ν)) (W ν) (GammaGroundBijection.id (W ν)) rfl
  constructor
  · rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply,
      restrictedPresentationIntegral P D hD V hV (fun ν x => (hmem ν x).1), map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ => (eval ν).1
  · rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply,
      restrictedPresentationIntegral P (D.sdiff E) (fun _ h => hD h.1) W hW
        (fun ν x => (hmem ν x).2), map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ => (eval ν).2

/-- **Lemma 9.2 (a).** For `3 ≤ i ≤ ℓ`, `Ψ_{ϑ^{(i)}}(B_i) = A_i`. -/
theorem lemma_9_2_a (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 3 ≤ i) (hiℓ : i ≤ ℓ) :
    psiConv (thetaSeq m ℓ hm i (by omega) hiℓ) (two_le_thetaSeq_len m ℓ hm i (by omega) hiℓ)
        (bClass A g f N m ℓ hm i (by omega) hiℓ) =
      aClass A g f N m i := by
  obtain ⟨hddot, hdot⟩ := iteratedConvolutions A g f N m ℓ hm i hi hiℓ
  change psiDdot _ _ _ - psiDot _ _ _ = _
  rw [hddot, hdot]
  exact iteratedVol_partition _ _ (iteratedExact_subset A g f N m i (by omega))

/-- **Lemma 9.2 (b).** For `3 ≤ i ≤ ℓ`, with `q = N/M`, `d = gcd(N, M)` and `M = m_2`:
`Ψ̈_{ϑ^{(i)}}(B_i) = ∑_{c^d = −1} D_q(c)` and `Ψ̇_{ϑ^{(i)}}(B_i) = ∑_{c^d = −1} D_q(c) − A_i`. -/
theorem lemma_9_2_b (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 3 ≤ i) (hiℓ : i ≤ ℓ) :
    psiDdot (thetaSeq m ℓ hm i (by omega) hiℓ) (two_le_thetaSeq_len m ℓ hm i (by omega) hiℓ)
        (bClass A g f N m ℓ hm i (by omega) hiℓ) =
      ∑ c ∈ negOneRoots (Nat.gcd N (m 2)), dq A g f ((N : ℚ) / (m 2 : ℚ)) c ∧
    psiDot (thetaSeq m ℓ hm i (by omega) hiℓ) (two_le_thetaSeq_len m ℓ hm i (by omega) hiℓ)
        (bClass A g f N m ℓ hm i (by omega) hiℓ) =
      ∑ c ∈ negOneRoots (Nat.gcd N (m 2)), dq A g f ((N : ℚ) / (m 2 : ℚ)) c - aClass A g f N m i := by
  have hddot := (iteratedConvolutions A g f N m ℓ hm i hi hiℓ).1.trans
    (iterated_radial_volume A g f N m i (iteratedAntiSlice A g f N m i)
      (iteratedAnti_mem A g f N m i (by omega)))
  refine ⟨hddot, ?_⟩
  have ha := lemma_9_2_a A g f N m ℓ hm i hi hiℓ
  change psiDdot _ _ _ - psiDot _ _ _ = _ at ha
  rw [hddot] at ha
  rw [← ha]
  abel

end AllExponent.Section9
