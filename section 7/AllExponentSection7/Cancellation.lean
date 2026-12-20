import AllExponentSection7.Radial
import «section 2».Henselianity
import Section7.GeneralizedHensel

/-! # Section 7: cancellation (Theorem 7.6, Corollary 7.7)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` with `v(g) > 0` on `A` (as on the tube), a
slope `q = p/r ∈ ℚ⁺` and `c ∈ ℂ^×`:

* **Theorem 7.6** (`theorem_7_6`): if `(g, f)` admits a uniform exact presentation on `Ω_{q,c}`
  (Definition 5.2), then `C_q(c; m) = −D_q(c)` for every `m ∈ ℤ⁺`.
* **Corollary 7.7** (support of the contact terms), for a set `E = E(g, f)` of Proposition 5.3:
  * (a) (`corollary_7_7_a`): if `(q, c) ∉ E`, then `C_q(c; m) + D_q(c) = 0` for every `m ∈ ℤ⁺`;
  * (b) (`corollary_7_7_b`): the set of `c ∈ ℂ^×` with `C_q(c; m) + D_q(c) ≠ 0` for some `m` is
    finite;
  * (c) (`corollary_7_7_c`): if `q ∉ W_ex`, then `K_q(d) = 0` for every `d ∈ ℤ⁺`.

The paper's proof of Theorem 7.6 uses `v(g) > 0` on the tube (for `x` in the contact set,
`0 < m v(g(x)) < 1` and `(rv(g(x)), rv(f(x))) ∈ Ω_{q,c}`); here it is the hypothesis `hg`. -/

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
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section5

private abbrev groundUniv (Q : Space LRV 𝕌) := GammaGroundDefSet.univ ambient.hc S_base Q

private abbrev realMap (Q R : Space LRV 𝕌) :=
  Map (DefSet.univ Q S_base.real) (DefSet.univ R S_base.real)

private theorem complexSubset : C_base.real ⊆ S_base.real :=
  DiamondIntegral.Section8.Remark815.CC_sub_real ambient

private abbrev overGround {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc C_base Q) :=
  D.monoBase complexSubset (Set.empty_subset _)

private def extendMap {Q R : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc C_base Q}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base R)) :
    GammaGroundMap (overGround D) (groundUniv R) :=
  (h.monoBase complexSubset (Set.empty_subset _)).toUniv

private def globalMap {Q R : Space LRV 𝕌} (h : realMap Q R) :
    GammaGroundMap (groundUniv Q) (groundUniv R) :=
  GammaGroundMap.ofGlobal _ _ h (fun _ => Set.mem_univ _)

private def pairVF {Q : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc S_base Q}
    {a b : ℕ} (F : GammaGroundMap D (groundUniv (rawVFSpace a)))
    (G : GammaGroundMap D (groundUniv (rawVFSpace b))) :
    GammaGroundMap D (groundUniv (rawVFSpace (a + b))) :=
  (GammaGroundMap.ofGlobal _ _ (vfAppendMap S_base.real a b) (fun _ => Set.mem_univ _)).comp (F.pair G)

private def pairRV {Q : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc S_base Q}
    {a b : ℕ} (F : GammaGroundMap D (groundUniv (rawRVSpace a)))
    (G : GammaGroundMap D (groundUniv (rawRVSpace b))) :
    GammaGroundMap D (groundUniv (rawRVSpace (a + b))) :=
  (GammaGroundMap.ofGlobal _ _ (rvAppendMap S_base.real a b) (fun _ => Set.mem_univ _)).comp (F.pair G)

private abbrev cancelRVPair (ab : Fin 2 → VFU) : Fin 2 → RV0U := fun i => rvU (ab i)

private def representative (uw : Fin 2 → RV0U) : Fin 2 → VFU :=
  Classical.choose (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private theorem representative_rv (uw : Fin 2 → RV0U) : cancelRVPair (representative uw) = uw :=
  Classical.choose_spec (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private def leadingAppend (l : ℕ) : realMap (paramRVSpace 2 l) (rawRVSpace (2 + l)) :=
  (rvAppendMap S_base.real 2 l).comp
    ((((universalTupleRVMap S_base.real 2).comp
      (universalProductFst (rawVFSpace 2) (rawRVSpace l) S_base.real)).pair
      (universalProductSnd (rawVFSpace 2) (rawRVSpace l) S_base.real)).toUniv)

private def leadingPart (l : ℕ) : realMap (rawRVSpace (2 + l)) (rawRVSpace 2) :=
  rvSelectCoordinates (Fin.castAdd l) (DefSet.univ (rawRVSpace (2 + l)) S_base.real)

private theorem append_left_right {α : Type} {a b : ℕ} (v : Fin (a + b) → α) :
    Fin.append (v ∘ Fin.castAdd b) (v ∘ Fin.natAdd a) = v := Fin.append_castAdd_natAdd

private theorem append_eq {α : Type} {a b : ℕ} {x x' : Fin a → α} {y y' : Fin b → α}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' := by
  exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun h (Fin.castAdd b i),
    funext fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd a i)⟩

private theorem leadingAppend_iff {l : ℕ} (ab : Fin 2 → VFU) (ξ : Fin l → RV0U)
    (v : Fin (2 + l) → RV0U) :
    (leadingAppend l ⟨(ab, ξ), Set.mem_univ _⟩).val = v ↔
      cancelRVPair ab = v ∘ Fin.castAdd l ∧ ξ = v ∘ Fin.natAdd 2 := by
  change Fin.append (cancelRVPair ab) ξ = v ↔ _
  constructor
  · rintro rfl
    exact ⟨funext fun i => (Fin.append_left _ _ i).symm,
      funext fun i => (Fin.append_right _ _ i).symm⟩
  · rintro ⟨hab, hξ⟩
    rw [hab, hξ, append_left_right]

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

variable {A g f}

/-! ### The RV domains of the exact presentation -/

/-- Adjoin the leading pair to the family labels. Uniformity lets us compute each domain and
designated map using any representative of the leading pair. -/
private def presentationDomain {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + (U.P ν).family.arity)) := by
  let F := (U.P ν).family
  refine ⟨{v | v ∘ Fin.castAdd F.arity ∈ T.carrier ∧
    (representative (v ∘ Fin.castAdd F.arity), v ∘ Fin.natAdd 2) ∈ F.domain.carrier}, ?_⟩
  apply ((T.definable.preimage (leadingPart F.arity)).inter
    ((overGround F.domain).definable.image (leadingAppend F.arity))).congr
  intro v
  change (_ ∧ ∃ z ∈ F.domain.carrier, (leadingAppend F.arity ⟨z, Set.mem_univ _⟩).val = v) ↔ _
  apply and_congr_right
  intro hv
  constructor
  · rintro ⟨⟨ab, ξ⟩, hdom, he⟩
    obtain ⟨hab, rfl⟩ := (leadingAppend_iff ab ξ v).mp he
    have hΩ : cancelRVPair ab ∈ Ω.carrier := by rw [hab]; exact hT hv
    exact (U.uniform_domain ν ab (representative _) (hab.trans (representative_rv _).symm)
      hΩ _).mp hdom
  · intro hdom
    exact ⟨(representative _, _), hdom,
      (leadingAppend_iff _ _ v).mpr ⟨representative_rv _, rfl⟩⟩

private def presentationVolume {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) : GammaGroundMap (presentationDomain U ν T hT)
      (groundUniv (rawRVSpace (M := 𝕌) (U.P ν).family.k)) := by
  let F := (U.P ν).family
  let G := (paramRVSpace 2 F.arity).prod (rawRVSpace F.k)
  let pack : realMap G ((rawRVSpace (2 + F.arity)).prod (rawRVSpace F.k)) :=
    (((leadingAppend F.arity).comp (universalProductFst _ _ S_base.real)).pair
      (universalProductSnd _ _ S_base.real)).toUniv
  refine ⟨fun v => ⟨F.volume (representative (v.val ∘ Fin.castAdd F.arity), v.val ∘ Fin.natAdd 2),
    Set.mem_univ _⟩, ?_⟩
  have hGraph := (F.volume_definable.monoBase complexSubset (Set.empty_subset S_base.gamma)).image pack
  apply ((T.definable.preimage ((leadingPart F.arity).comp
    (universalProductFst _ _ S_base.real))).inter hGraph).congr
  rintro ⟨v, s⟩
  change (v ∘ Fin.castAdd F.arity ∈ T.carrier ∧ ∃ z : G.Carrier,
    (z.1 ∈ F.domain.carrier ∧ F.volume z.1 = z.2) ∧
      ((leadingAppend F.arity ⟨z.1, Set.mem_univ _⟩).val, z.2) = (v, s)) ↔ _
  constructor
  · rintro ⟨hv, ⟨⟨⟨ab, ξ⟩, s'⟩, ⟨hdom, hvol⟩, he⟩⟩
    obtain ⟨hab, hξ⟩ := (leadingAppend_iff ab ξ v).mp (congrArg Prod.fst he)
    have hRV := hab.trans (representative_rv _).symm
    have hΩ : cancelRVPair ab ∈ Ω.carrier := hab ▸ hT hv
    refine ⟨⟨v, hv, hξ ▸ (U.uniform_domain ν ab (representative _) hRV hΩ ξ).mp hdom⟩, rfl, ?_⟩
    change F.volume (representative _, v ∘ Fin.natAdd 2) = s
    exact (congrArg (fun t => F.volume (representative (v ∘ Fin.castAdd F.arity), t)) hξ.symm).trans
      ((U.uniform_volume ν ab (representative _) hRV hΩ ξ hdom).symm.trans
        (hvol.trans (congrArg Prod.snd he)))
  · rintro ⟨⟨v, hv, hdom⟩, rfl, hs⟩
    exact ⟨hv, ((representative _, v ∘ Fin.natAdd 2), s), ⟨hdom, hs⟩,
      Prod.ext ((leadingAppend_iff _ _ v).mpr ⟨representative_rv _, rfl⟩) rfl⟩

private def presentationObject {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) (R : GammaGroundMap T (groundUniv (rawRVSpace 2)))
    (hR : R.FiniteFibres) (hRn : ∀ (uw : T) i, (R uw).val i ≠ 0) :
    RVObjectOver S_base (2 + (U.P ν).family.k) := by
  let F := (U.P ν).family
  let dom := presentationDomain U ν T hT
  let lead : GammaGroundMap dom T := GammaGroundMap.ofGlobal _ _ (leadingPart F.arity)
    (fun v => v.property.1)
  refine ⟨2 + F.arity, dom, pairRV (R.comp lead) (presentationVolume U ν T hT), ?_, ?_⟩
  · intro s
    let s₀ : groundUniv (rawRVSpace 2) := ⟨s.val ∘ Fin.castAdd F.k, Set.mem_univ _⟩
    let s₁ := s.val ∘ Fin.natAdd 2
    let fibre (uw : T) := {ξ | (representative uw.val, ξ) ∈ F.domain.carrier ∧
        F.volume (representative uw.val, ξ) = s₁}
    have hfin := (hR s₀).biUnion (fun uw _ => (F.volume_finite (representative uw.val) s₁).image
      (Fin.append uw.val))
    let S := ⋃ uw ∈ {uw : T | R uw = s₀}, Fin.append uw.val '' fibre uw
    have hfinS : S.Finite := hfin
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply hfinS.subset
    rintro v ⟨x, hx, rfl⟩
    let uw := lead x
    have he : Fin.append (R uw).val (F.volume (representative uw.val, x.val ∘ Fin.natAdd 2)) = s.val :=
      congrArg Subtype.val hx
    have hrs : R uw = s₀ := by
      apply Subtype.ext
      funext i
      simpa only [s₀, Function.comp_apply, Fin.append_left] using congrFun he (Fin.castAdd F.k i)
    have hvs : F.volume (representative uw.val, x.val ∘ Fin.natAdd 2) = s₁ := by
      funext i
      simpa only [s₁, Function.comp_apply, Fin.append_right] using congrFun he (Fin.natAdd 2 i)
    exact Set.mem_iUnion.mpr ⟨uw, Set.mem_iUnion.mpr ⟨hrs,
      x.val ∘ Fin.natAdd 2, ⟨x.property.2, hvs⟩, append_left_right x.val⟩⟩
  · intro x i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (Fin.append (R (lead x)).val _ (Fin.castAdd F.k j)).val ≠ iRVZero
      rw [Fin.append_left]
      exact fun h => hRn (lead x) j (Subtype.ext (h.trans RVOperations.zero_val.symm))
    · change (Fin.append (R (lead x)).val _ (Fin.natAdd 2 j)).val ≠ iRVZero
      rw [Fin.append_right]
      exact F.volume_ne_zero _ x.property.2 j

private def mapFromGraph {Q R : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc S_base Q)
    (F : Q.Carrier → R.Carrier)
    (hF : GammaGroundDefinable ambient.hc S_base (Q.prod R) {z | z.1 ∈ D.carrier ∧ F z.1 = z.2}) :
    GammaGroundMap D (groundUniv R) := by
  refine ⟨fun x => ⟨F x.val, Set.mem_univ _⟩, hF.congr ?_⟩
  intro z
  exact ⟨fun ⟨hx, he⟩ => ⟨⟨z.1, hx⟩, rfl, he⟩, fun ⟨x, hx, he⟩ => ⟨hx ▸ x.property, hx ▸ he⟩⟩

private abbrev exactCoords (g f : GammaGroundMap A
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) (x : A) : Fin 2 → VFU :=
  ![(g x).val 0, (f x).val 0]

private theorem mem_exactFibres (z : (paramMixedSpace 2 n 0).Carrier) :
    z ∈ (exactFibres A g f).carrier ↔ ∃ x : A, z = (exactCoords g f x, x.val) := by
  constructor
  · rintro ⟨x, hx, hg, hf⟩
    refine ⟨x, Prod.ext ?_ hx.symm⟩
    funext i
    fin_cases i
    · exact hg.symm
    · exact hf.symm
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl, rfl, rfl⟩

private theorem tupleRV_append {a b : ℕ} (x : Fin a → VFU) (y : Fin b → VFU) :
    DiamondIntegral.Section2.tupleRV 𝕌 (Fin.append x y) =
      Fin.append (DiamondIntegral.Section2.tupleRV 𝕌 x) (DiamondIntegral.Section2.tupleRV 𝕌 y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_left]
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_right]

/-- A change of the two VF parameters gives a presentation when the new representatives determine
the original parameters uniquely over each leading pair. -/
private theorem volume_presentation {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) (R : GammaGroundMap T (groundUniv (rawRVSpace 2)))
    (hR : R.FiniteFibres) (hRn : ∀ (uw : T) i, (R uw).val i ≠ 0)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (Q : (Fin 2 → VFU) → Prop)
    (hmem : ∀ x : A, x.val ∈ D.carrier ↔ cancelRVPair (exactCoords g f x) ∈ T.carrier ∧ Q (exactCoords g f x))
    (J : (Fin 2 → VFU) → (Fin 2 → VFU))
    (H : GammaGroundMap D (groundUniv (rawVFSpace 2)))
    (hH : ∀ x : D, (H x).val = J (exactCoords g f ⟨x.val, hD x.property⟩))
    (hJ : ∀ (uw : T) ab, cancelRVPair ab = uw.val → Q ab → cancelRVPair (J ab) = (R uw).val)
    (hrestore : ∀ (uw : T) az, cancelRVPair az = (R uw).val →
      ∃! ab, cancelRVPair ab = uw.val ∧ Q ab ∧ J ab = az) :
    VolObj (vfSetObject D) = ∑ ν,
      ThetaEquiv (Eb S_context (rvModPClass (presentationObject U ν T hT R hR hRn))) := by
  let abD : GammaGroundMap D (groundUniv (rawVFSpace 2)) :=
    (pairVF (extendMap g) (extendMap f)).restrict hD
  have habD (x : D) : (abD x).val = exactCoords g f ⟨x.val, hD x.property⟩ := by
    funext i
    fin_cases i <;> rfl
  let E : GammaGroundMap D (groundUniv (paramMixedSpace 2 n 0)) :=
    (abD.pair (GammaGroundMap.id D)).toUniv
  let P (ν : Fin U.N) := U.P ν
  let X (ν : Fin U.N) := presentationObject U ν T hT R hR hRn
  let piece (ν : Fin U.N) := E.preimage (overGround (P ν).piece)
  have hpiece (ν : Fin U.N) (x : D) : x.val ∈ (piece ν).carrier ↔ (E x).val ∈ (P ν).piece.carrier := by
    constructor
    · rintro ⟨x', hx', hm⟩
      have he : x' = x := Subtype.ext hx'
      exact he ▸ hm
    · exact fun hm => ⟨x, rfl, hm⟩
  have hsub (ν : Fin U.N) : (piece ν).carrier ⊆ D.carrier := E.preimage_subset _
  have hdis (i j : Fin U.N) (hne : i ≠ j) : Disjoint (piece i).carrier (piece j).carrier := by
    rw [Set.disjoint_left]
    intro x hi hj
    let y : D := ⟨x, hsub i hi⟩
    exact Set.disjoint_left.mp (U.disjoint i j hne) ((hpiece i y).mp hi) ((hpiece j y).mp hj)
  have hcov (x) : x ∈ D.carrier ↔ ∃ ν, x ∈ (piece ν).carrier := by
    constructor
    · intro hx
      let y : D := ⟨x, hx⟩
      let a : A := ⟨x, hD hx⟩
      have he : (E y).val = (exactCoords g f a, x) := Prod.ext (habD y) rfl
      have hm : (E y).val ∈ ⋃ ν, (P ν).piece.carrier := by
        rw [U.cover]
        exact ⟨(mem_exactFibres _).mpr ⟨a, he⟩, hT (by rw [he]; exact ((hmem a).mp hx).1)⟩
      obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hm
      exact ⟨ν, (hpiece ν y).mpr hν⟩
    · rintro ⟨ν, hν⟩
      exact hsub ν hν
  have hbij (ν : Fin U.N) : GammaGroundBijection (piece ν) (liftRV (X ν)).domain := by
    let p := P ν
    let F := p.family
    let j := F.k
    let l := F.arity
    let e := (E.restrict (hsub ν)).corestrict (B' := overGround p.piece)
      (fun x => (hpiece ν ⟨x.val, hsub ν x.property⟩).mp x.property)
    let L := (mapFromGraph (R := paramMixedSpace 2 j l) (overGround p.piece) p.map
      (p.map_definable.monoBase complexSubset (Set.empty_subset S_base.gamma))).comp e
    let S := rawMixedSpace (M := 𝕌) j l
    let yz := (globalMap (universalProductSnd (rawVFSpace 2) S S_base.real)).comp L
    let y := (globalMap (universalProductFst (rawVFSpace j) (rawRVSpace l) S_base.real)).comp yz
    let ξ := (globalMap (universalProductSnd (rawVFSpace j) (rawRVSpace l) S_base.real)).comp yz
    let rvAB := (globalMap (universalTupleRVMap S_base.real 2)).comp (abD.restrict (hsub ν))
    let φ := pairVF (H.restrict (hsub ν)) y |>.pair (pairRV rvAB ξ)
    have hφ (x : piece ν) : (φ x).val =
        (Fin.append (J (e x).val.1) (p.map (e x).val).2.1,
          Fin.append (cancelRVPair (e x).val.1) (p.map (e x).val).2.2) := by
      change (Fin.append (H ⟨x.val, hsub ν x.property⟩).val _, _) = _
      rw [hH, ← habD ⟨x.val, hsub ν x.property⟩]
      rfl
    have he (x : piece ν) : (e x).val = (exactCoords g f ⟨x.val, hD (hsub ν x.property)⟩, x.val) :=
      Prod.ext (habD _) rfl
    have hm (x : piece ν) : cancelRVPair (e x).val.1 ∈ T.carrier ∧ Q (e x).val.1 := by
      rw [he]
      exact (hmem _).mp (hsub ν x.property)
    have hInto (x : piece ν) : (φ x).val ∈ (liftRV (X ν)).domain.carrier := by
      rw [hφ]
      let ab := (e x).val.1
      let w := p.map (e x).val
      let uw : T := ⟨cancelRVPair ab, (hm x).1⟩
      have hfst : w.1 = ab := p.map_fst _ (e x).property
      have hl : (ab, w.2.2) ∈ F.domain.carrier ∧
          F.volume (ab, w.2.2) = DiamondIntegral.Section2.tupleRV 𝕌 w.2.1 := by
        have hw : w ∈ F.liftCarrier := p.map_image ▸ Set.mem_image_of_mem p.map (e x).property
        change (w.1, w.2.2) ∈ F.domain.carrier ∧ _ at hw
        rwa [hfst] at hw
      have hr : cancelRVPair ab = cancelRVPair (representative uw.val) := (representative_rv _).symm
      have hd := (U.uniform_domain ν ab (representative uw.val) hr (hT uw.property) _).mp hl.1
      have hv := U.uniform_volume ν ab (representative uw.val) hr (hT uw.property) _ hl.1
      have hleft : Fin.append uw.val w.2.2 ∘ Fin.castAdd l = uw.val :=
        funext fun i => Fin.append_left _ _ i
      have hright : Fin.append uw.val w.2.2 ∘ Fin.natAdd 2 = w.2.2 :=
        funext fun i => Fin.append_right _ _ i
      let v : (X ν).domain := ⟨Fin.append uw.val w.2.2, by
        change Fin.append uw.val w.2.2 ∘ Fin.castAdd l ∈ T.carrier ∧
          (representative (Fin.append uw.val w.2.2 ∘ Fin.castAdd l),
            Fin.append uw.val w.2.2 ∘ Fin.natAdd 2) ∈ F.domain.carrier
        exact ⟨hleft.symm ▸ uw.property, hleft.symm ▸ hright.symm ▸ hd⟩⟩
      refine ⟨v, rfl, ?_⟩
      change Fin.append (R ⟨v.val ∘ Fin.castAdd l, _⟩).val
        (F.volume (representative (v.val ∘ Fin.castAdd l), v.val ∘ Fin.natAdd 2)) =
          DiamondIntegral.Section2.tupleRV 𝕌 (Fin.append (J ab) w.2.1)
      rw [tupleRV_append]
      apply congrArg₂ Fin.append
      · have hu : (⟨v.val ∘ Fin.castAdd l, v.property.1⟩ : T) = uw :=
          Subtype.ext (funext fun i => Fin.append_left _ _ i)
        rw [hu]
        exact (hJ uw ab rfl (hm x).2).symm
      · change F.volume (representative (Fin.append uw.val w.2.2 ∘ Fin.castAdd l),
          Fin.append uw.val w.2.2 ∘ Fin.natAdd 2) = _
        rw [hleft, hright]
        exact hv.symm.trans hl.2
    refine ⟨φ.corestrict hInto, ?_, ?_⟩
    · intro x x' hx
      have hp := congrArg Subtype.val hx
      change (φ x).val = (φ x').val at hp
      rw [hφ, hφ] at hp
      obtain ⟨hj, hy⟩ := append_eq (congrArg Prod.fst hp)
      obtain ⟨hr, hξ⟩ := append_eq (congrArg Prod.snd hp)
      let uw : T := ⟨cancelRVPair (e x).val.1, (hm x).1⟩
      obtain ⟨ab, _, hab⟩ := hrestore uw (J (e x).val.1) (hJ uw _ rfl (hm x).2)
      have hEq := (hab _ ⟨rfl, (hm x).2, rfl⟩).trans (hab _ ⟨hr.symm, (hm x').2, hj.symm⟩).symm
      have hp' := Prod.ext ((p.map_fst _ (e x).property).trans
        (hEq.trans (p.map_fst _ (e x').property).symm)) (Prod.ext hy hξ)
      exact Subtype.ext (congrArg Prod.snd (p.map_injOn (e x).property (e x').property hp'))
    · rintro ⟨z, v, hv, hvol⟩
      let uw : T := ⟨v.val ∘ Fin.castAdd l, v.property.1⟩
      let t := v.val ∘ Fin.natAdd 2
      let az := z.1 ∘ Fin.castAdd j
      let y₀ := z.1 ∘ Fin.natAdd 2
      change Fin.append (R uw).val (F.volume (representative uw.val, t)) = _ at hvol
      have hvol' : Fin.append (R uw).val (F.volume (representative uw.val, t)) =
          Fin.append (cancelRVPair az) (DiamondIntegral.Section2.tupleRV 𝕌 y₀) := by
        have hs : Fin.append az y₀ = z.1 := append_left_right _
        exact hvol.trans ((congrArg (DiamondIntegral.Section2.tupleRV 𝕌) hs.symm).trans (tupleRV_append az y₀))
      obtain ⟨hAz, hY⟩ := append_eq hvol'
      obtain ⟨ab, ⟨hAb, hQ, hJab⟩, _⟩ := hrestore uw az hAz.symm
      have hRV : cancelRVPair ab = cancelRVPair (representative uw.val) := hAb.trans (representative_rv _).symm
      have hΩ : cancelRVPair ab ∈ Ω.carrier := by rw [hAb]; exact hT uw.property
      have hdom := (U.uniform_domain ν ab (representative uw.val) hRV hΩ t).mpr v.property.2
      have hl : (ab, (y₀, t)) ∈ F.liftCarrier := ⟨hdom,
        (U.uniform_volume ν ab (representative uw.val) hRV hΩ t hdom).trans hY⟩
      obtain ⟨w, hw, hwmap⟩ := p.map_image.symm ▸ hl
      obtain ⟨x, hx⟩ := (mem_exactFibres w).mp (p.piece_subset hw)
      have hwab : w.1 = ab := (p.map_fst w hw).symm.trans (congrArg Prod.fst hwmap)
      have hAbx : exactCoords g f x = ab := (congrArg Prod.fst hx).symm.trans hwab
      have hxD : x.val ∈ D.carrier := (hmem x).mpr (by rw [hAbx, hAb]; exact ⟨uw.property, hQ⟩)
      let xD : D := ⟨x.val, hxD⟩
      have hxP : x.val ∈ (piece ν).carrier := (hpiece ν xD).mpr (by
        have hED' : (E xD).val = (exactCoords g f x, x.val) := Prod.ext (habD xD) rfl
        have hED : (E xD).val = w := hED'.trans hx.symm
        rwa [hED])
      let xP : piece ν := ⟨x.val, hxP⟩
      have hex : (e xP).val = w := (he xP).trans hx.symm
      refine ⟨xP, Subtype.ext ?_⟩
      change (φ xP).val = z
      rw [hφ, hex, hwmap, hwab, hJab, hAb]
      exact Prod.ext (append_left_right _) ((append_left_right v.val).trans hv)
  have hint : hkIntegral S_context (vfClass (vfSetObject D)) = ∑ ν, rvModPClass (X ν) := by
    change hkIntegral S_context (nativeVFClass (vfSetObject D)) = _
    rw [nativeVFClass_finite_partition (vfSetObject D) piece hdis hcov, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [nativeVFClass_bijection _ (liftRV (X ν)) (hbij ν)]
    exact hkIntegral_lift S_context (X ν)
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, map_sum, map_sum]
  rfl

/-! ### The contact and radial restrictions -/

private def cancelRatio (q : ℚ) (a b : VFU) : VFU := b ^ q.den * (a ^ q.num.natAbs)⁻¹

private def cancelContact (q : ℚ) (c : ℂ) (m : ℕ) (a b : VFU) : VFU :=
  a ^ m * (cancelRatio q a b - cVF c)

private def cancelRange (m : ℕ+) (u : RV0U) : Prop := Values.vrv (u ^ (m : ℕ)) < tVal.val

private theorem cancelUpper_definable (m : ℕ+) :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 2)
      {uw | Values.vrv (uw 0 ^ (m : ℕ)) < tVal.val} := by
  let e : Fin 2 → ℤ := ![((m : ℕ) : ℤ), 0]
  let F : (Fin 2 → 𝕌) → 𝕌 := (rvIntegerMonomialTerm e).realize
  have hF : S_base.real.DefinableFun LRV F :=
    Set.DefinableFun.of_empty (rvIntegerMonomialTerm e).definableFun_realize
  have ht : S_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => iRv tElem.val) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show S_base.real.DefinableMap LRV (fun _ : Fin 2 → 𝕌 => ![tElem.val]) from by
        intro i
        fin_cases i
        exact LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient))
  have hFval (uw : Fin 2 → RV0U) : F (rvValues uw) = (uw 0 ^ (m : ℕ)).val := by
    simpa only [F, e, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast,
      zpow_zero, mul_one] using rvIntegerMonomialTerm_realize e uw
  have hcomp (uw : Fin 2 → RV0U) :
      Values.vrv (uw 0 ^ (m : ℕ)) < tVal.val ↔ ¬ iLe (iRv tElem.val) (F (rvValues uw)) := by
    rw [hFval]
    have hval : Values.vrv (rvU tElem) = tVal.val := DiamondIntegral.Section8.Milnor.value_tN ambient
    rw [← hval, lt_iff_not_ge, Values.vrv_le_iff]
    rfl
  have hR := (rvRaw_le_definable _ _ ht hF).compl
  let Q := rawRVSpace (M := 𝕌) 2
  apply GammaGroundDefinable.of_real
  change S_base.real.Definable LRV (Q.preimage {uw | Values.vrv (uw 0 ^ (m : ℕ)) < tVal.val})
  convert (Q.definable_domain S_base.real).inter hR using 1
  ext z
  change (∃ hz : z ∈ Q.domain, Values.vrv (Q.decode ⟨z, hz⟩ 0 ^ (m : ℕ)) < tVal.val) ↔
    z ∈ Q.domain ∧ ¬ iLe (iRv tElem.val) (F z)
  have hdecode (hz : z ∈ Q.domain) :
      Values.vrv (Q.decode ⟨z, hz⟩ 0 ^ (m : ℕ)) < tVal.val ↔
        ¬ iLe (iRv tElem.val) (F z) := by
    have h := hcomp (Q.decode ⟨z, hz⟩)
    rwa [rvValues_decode] at h
  exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mpr h⟩⟩

private def cancellationRVSet (q : ℚ) (c : ℂ) (m : ℕ+) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  ⟨{uw | uw ∈ omegaSet q c ∧ cancelRange m (uw 0)},
    (overGround (omegaSetDef q c)).definable.inter (cancelUpper_definable m)⟩

private def cancelInterval (q : ℚ) (m : ℕ+) : Set (Fin 1 → GammaU) :=
  {s | 1 < s 0 ∧ s 0 < ratVal ((q.num.natAbs : ℚ) / ((m : ℕ) : ℚ))}

private theorem cancel_num_ne {q : ℚ} (hq : 0 < q) : q.num.natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne'

private theorem cancel_t_ne : tElem ≠ 0 := by
  intro h
  have ht : Values.vfValueHom tElem = tVal.val := rfl
  rw [h, map_zero, ← Values.infinity_eq_zero] at ht
  exact tVal.property ht.symm

private def cancelValue (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp
    ((Values.vrv_eq_infinity_iff _).mp h))⟩

private theorem cancel_value_pow (x : VFU) (hx : x ≠ 0) (k : ℕ) :
    (cancelValue x hx ^ k).val = Values.vfValueHom (x ^ k) :=
  (map_pow Values.gammaValHom (cancelValue x hx) k).trans (map_pow Values.vfValueHom x k).symm

private theorem cancel_rv_eq_iff (x y : VFU) (hy : y ≠ 0) :
    rvU x = rvU y ↔ Values.vfValueHom y < Values.vfValueHom (x - y) := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ _
  rw [Subtype.ext_iff]
  change (iRv x.val = iRv y.val) ↔ _
  rw [CanonicalRV.encoded_eq_iff_close x.property y.property (fun h => hy (Subtype.ext h))]
  change (¬ VFValued.predV y (x - y)) ↔ _
  rw [Values.vf_pred_iff_gamma_le, not_le]

private theorem cancel_small_iff (a z : VFU) (ha : a ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    1 < Values.vfValueHom (z * (a ^ m)⁻¹) ↔
      Values.vfValueHom (a ^ m) < Values.vfValueHom z := by
  let α := cancelValue (a ^ m) (pow_ne_zero _ ha)
  let ζ := cancelValue z hz
  have he : (ζ * α⁻¹).val = Values.vfValueHom (z * (a ^ m)⁻¹) := by
    rw [Values.gamma_val_mul, Values.gamma_val_inv, map_mul, map_inv₀]
    rfl
  change (1 : GammaU).val < _ ↔ α.val < ζ.val
  rw [← he]
  exact lt_mul_inv_iff_lt (a := ζ) (b := α)

private theorem cancel_range_iff (m : ℕ+) (a : VFU) :
    cancelRange m (rvU a) ↔ Values.vfValueHom (a ^ (m : ℕ)) < tVal.val := by
  change Values.vrv ((RVOperations.rvHom (M := 𝕌) a) ^ (m : ℕ)) < _ ↔ _
  rw [← map_pow]
  rfl

private theorem cancel_omega_iff (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (a b : VFU) (ha : a ≠ 0) (hapos : 1 < Values.vfValueHom a) :
    cancelRVPair ![a, b] ∈ omegaSet q c ↔ rvU (cancelRatio q a b) = rvU (cVF c) := by
  let R := RVOperations.rvHom (M := 𝕌)
  let V := RVOperations.vrvHom (M := 𝕌)
  have hR : R a ^ q.num.natAbs ≠ 0 := pow_ne_zero _ ((RVOperations.rv_ne_zero a).mpr ha)
  have hpow : rvU (cancelRatio q a b) = rvU (cVF c) ↔
      R b ^ q.den = R (cVF c) * R a ^ q.num.natAbs := by
    change R (b ^ q.den * (a ^ q.num.natAbs)⁻¹) = R (cVF c) ↔ _
    rw [map_mul, map_pow, map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_iff hR]
  change (cancelRVPair ![a, b] ∈ rvPosSq ∧ _) ↔ _
  rw [hpow]
  constructor
  · exact And.right
  · intro he
    have hc0 : cVF c ≠ 0 :=
      (map_ne_zero (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e)).mpr hc
    have hb : b ≠ 0 := by
      intro hz
      have hn : R (cVF c) * R a ^ q.num.natAbs ≠ 0 :=
        mul_ne_zero ((RVOperations.rv_ne_zero _).mpr hc0) hR
      apply hn
      rw [← he, hz, map_zero, zero_pow q.den_nz]
    have hval : cancelValue b hb ^ q.den = cancelValue a ha ^ q.num.natAbs := by
      apply Subtype.ext
      rw [cancel_value_pow, cancel_value_pow, map_pow, map_pow]
      have hv := congrArg V he
      rw [map_pow, map_mul, map_pow] at hv
      change (Values.vfValueHom b) ^ q.den =
        Values.vfValueHom (cVF c) * (Values.vfValueHom a) ^ q.num.natAbs at hv
      rwa [DiamondIntegral.Section8.Milnor.complex_value ambient c hc, one_mul] at hv
    have hbpos : 1 < cancelValue b hb := by
      apply (pow_left_strictMono (M := GammaU) q.den_nz).lt_iff_lt.mp
      rw [one_pow, hval]
      simpa only [one_pow] using (pow_left_strictMono (M := GammaU) (cancel_num_ne hq))
        (show (1 : GammaU) < cancelValue a ha from hapos)
    refine ⟨?_, he⟩
    intro i
    fin_cases i
    · exact ⟨(RVOperations.rv_ne_zero _).mpr ha, hapos⟩
    · exact ⟨(RVOperations.rv_ne_zero _).mpr hb, hbpos⟩

private theorem cancel_contact_iff (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (m : ℕ+) (a b : VFU) (hapos : 1 < Values.vfValueHom a) :
    (a ≠ 0 ∧ 1 < Values.vfValueHom (cancelRatio q a b - cVF c) ∧
      rvU (cancelContact q c m a b) = rvU tElem) ↔
    (cancelRVPair ![a, b] ∈ omegaSet q c ∧ cancelRange m (rvU a) ∧
      rvU (cancelContact q c m a b) = rvU tElem) := by
  have hc0 : cVF c ≠ 0 :=
    (map_ne_zero (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e)).mpr hc
  have hcval : Values.vfValueHom (cVF c) = 1 := DiamondIntegral.Section8.Milnor.complex_value ambient c hc
  have hzrel (ha : a ≠ 0) :
      cancelContact q c m a b * (a ^ (m : ℕ))⁻¹ = cancelRatio q a b - cVF c := by
    unfold cancelContact
    rw [mul_comm (a ^ (m : ℕ)), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
  have hsrel (ha : a ≠ 0) (hrv : rvU (cancelContact q c m a b) = rvU tElem) :
      1 < Values.vfValueHom (cancelRatio q a b - cVF c) ↔ cancelRange m (rvU a) := by
    have hz0 : cancelContact q c m a b ≠ 0 :=
      (RVOperations.rv_ne_zero _).mp (by
        change rvU (cancelContact q c m a b) ≠ 0
        rw [hrv]
        exact (RVOperations.rv_ne_zero _).mpr cancel_t_ne)
    have hzval : Values.vfValueHom (cancelContact q c m a b) = tVal.val := congrArg Values.vrv hrv
    rw [← hzrel ha, cancel_small_iff a _ ha hz0, hzval, cancel_range_iff]
  constructor
  · rintro ⟨ha, hs, hrv⟩
    have hratio : rvU (cancelRatio q a b) = rvU (cVF c) :=
      (cancel_rv_eq_iff _ _ hc0).mpr (hcval.symm ▸ hs)
    exact ⟨(cancel_omega_iff q hq c hc a b ha hapos).mpr hratio, (hsrel ha hrv).mp hs, hrv⟩
  · rintro ⟨hw, hr, hrv⟩
    have ha : a ≠ 0 := (RVOperations.rv_ne_zero _).mp (hw.1 0).1
    exact ⟨ha, (hsrel ha hrv).mpr hr, hrv⟩

open DiamondIntegral.Section8.GammaCells in
private theorem cancel_ratVal_neg (b : ℚ) : ratVal (-b) = (ratVal b)⁻¹ := by
  apply ι_injective
  rw [ι_qpow, ι_inv, ι_qpow]
  exact neg_smul b (ι tVal)

private theorem cancelInterval_poly (q : ℚ) (m : ℕ+) :
    IsRationalPolyhedralSet (cancelInterval q m) := by
  refine ⟨2, ![![1], ![-1] ], ![0, -((q.num.natAbs : ℚ) / ((m : ℕ) : ℚ))],
    fun t => !(t 0) && !(t 1), ?_⟩
  ext s
  simp only [cancelInterval, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg_one, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, cancel_ratVal_neg, inv_le_inv_iff, not_le,
    DiamondIntegral.Section8.Hm.qpow_zero' ambient]

open DiamondIntegral.Section4 in
private theorem cancelInterval_chi (q : ℚ) (hq : 0 < q) (m : ℕ+) :
    chiOf S_base (cancelInterval q m) = -1 := by
  let b : ℚ := (q.num.natAbs : ℚ) / ((m : ℕ) : ℚ)
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (cancel_num_ne hq)))
    (Nat.cast_pos.mpr m.pos)
  have hconst (a : ℚ) : GammaDefinableClosureAtBase S_base (ratVal a) :=
    (ratVal_definable_S a).mono subset_rfl (Set.empty_subset _)
  have h0 := GammaDefinableMaps.constant_definable (n := 1) S_base (ratVal 0) (hconst 0)
  have hb' := GammaDefinableMaps.constant_definable (n := 1) S_base (ratVal b) (hconst b)
  have hp := GammaDefinableMaps.projection_definable S_base (0 : Fin 1)
  have hdef : GammaOrderLogic.GammaDefinable S_base
      {s : Fin 1 → GammaU | ratVal 0 < s 0 ∧ s 0 < ratVal b} :=
    GammaRelationLogic.inter_definable_base S_base _ _
      (GammaMapOrder.lt_maps_definable S_base _ _ h0 hp)
      (GammaMapOrder.lt_maps_definable S_base _ _ hp hb')
  change chiOf S_base {s : Fin 1 → GammaU | 1 < s 0 ∧ s 0 < ratVal b} = -1
  rw [← DiamondIntegral.Section8.Hm.qpow_zero' ambient, chiOf_S _ hdef]
  exact eq_2_2_open_interval S_context (ratVal 0) (ratVal b)
    ((DiamondIntegral.Section8.Hm.qpow_lt_iff ambient).mpr hb) hdef

open DiamondIntegral.Section8.GammaCells in
private theorem cancel_ratVal_pow (q : ℚ) (k : ℕ) : ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem cancel_radial_values_iff (q : ℚ) (hq : 0 < q) (m : ℕ+)
    (a : VFU) (ha : a ≠ 0) (hapos : 1 < Values.vfValueHom a) :
    (∃ s ∈ cancelInterval q m, (s 0).val = Values.vfValueHom (a ^ q.num.natAbs)) ↔
      cancelRange m (rvU a) := by
  let α := cancelValue a ha
  let p := q.num.natAbs
  let b : ℚ := (p : ℚ) / ((m : ℕ) : ℚ)
  have hval : (∃ s ∈ cancelInterval q m, (s 0).val = Values.vfValueHom (a ^ p)) ↔
      α ^ p < ratVal b := by
    constructor
    · rintro ⟨s, hs, he⟩
      have hs0 : s 0 = α ^ p := Subtype.ext (he.trans (cancel_value_pow a ha p).symm)
      exact hs0 ▸ hs.2
    · intro h
      have hp : 1 < α ^ p := by
        simpa only [one_pow] using
          (pow_left_strictMono (M := GammaU) (cancel_num_ne hq)) (show (1 : GammaU) < α from hapos)
      exact ⟨fun _ => α ^ p, ⟨hp, h⟩, cancel_value_pow a ha p⟩
  have he : ratVal b ^ (m : ℕ) = tVal ^ p := by
    rw [← ratVal_one, cancel_ratVal_pow, cancel_ratVal_pow]
    congr 1
    have hm : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    dsimp [b]
    field_simp
  rw [hval, cancel_range_iff, ← cancel_value_pow a ha]
  change (α ^ p < ratVal b) ↔ α ^ (m : ℕ) < tVal
  calc
    (α ^ p < ratVal b) ↔ (α ^ p) ^ (m : ℕ) < (ratVal b) ^ (m : ℕ) :=
      (pow_left_strictMono (M := GammaU) m.ne_zero).lt_iff_lt.symm
    _ ↔ (α ^ (m : ℕ)) ^ p < tVal ^ p := by
      rw [he, ← pow_mul, ← pow_mul, Nat.mul_comm p (m : ℕ)]
    _ ↔ _ := (pow_left_strictMono (M := GammaU) (cancel_num_ne hq)).lt_iff_lt

private theorem cancel_mem_radial_iff (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (m : ℕ+) (hI : IsRationalPolyhedralSet (cancelInterval q m))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (x : A) :
    x.val ∈ (radialSet A g f q c (cancelInterval q m) hI).carrier ↔
      cancelRVPair (exactCoords g f x) ∈ omegaSet q c ∧ cancelRange m (rvU ((g x).val 0)) := by
  constructor
  · rintro ⟨a, ha, hg0, _, hratio, hs⟩
    have he : a = x := Subtype.ext ha
    subst a
    exact ⟨(cancel_omega_iff q hq c hc _ _ hg0 (hg x)).mpr hratio,
      (cancel_radial_values_iff q hq m _ hg0 (hg x)).mp hs⟩
  · rintro ⟨hw, hr⟩
    have hg0 : (g x).val 0 ≠ 0 := (RVOperations.rv_ne_zero _).mp (hw.1 0).1
    have hf0 : (f x).val 0 ≠ 0 := (RVOperations.rv_ne_zero _).mp (hw.1 1).1
    exact ⟨x, rfl, hg0, hf0,
      (cancel_omega_iff q hq c hc _ _ hg0 (hg x)).mp hw,
      (cancel_radial_values_iff q hq m _ hg0 (hg x)).mpr hr⟩

private def cancelContactSlice (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (q : ℚ) (c : ℂ) (m : ℕ) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 (contactSet A g f q c)))
    (vfMapToS (mapCToS0 ((contactMap A g f q c m).restrict (contactSet_subset A g f q c))))

private theorem cancel_mem_contactSlice_iff (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (m : ℕ+) (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (x : A) :
    x.val ∈ (cancelContactSlice A g f q c m).carrier ↔
      cancelRVPair (exactCoords g f x) ∈ omegaSet q c ∧
        cancelRange m (rvU ((g x).val 0)) ∧
        rvU (cancelContact q c m ((g x).val 0) ((f x).val 0)) = rvU tElem := by
  change (∃ d : contactSet A g f q c, d.val = x.val ∧
    rvU (cancelContact q c m ((g ⟨d.val, contactSet_subset A g f q c d.property⟩).val 0)
      ((f ⟨d.val, contactSet_subset A g f q c d.property⟩).val 0)) = rvU tElem) ↔ _
  constructor
  · rintro ⟨d, hd, hrv⟩
    obtain ⟨a, ha, hg0, hs⟩ := d.property
    have hae : a = x := Subtype.ext (ha.trans hd)
    subst a
    have hde : (⟨d.val, contactSet_subset A g f q c d.property⟩ : A) = x := Subtype.ext hd
    rw [hde] at hrv
    exact (cancel_contact_iff q hq c hc m _ _ (hg x)).mp ⟨hg0, hs, hrv⟩
  · intro h
    obtain ⟨ha, hs, hrv⟩ := (cancel_contact_iff q hq c hc m _ _ (hg x)).mpr h
    have hx : x.val ∈ (contactSet A g f q c).carrier := ⟨x, rfl, ha, hs⟩
    exact ⟨⟨x.val, hx⟩, rfl, hrv⟩

private theorem cancel_contactSlice_subset (q : ℚ) (c : ℂ) (m : ℕ) :
    (cancelContactSlice A g f q c m).carrier ⊆ A.carrier := by
  rintro _ ⟨d, rfl, _⟩
  exact contactSet_subset A g f q c d.property

/-! ### Replacing the second VF parameter -/

private abbrev cancelVal : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem cancel_hensel_near_one {r : ℕ} (hr : r ≠ 0) {d : VFU}
    (hd : cancelVal (d - 1) < 1) :
    ∃! y : VFU, cancelVal (y - 1) < 1 ∧ y ^ r = d := by
  let v := cancelVal
  let R := v.valuationSubring
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing R := SpecialTransformations.Section7.valuationRing_henselian v
  have hle (x : VFU) (hx : v (x - 1) < 1) : x ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    calc
      v x = v ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (v (x - 1)) (v 1) := v.map_add _ _
      _ ≤ 1 := max_le hx.le (le_of_eq (map_one v))
  let dR : R := ⟨d, hle d hd⟩
  let pol : Polynomial R := Polynomial.X ^ r - Polynomial.C dR
  have hm : pol.Monic := Polynomial.monic_X_pow_sub_C dR hr
  have hev (y : R) : pol.eval y = y ^ r - dR := by simp [pol]
  have hc0 : pol.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff VFU v).mpr
    rw [hev, one_pow]
    change v (1 - d) < 1
    rw [show (1 - d) = -(d - 1) by ring, Valuation.map_neg]
    exact hd
  have hunit : IsUnit (pol.derivative.eval 1) := by
    simp only [pol, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
      one_pow, mul_one]
    let i : ℂ →+* R :=
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).codRestrict R
        complex_mem_valuationSubring
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr : (r : ℂ) ≠ 0)).map i
  obtain ⟨b, hb, hbclose⟩ := HenselianLocalRing.is_henselian pol hm (1 : R) hc0 hunit
  have hbpow : b ^ r = dR := sub_eq_zero.mp ((hev b).symm.trans hb)
  refine ⟨b.val, ⟨(Valuation.mem_maximalIdeal_iff VFU v).mp hbclose, congrArg Subtype.val hbpow⟩, ?_⟩
  intro y hy
  let yR : R := ⟨y, hle y hy.1⟩
  have hyroot : pol.eval yR = 0 := by
    rw [hev, sub_eq_zero]
    exact Subtype.val_injective hy.2
  have hyclose : yR - 1 ∈ IsLocalRing.maximalIdeal R :=
    (Valuation.mem_maximalIdeal_iff VFU v).mpr hy.1
  exact congrArg Subtype.val (DiamondIntegral.Section2.hensel_root_unique
    pol 1 yR b hyroot hb hyclose hbclose hunit)

private theorem cancel_root_of_rv_pow {r : ℕ} (hr : r ≠ 0) {w : RV0U}
    (hw : w ≠ 0) {d : VFU} (hd : rvU d = w ^ r) :
    ∃! b : VFU, rvU b = w ∧ b ^ r = d := by
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ cancelVal (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers cancelVal Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one cancelVal x
  obtain ⟨b₀, hb₀⟩ := DiamondIntegral.Section2.rv_surjective w
  have hb₀' : ν b₀ = w := hb₀
  have hb₀nz : b₀ ≠ 0 := by
    intro hz
    apply hw
    rw [← hb₀', hz, map_zero]
  have hR : ν (d / b₀ ^ r) = ν 1 := by
    rw [map_div₀, map_pow, hb₀', show ν d = w ^ r from hd, map_one, div_self (pow_ne_zero _ hw)]
  obtain ⟨y, hy, hunique⟩ := cancel_hensel_near_one hr ((hRV _).mp hR)
  have hyr : ν y = ν 1 := (hRV _).mpr hy.1
  refine ⟨b₀ * y, ⟨?_, ?_⟩, ?_⟩
  · change ν (b₀ * y) = w
    rw [map_mul, hb₀', hyr, map_one, mul_one]
  · rw [mul_pow, hy.2, mul_div_cancel₀ _ (pow_ne_zero _ hb₀nz)]
  · intro b hb
    have hbrv : ν (b / b₀) = ν 1 := by
      rw [map_div₀, (show ν b = w from hb.1), hb₀', map_one, div_self hw]
    have hby := hunique (b / b₀) ⟨(hRV _).mp hbrv, by rw [div_pow, hb.2]⟩
    rw [← hby, mul_div_cancel₀ _ hb₀nz]

private theorem cancel_contact_inverse {q : ℚ} {c : ℂ} (hc : c ≠ 0) {m : ℕ+}
    {u w : RV0U} {a z : VFU} (huw : ![u,w] ∈ omegaSet q c)
    (ha : rvU a = u) (hz : rvU z = rvU tElem) (hm : cancelRange m u) :
    ∃! b : VFU, rvU b = w ∧ cancelContact q c m a b = z := by
  let ν := RVOperations.rvHom (M := 𝕌)
  have hu : u ≠ 0 := (huw.1 0).1
  have hw : w ≠ 0 := (huw.1 1).1
  have ha₀ : a ≠ 0 := by
    intro h
    apply hu
    rw [← ha, h]
    exact map_zero ν
  have hp (n : ℕ) : a ^ n ≠ 0 := pow_ne_zero n ha₀
  have haν : ν a = u := ha
  have hzν : ν z = ν tElem := hz
  have hval : Values.vfValueHom (a ^ (m : ℕ)) < Values.vfValueHom z := by
    change Values.vrv (ν (a ^ (m : ℕ))) < Values.vrv (ν z)
    rw [map_pow, haν, hzν]
    exact hm
  have hz₀ : z ≠ 0 := by
    intro h
    apply (RVOperations.rv_ne_zero tElem).mpr cancel_t_ne
    change ν tElem = 0
    rw [← hzν, h, map_zero]
  let e : VFU := z * (a ^ (m : ℕ))⁻¹
  have hsmall : 1 < Values.vfValueHom e := (cancel_small_iff a z ha₀ hz₀ m).mpr hval
  have hc₀ : cVF c ≠ 0 := by
    simpa only [map_zero] using
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).injective.ne hc
  have hres : ν (cVF c + e) = ν (cVF c) := by
    change rvU (cVF c + e) = rvU (cVF c)
    apply (cancel_rv_eq_iff (cVF c + e) (cVF c) hc₀).mpr
    rw [DiamondIntegral.Section8.Milnor.complex_value ambient c hc, add_sub_cancel_left]
    exact hsmall
  let d := a ^ q.num.natAbs * (cVF c + e)
  have hd : rvU d = w ^ q.den := by
    change ν (a ^ q.num.natAbs * (cVF c + e)) = _
    rw [map_mul, map_pow, haν, hres, mul_comm]
    exact huw.2.symm
  have hcontact (b : VFU) : cancelContact q c m a b = z ↔ b ^ q.den = d := by
    change a ^ (m : ℕ) * (b ^ q.den * (a ^ q.num.natAbs)⁻¹ - cVF c) = z ↔
      b ^ q.den = a ^ q.num.natAbs * (cVF c + z * (a ^ (m : ℕ))⁻¹)
    rw [mul_comm (a ^ (m : ℕ)), ← eq_div_iff (hp _), sub_eq_iff_eq_add, div_eq_mul_inv,
      add_comm (z * (a ^ (m : ℕ))⁻¹), ← div_eq_mul_inv, div_eq_iff (hp _),
      mul_comm (a ^ q.num.natAbs)]
  simpa only [hcontact] using cancel_root_of_rv_pow q.den_ne_zero hw hd

private theorem cancel_rv_pow_finite {r : ℕ} (hr : r ≠ 0) (v : RV0U) :
    {w : RV0U | w ^ r = v}.Finite := by
  obtain ⟨d, hd⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) v
  let roots : Finset VFU := Polynomial.nthRootsFinset r d
  refine ((roots.finite_toSet.image rvU).insert 0).subset ?_
  intro w hw
  by_cases hw0 : w = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hw0)
  · obtain ⟨b, ⟨hb, hpow⟩, _⟩ := cancel_root_of_rv_pow hr hw0 (hd.trans hw.symm)
    exact Set.mem_insert_iff.mpr (Or.inr ⟨b, (Polynomial.mem_nthRootsFinset
      (Nat.pos_of_ne_zero hr) d).mpr hpow, hb⟩)

private def cancelRVT {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc S_base Q) :
    GammaGroundMap D (groundUniv (rawRVSpace 1)) where
  toFun _ := ⟨fun _ => rvU tElem, Set.mem_univ _⟩
  graph_definable := by
    have ht : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
        {fun _ : Fin 1 => rvU tElem} := by
      rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
      exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
        (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
    apply (D.prod ⟨_, ht⟩).definable.congr
    intro z
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨⟨z.1, hx⟩, rfl, (Set.mem_singleton_iff.mp hy).symm⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨hx ▸ x.property, Set.mem_singleton_iff.mpr hy.symm⟩

private def contactRVMap (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)) :
    GammaGroundMap T (groundUniv (rawRVSpace 2)) :=
  let fst : GammaGroundMap T (groundUniv (rawRVSpace 1)) :=
    GammaGroundMap.ofGlobal _ _ (rvSelectCoordinates (fun _ : Fin 1 => (0 : Fin 2)) _)
      (fun _ => Set.mem_univ _)
  pairRV fst (cancelRVT T)

private theorem contactRVMap_val
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)} (uw : T) :
    (contactRVMap T uw).val = ![uw.val 0, rvU tElem] := by
  funext i
  fin_cases i <;> rfl

private theorem contactRVMap_finite
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)}
    {q : ℚ} {c : ℂ} (hT : T.carrier ⊆ omegaSet q c) :
    (contactRVMap T).FiniteFibres := by
  intro s
  have hfirst (u : T) (hu : contactRVMap T u = s) : u.val 0 = s.val 0 := by
    have h := congrFun (congrArg Subtype.val hu) 0
    simpa only [contactRVMap_val, Matrix.cons_val_zero] using h
  let w (u : T) := u.val 1
  have hinj : Set.InjOn w {u : T | contactRVMap T u = s} := by
    intro u hu v hv he
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (hfirst u hu).trans (hfirst v hv).symm
    · exact he
  apply Set.Finite.of_finite_image (f := w) _ hinj
  refine (cancel_rv_pow_finite q.den_ne_zero (rvU (cVF c) * s.val 0 ^ q.num.natAbs)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  change u.val 1 ^ q.den = rvU (cVF c) * s.val 0 ^ q.num.natAbs
  exact ((hT u.property).2).trans (congrArg (fun a => rvU (cVF c) * a ^ q.num.natAbs) (hfirst u hu))

private theorem contactRVMap_nonzero
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)}
    {q : ℚ} {c : ℂ} (hT : T.carrier ⊆ omegaSet q c) :
    ∀ u : T, ∀ i, (contactRVMap T u).val i ≠ 0 := by
  intro u i
  rw [contactRVMap_val]
  fin_cases i
  · exact (hT u.property).1 0 |>.1
  · exact (RVOperations.rv_ne_zero _).mpr cancel_t_ne

variable (A g f)

/-- **Theorem 7.6 (cancellation).** Suppose that

* (i) `c ∈ ℂ^×`,
* (ii) `(g, f)` admits a uniform exact presentation on `Ω_{q,c}`,

and that `v(g) > 0` on `A` (as on the tube). Then `C_q(c; m) = −D_q(c)` for every `m ∈ ℤ⁺`. -/
theorem theorem_7_6 (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (hP : AdmitsUniformExactPresentation A g f (omegaSetDef q c))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (m : ℕ+) :
    contactClass A g f q c m = -dq A g f q c := by
  obtain ⟨U⟩ := hP
  let T := cancellationRVSet q c m
  have hT : T.carrier ⊆ (omegaSetDef q c).carrier := fun _ ht => ht.1
  let R := contactRVMap T
  have hR : R.FiniteFibres := contactRVMap_finite hT
  have hRn (uw : T) i : (R uw).val i ≠ 0 := contactRVMap_nonzero hT uw i
  let R' : GammaGroundMap T (groundUniv (rawRVSpace 2)) := (GammaGroundMap.id T).toUniv
  have hR' : R'.FiniteFibres := by
    intro s
    have hinj : Function.Injective R' := by
      intro x y he
      exact Subtype.ext (congrArg (fun z : groundUniv (rawRVSpace 2) => z.val) he)
    apply Set.Finite.of_finite_image (f := R') _ hinj.injOn
    apply (Set.finite_singleton s).subset
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hRn' (uw : T) i : (R' uw).val i ≠ 0 := (uw.property.1.1 i).1
  let Q (ab : Fin 2 → VFU) := rvU (cancelContact q c m (ab 0) (ab 1)) = rvU tElem
  let J (ab : Fin 2 → VFU) := ![ab 0, cancelContact q c m (ab 0) (ab 1)]
  have hrv (uw : T) : (R uw).val = ![uw.val 0, rvU tElem] := contactRVMap_val uw
  have hJ (uw : T) (ab : Fin 2 → VFU) (hab : cancelRVPair ab = uw.val) (hQ : Q ab) :
      cancelRVPair (J ab) = (R uw).val := by
    rw [hrv]
    funext i
    fin_cases i
    · exact congrFun hab 0
    · exact hQ
  have hrestore (uw : T) (az : Fin 2 → VFU) (haz : cancelRVPair az = (R uw).val) :
      ∃! ab, cancelRVPair ab = uw.val ∧ Q ab ∧ J ab = az := by
    have hΩ : ![uw.val 0, uw.val 1] ∈ omegaSet q c := by
      have heta : ![uw.val 0, uw.val 1] = uw.val := by
        funext i
        fin_cases i <;> rfl
      rw [heta]
      exact uw.property.1
    rw [hrv] at haz
    have ha : rvU (az 0) = uw.val 0 := congrFun haz 0
    have hz : rvU (az 1) = rvU tElem := congrFun haz 1
    obtain ⟨b, hb, hbuniq⟩ := cancel_contact_inverse hc hΩ ha hz uw.property.2
    refine ⟨![az 0, b], ⟨?_, ?_, ?_⟩, ?_⟩
    · funext i
      fin_cases i
      · exact ha
      · exact hb.1
    · change rvU (cancelContact q c m (az 0) b) = rvU tElem
      rw [hb.2, hz]
    · funext i
      fin_cases i
      · rfl
      · exact hb.2
    · intro ab h
      have h0 : ab 0 = az 0 := congrFun h.2.2 0
      have h1 : ab 1 = b := hbuniq _ ⟨congrFun h.1 1, by
        have he : cancelContact q c m (ab 0) (ab 1) = az 1 := congrFun h.2.2 1
        rwa [h0] at he⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  let D := cancelContactSlice A g f q c m
  have hD : D.carrier ⊆ A.carrier := cancel_contactSlice_subset (g := g) (f := f) q c m
  let H : GammaGroundMap D (groundUniv (rawVFSpace 2)) :=
    (pairVF (extendMap g) (extendMap (contactMap A g f q c m))).restrict hD
  have hcvol := volume_presentation U T hT R hR hRn D hD Q
    (fun x => (cancel_mem_contactSlice_iff (f := f) q hq c hc m hg x).trans and_assoc.symm)
    J H (fun x => by funext i; fin_cases i <;> rfl) hJ hrestore
  let I := cancelInterval q m
  let hI := cancelInterval_poly q m
  let D' := mixedToS (radialSet A g f q c I hI)
  have hD' : D'.carrier ⊆ A.carrier := by
    rintro _ ⟨x, rfl, _⟩
    exact x.property
  let H' : GammaGroundMap D' (groundUniv (rawVFSpace 2)) :=
    (pairVF (extendMap g) (extendMap f)).restrict hD'
  have hrvol := volume_presentation U T hT R' hR' hRn' D' hD' (fun _ => True)
    (fun x => (cancel_mem_radial_iff (f := f) q hq c hc m hI hg x).trans
      ⟨fun h => ⟨h, trivial⟩, And.left⟩)
    id H' (fun x => by funext i; fin_cases i <;> rfl)
    (fun _ _ hab _ => hab)
    (fun _ az haz => ⟨az, ⟨haz, trivial, rfl⟩, fun _ h => h.2.2⟩)
  -- The contact and radial lifts have the same RV labels and differ in their designated maps.
  have hvol : VolObj (vfSetObject D) = VolObj (vfSetObject D') := by
    rw [hcvol, hrvol]
    refine Finset.sum_congr rfl fun ν _ => ?_
    apply congrArg (fun v => ThetaEquiv v)
    exact Eb_depends_only_on_domain S_context
      (presentationObject U ν T hT R hR hRn) (presentationObject U ν T hT R' hR' hRn')
      (GammaGroundBijection.ofCarrierEq rfl)
  obtain ⟨_, _, _, _, _, _, _, _, hradial, _⟩ := lemma_7_3_a A g f q hq c hc
  change VolObj (vfSetObject D) = _
  rw [hvol, hradial I hI (fun _ hs => hs.1), cancelInterval_chi q hq m]
  simp

/-- **Corollary 7.7 (a).** Let `E = E(g, f)` be a set of Proposition 5.3. If `(q, c) ∉ E`, then
`C_q(c; m) + D_q(c) = 0` for every `m ∈ ℤ⁺`. -/
theorem corollary_7_7_a {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0) (hqc : (q, c) ∉ E) (m : ℕ+) :
    contactClass A g f q c m + dq A g f q c = 0 := by
  rw [theorem_7_6 A g f q hq c hc (admits_omegaSet_of_not_mem A g f hE hEP hq hqc) hg m,
    neg_add_cancel]

/-- **Corollary 7.7 (b).** For every slope `q ∈ ℚ⁺`, the set of `c ∈ ℂ^×` with
`C_q(c; m) + D_q(c) ≠ 0` for some `m ∈ ℤ⁺` is finite. -/
theorem corollary_7_7_b (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (q : ℚ) (hq : 0 < q) :
    {c : ℂ | c ≠ 0 ∧ ∃ m : ℕ+, contactClass A g f q c m + dq A g f q c ≠ 0}.Finite := by
  obtain ⟨E, hE, hEP⟩ := proposition_5_3 A g f
  refine (E.image Prod.snd).finite_toSet.subset ?_
  rintro c ⟨hc, m, hne⟩
  by_contra h
  have hqc : (q, c) ∉ E := fun he => h (Finset.mem_image.mpr ⟨(q, c), he, rfl⟩)
  exact hne (corollary_7_7_a A g f hE hEP hg q hq c hc hqc m)

/-- **Corollary 7.7 (c).** Let `E = E(g, f)` be a set of Proposition 5.3 and `W_ex = pr₁ E`. If
`q ∉ W_ex`, then `K_q(d) = 0` for every `d ∈ ℤ⁺`. -/
theorem corollary_7_7_c {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (q : ℚ) (hq : 0 < q) (hqW : q ∉ wallsEx E) (d : ℕ+) :
    contactTerm A g f q d = 0 := by
  unfold contactTerm
  apply Finset.sum_eq_zero
  intro c hc
  have hcPow : c ^ (d : ℕ) = -1 :=
    (Polynomial.mem_nthRoots d.pos).mp (Multiset.mem_toFinset.mp hc)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow d.ne_zero] at hcPow
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) hcPow.symm
  have hqc : (q, c) ∉ E := fun he => hqW (Finset.mem_image.mpr ⟨(q, c), he, rfl⟩)
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  let m : ℕ+ := ⟨(d : ℕ) * q.num.natAbs, Nat.mul_pos d.pos hp⟩
  exact corollary_7_7_a A g f hE hEP hg q hq c hc0 hqc m

end AllExponent.Section7
