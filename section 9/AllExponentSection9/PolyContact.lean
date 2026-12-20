import AllExponentSection9.Basic
import Section7.GeneralizedHensel

/-! # Section 9: the cancellation for the contact classes of `P`

The analogue of Theorem 7.6 used for Proposition 9.1 (b). Let `q = N/M = p/r`, `d = gcd(N, M)`,
`c_2` the trailing coefficient of `P` and `c ∈ ℂ` with `c_2 c^d = −1`. If `(g, f)` admits a uniform
exact presentation on `Ω_{q,c}` (Definition 5.2) and `v(g) > 0` on `A`, then
`C_{q,P}(c; N) = −D_q(c)` (`contactClassP_eq_neg_dq`).

The proof is that of Theorem 7.6. Given `a ∈ u^♯` and `z ∈ rv(t)^♯` with `0 < N v(a) < 1`, the
equation `g^N B^* = z` for the exact values `g = a`, `f = b` reads `P(b) = z − a^N`. Its right-hand
side has the leading term `−u^N = c_2 w^M`. Writing `b = b_0 y` and dividing by `c_2 b_0^M`, all the
terms of `P` but the first become of positive value, and the reduced equation is `y^M = 1` at
`y = 1`. By Hensel's lemma there is exactly one solution `b ∈ w^♯`. -/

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

private abbrev cancelVal : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem contact_pderiv_toMvPolynomial {R : Type*} [CommRing R]
    (F : Polynomial R) (i : Fin 1) :
    MvPolynomial.pderiv i (F.toMvPolynomial i) = F.derivative.toMvPolynomial i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp [mul_assoc]

private theorem contact_simpleRoot_lift {R : Type*} [CommRing R] [HenselianLocalRing R]
    (F : Polynomial R) (hF : F.eval 1 ∈ IsLocalRing.maximalIdeal R)
    (hJ : IsUnit (F.derivative.eval 1)) :
    ∃! b : R, F.eval b = 0 ∧ b - 1 ∈ IsLocalRing.maximalIdeal R := by
  let G : Fin 1 → MvPolynomial (Fin 1) R := fun _ => F.toMvPolynomial 0
  have heval (a : Fin 1 → R) (i : Fin 1) : (G i).eval a = F.eval (a 0) :=
    MvPolynomial.eval_toMvPolynomial a 0 F
  have hG (i : Fin 1) : (G i).eval (fun _ => 1) ∈ IsLocalRing.maximalIdeal R := by
    rw [heval (fun _ => 1) i]
    exact hF
  have hJac : IsUnit ((SpecialTransformations.Section7.jacobianPolynomial G).eval (fun _ => 1)) := by
    rw [SpecialTransformations.Section7.jacobianPolynomial, Matrix.det_fin_one]
    change IsUnit (MvPolynomial.eval (fun _ : Fin 1 => (1 : R)) (MvPolynomial.pderiv 0 (G 0)))
    rw [show G 0 = F.toMvPolynomial 0 from rfl, contact_pderiv_toMvPolynomial,
      MvPolynomial.eval_toMvPolynomial]
    exact hJ
  obtain ⟨b, hb, huniq⟩ := SpecialTransformations.Section7.multivariate_simpleRoot_lift
    G (fun _ => 1) hG hJac
  refine ⟨b 0, ⟨(heval b 0).symm ▸ hb.1 0, hb.2 0⟩, ?_⟩
  intro c hc
  have h := huniq (fun _ => c) ⟨fun i => (heval (fun _ => c) i).trans hc.1, fun _ => hc.2⟩
  exact congrFun h 0

/-- A polynomial has a unique root in a positive-value RV fibre when its target
has the leading term of the polynomial on that fibre. -/
private theorem contact_poly_root {P : Polynomial ℂ} (M : ℕ+)
    (hM : P.natTrailingDegree = M) {b₀ s : VFU} (hb₀ : 1 < Values.vfValueHom b₀)
    (hb₀ne : b₀ ≠ 0) (hs : rvU s = rvU (cVF P.trailingCoeff * b₀ ^ (M : ℕ))) :
    ∃! b : VFU, rvU b = rvU b₀ ∧ polyEval P b = s := by
  let v := cancelVal
  let R := v.valuationSubring
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing R := SpecialTransformations.Section7.valuationRing_henselian v
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ v (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers v Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one v x
  have hval (x y : VFU) : v x ≤ v y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
    (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)
  have hB : v b₀ < 1 := by
    rw [← map_one v, lt_iff_not_ge, hval, map_one]
    exact not_le.mpr hb₀
  let B : R := ⟨b₀, (Valuation.mem_valuationSubring_iff v _).mpr hB.le⟩
  let cHom : ℂ →+* VFU := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  let i : ℂ →+* R := cHom.codRestrict R (by
    intro a
    rw [Valuation.mem_valuationSubring_iff]
    by_cases ha : a = 0
    · subst a
      rw [map_zero, map_zero]
      exact zero_le_one
    · rw [← map_one v, hval, map_one]
      exact le_of_eq (DiamondIntegral.Section8.Milnor.complex_value ambient a ha).symm)
  let l : VFU := cVF P.trailingCoeff * b₀ ^ (M : ℕ)
  have hl : l ≠ 0 := mul_ne_zero
    (fun h => trailingCoeff_ne_zero hM (cHom.injective (h.trans (map_zero cHom).symm)))
    (pow_ne_zero _ hb₀ne)
  let d : VFU := s / l
  have hdrv : ν d = ν 1 := by
    change ν (s / l) = _
    rw [map_div₀, (show ν s = ν l from hs), map_one,
      div_self (show ν l ≠ 0 from (RVOperations.rv_ne_zero l).mpr hl)]
  have hd : v (d - 1) < 1 := (hRV d).mp hdrv
  have hle (x : VFU) (hx : v (x - 1) < 1) : x ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    calc
      v x = v ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (v (x - 1)) (v 1) := v.map_add _ _
      _ ≤ 1 := max_le hx.le (le_of_eq (map_one v))
  let D : R := ⟨d, hle d hd⟩
  let Q : Polynomial R := ((polyQ P M).map i).comp (Polynomial.C B * Polynomial.X)
  let F : Polynomial R := Polynomial.X ^ (M : ℕ) * Q - Polynomial.C D
  let ρ := IsLocalRing.residue R
  have hρB : ρ B = 0 := (IsLocalRing.residue_eq_zero_iff B).mpr
    ((Valuation.mem_maximalIdeal_iff VFU v).mpr hB)
  have hρD : ρ D = 1 := by
    have h := (IsLocalRing.residue_eq_zero_iff (D - 1)).mpr
      ((Valuation.mem_maximalIdeal_iff VFU v).mpr hd)
    change ρ (D - 1) = 0 at h
    simpa only [map_sub, map_one, sub_eq_zero] using h
  have hρQ : Q.map ρ = 1 := by
    simp [Q, Polynomial.map_comp, hρB, Polynomial.comp_zero,
      polyQ_eval_zero hM]
  have hρF : F.map ρ = Polynomial.X ^ (M : ℕ) - 1 := by
    simp [F, hρQ, hρD]
  have hF : F.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    change ρ (F.eval 1) = 0
    rw [← Polynomial.eval_map_apply ρ, hρF]
    simp
  have hJ : IsUnit (F.derivative.eval 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (F.derivative.eval 1) ≠ 0
    rw [← Polynomial.eval_map_apply ρ, ← Polynomial.derivative_map, hρF]
    simpa [Polynomial.derivative_X_pow] using
      (ρ.comp i).injective.ne (Nat.cast_ne_zero.mpr M.ne_zero : ((M : ℕ) : ℂ) ≠ 0)
  have heval (y : R) : (↑(F.eval y) : VFU) =
      (y : VFU) ^ (M : ℕ) * polyEval (polyQ P M) (b₀ * y) - d := by
    let ι : R →+* VFU := v.valuationSubring.subtype
    change ι (F.eval y) = _
    rw [← Polynomial.eval_map_apply ι]
    simp only [F, Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_comp, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X_pow, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_map]
    rfl
  have hpol (x : VFU) : polyEval P x =
      cVF P.trailingCoeff * x ^ (M : ℕ) * polyEval (polyQ P M) x := by
    conv_lhs => rw [eq_C_mul_X_pow_mul_polyQ hM]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  have hcalc (y : VFU) : y ^ (M : ℕ) * polyEval (polyQ P M) (b₀ * y) * l =
      polyEval P (b₀ * y) := by
    rw [hpol, mul_pow]
    dsimp only [l]
    ring
  have hnorm (y : R) : F.eval y = 0 ↔ polyEval P (b₀ * (y : VFU)) = s := by
    rw [← Subtype.val_injective.eq_iff, show ((0 : R) : VFU) = 0 from rfl, heval, sub_eq_zero]
    change _ = s / l ↔ _
    rw [eq_div_iff hl, hcalc]
  obtain ⟨y, hy, hunique⟩ := contact_simpleRoot_lift F hF hJ
  have hyrv : ν (y : VFU) = ν 1 := (hRV y).mpr
    ((Valuation.mem_maximalIdeal_iff VFU v).mp hy.2)
  refine ⟨b₀ * y, ⟨?_, (hnorm y).mp hy.1⟩, ?_⟩
  · change ν (b₀ * (y : VFU)) = ν b₀
    rw [map_mul, hyrv, map_one, mul_one]
  · intro b hb
    have hbrv : ν (b / b₀) = ν 1 := by
      rw [map_div₀, (show ν b = ν b₀ from hb.1), map_one,
        div_self (show ν b₀ ≠ 0 from (RVOperations.rv_ne_zero b₀).mpr hb₀ne)]
    have hbclose := (hRV _).mp hbrv
    let y' : R := ⟨b / b₀, hle _ hbclose⟩
    have he : b₀ * (y' : VFU) = b := mul_div_cancel₀ b hb₀ne
    have hy' : y' = y := hunique y' ⟨(hnorm y').mpr (he.symm ▸ hb.2),
      (Valuation.mem_maximalIdeal_iff VFU v).mpr hbclose⟩
    rw [← hy', he]

private theorem positive_rv_pow_finite {r : ℕ} (hr : r ≠ 0) (v : RV0U) :
    {w : RV0U | w ≠ 0 ∧ 1 < Values.vrv w ∧ w ^ r = v}.Finite := by
  obtain ⟨d, hd⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) v
  refine ((Polynomial.nthRootsFinset r d).finite_toSet.image rvU).subset ?_
  rintro w ⟨hwne, hwpos, hw⟩
  obtain ⟨b₀, hb₀'⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) w
  have hb₀ : rvU b₀ = w := hb₀'
  have hb₀pos : 1 < Values.vfValueHom b₀ := by
    change 1 < Values.vrv (rvU b₀)
    rwa [hb₀]
  have hb₀ne : b₀ ≠ 0 := (RVOperations.rv_ne_zero b₀).mp (by
    change rvU b₀ ≠ 0
    rwa [hb₀])
  let P : Polynomial ℂ := Polynomial.X ^ r
  have hP : P.trailingCoeff = 1 := by
    simp [P, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_X_pow, Polynomial.coeff_X_pow]
  have hlead : rvU d = rvU (cVF P.trailingCoeff * b₀ ^ r) := by
    rw [hP]
    change RVOperations.rvHom d =
      RVOperations.rvHom (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e 1 * b₀ ^ r)
    rw [map_one, one_mul, map_pow, show RVOperations.rvHom b₀ = w from hb₀]
    exact hd.trans hw.symm
  obtain ⟨b, ⟨hb, hbd⟩, _⟩ := contact_poly_root ⟨r, Nat.pos_of_ne_zero hr⟩
    (Polynomial.natTrailingDegree_X_pow (R := ℂ) r) hb₀pos hb₀ne hlead
  have hroot : b ^ r = d := by
    change polyEval P b = d at hbd
    simpa only [P, polyEval, Polynomial.eval₂_X_pow] using hbd
  exact ⟨b, (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hr) d).mpr hroot, hb.trans hb₀⟩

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
  refine (positive_rv_pow_finite q.den_ne_zero (rvU (cVF c) * s.val 0 ^ q.num.natAbs)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨((hT u.property).1 1).1, ((hT u.property).1 1).2, ?_⟩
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

private def polyContactSlice (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N M : ℕ+) (P : Polynomial ℂ) (c : ℂ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 (contactSet A g f ((N : ℚ) / M) c)))
    (vfMapToS (mapCToS0 ((contactMapP A g f N M P).restrict
      (contactSet_subset A g f ((N : ℚ) / M) c))))

private theorem polyContactSlice_subset (N M : ℕ+) (P : Polynomial ℂ) (c : ℂ) :
    (polyContactSlice A g f N M P c).carrier ⊆ A.carrier := by
  rintro _ ⟨x, rfl, _⟩
  exact contactSet_subset A g f ((N : ℚ) / M) c x.property

private theorem poly_leading_value_neg (x : VFU) :
    Values.vfValueHom (-x) = Values.vfValueHom x := by
  let v := Values.presentationValuation (M := 𝕌)
  have hvn : v (-x) = v x := v.map_neg x
  apply le_antisymm
  · exact (Values.vf_pred_iff_gamma_le x (-x)).mp ((Values.presentation_compatible x (-x)).mpr hvn.ge)
  · exact (Values.vf_pred_iff_gamma_le (-x) x).mp ((Values.presentation_compatible (-x) x).mpr hvn.le)

/-- On a leading pair in `Ω_{q,c}`, the target for `P` has leading term `c_2 w^M`. -/
private theorem poly_contact_rhs (N M : ℕ+) {c₂ c : ℂ}
    (hc : c₂ * c ^ Nat.gcd N M = -1) {u w : RV0U} {a z b₀ : VFU}
    (huw : ![u, w] ∈ omegaSet ((N : ℚ) / M) c)
    (ha : rvU a = u) (hb₀ : rvU b₀ = w) (hz : rvU z = rvU tElem)
    (hupper : Values.vfValueHom (a ^ (N : ℕ)) < tVal.val) :
    1 < Values.vfValueHom b₀ ∧
      rvU (z - a ^ (N : ℕ)) = rvU (cVF c₂ * b₀ ^ (M : ℕ)) := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  let R := RVOperations.rvHom (M := 𝕌)
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  have ha₀ : a ≠ 0 := (RVOperations.rv_ne_zero a).mp (by
    change rvU a ≠ 0
    rw [ha]
    exact (huw.1 0).1)
  have hroot : w ^ q.den = R (C c) * u ^ q.num.natAbs := huw.2
  have hpow : w ^ (M : ℕ) = R (C c) ^ d * u ^ (N : ℕ) := by
    calc
      w ^ (M : ℕ) = (w ^ q.den) ^ d := by
        rw [← pow_mul, Nat.mul_comm q.den d, slope_den N M]
      _ = _ := by
        rw [hroot, mul_pow, ← pow_mul, Nat.mul_comm q.num.natAbs d, slope_num N M]
  have hscalar : C c₂ * C c ^ d = (-1 : VFU) := by
    rw [← map_pow, ← map_mul, hc, map_neg, map_one]
  have hzval : Values.vfValueHom z = tVal.val := congrArg Values.vrv hz
  have hneg : rvU (z - a ^ (N : ℕ)) = rvU (-(a ^ (N : ℕ))) := by
    apply (cancel_rv_eq_iff _ _ (neg_ne_zero.mpr (pow_ne_zero _ ha₀))).mpr
    rw [sub_neg_eq_add, sub_add_cancel, poly_leading_value_neg, hzval]
    exact hupper
  refine ⟨?_, hneg.trans ?_⟩
  · change 1 < Values.vrv (rvU b₀)
    rw [hb₀]
    exact (huw.1 1).2
  · change R (-(a ^ (N : ℕ))) = R (C c₂ * b₀ ^ (M : ℕ))
    have haR : R a = u := ha
    have hbR : R b₀ = w := hb₀
    calc
      R (-(a ^ (N : ℕ))) = R ((-1 : VFU) * a ^ (N : ℕ)) := by rw [neg_one_mul]
      _ = R (-1) * u ^ (N : ℕ) := by rw [map_mul, map_pow, haR]
      _ = R (C c₂) * w ^ (M : ℕ) := by
        rw [hpow, ← mul_assoc, ← map_pow, ← map_mul, hscalar]
      _ = R (C c₂ * b₀ ^ (M : ℕ)) := by rw [map_mul, map_pow, hbR]

private theorem poly_mem_contactSlice_iff (N M : ℕ+) {P : Polynomial ℂ}
    (hM : P.natTrailingDegree = M) (c : ℂ)
    (hc : P.trailingCoeff * c ^ Nat.gcd N M = -1) (hc0 : c ≠ 0)
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (x : A) :
    x.val ∈ (polyContactSlice A g f N M P c).carrier ↔
      cancelRVPair (exactCoords g f x) ∈ (cancellationRVSet ((N : ℚ) / M) c N).carrier ∧
        rvU ((g x).val 0 ^ (N : ℕ) + polyEval P ((f x).val 0)) = rvU tElem := by
  let q : ℚ := (N : ℚ) / M
  let d := Nat.gcd N M
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  let a := (g x).val 0
  let b := (f x).val 0
  let U := (ratioMap A g f q x).val 0
  let Q := polyEval (polyQ P M) b
  let B := 1 + cVF P.trailingCoeff * U ^ d * Q
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hcV : cVF c ≠ 0 := (map_ne_zero C).mpr hc0
  have hΩrv (ha : a ≠ 0) := cancel_omega_iff q hq c hc0 a b ha (hg x)
  have hΩiff (ha : a ≠ 0) : cancelRVPair (exactCoords g f x) ∈ omegaSet q c ↔
      1 < Values.vfValueHom (U - cVF c) := by
    change cancelRVPair ![a, b] ∈ omegaSet q c ↔ _
    rw [hΩrv ha, show cancelRatio q a b = U from rfl, cancel_rv_eq_iff _ _ hcV,
      DiamondIntegral.Section8.Milnor.complex_value ambient c hc0]
  have hBpos (hΩ : cancelRVPair (exactCoords g f x) ∈ omegaSet q c) :
      1 < Values.vfValueHom B := by
    have hb : 1 < Values.vfValueHom b := (hΩ.1 1).2
    have ha : a ≠ 0 := (RVOperations.rv_ne_zero _).mp (hΩ.1 0).1
    have hrvU : RVOperations.rvHom U = RVOperations.rvHom (cVF c) := (hΩrv ha).mp hΩ
    have hrvQ : RVOperations.rvHom Q = RVOperations.rvHom (1 : VFU) := by
      apply (cancel_rv_eq_iff _ _ one_ne_zero).mpr
      simpa only [map_one] using polyQ_eval_sub_one_value hM hb
    have hconst : cVF P.trailingCoeff * cVF c ^ d * 1 = (-1 : VFU) := by
      change C P.trailingCoeff * C c ^ d * 1 = -1
      rw [mul_one, ← map_pow, ← map_mul, hc, map_neg, map_one]
    have hneg : rvU (cVF P.trailingCoeff * U ^ d * Q) = rvU (-1 : VFU) := by
      change RVOperations.rvHom _ = RVOperations.rvHom _
      rw [← hconst]
      simp only [map_mul, map_pow, hrvU, hrvQ]
    have hnegval : Values.vfValueHom (-1 : VFU) = 1 := by
      have h : (-1 : VFU) = C (-1 : ℂ) := by rw [map_neg, map_one]
      rw [h]
      exact DiamondIntegral.Section8.Milnor.complex_value ambient (-1) (neg_ne_zero.mpr one_ne_zero)
    have h := (cancel_rv_eq_iff _ _ (neg_ne_zero.mpr one_ne_zero)).mp hneg
    simpa only [hnegval, sub_neg_eq_add, add_comm, B] using h
  have hsum (ha : a ≠ 0) : (contactMapP A g f N M P x).val 0 = a ^ (N : ℕ) + polyEval P b :=
    contactMapP_apply_of_ne_zero A g f N M hM x ha
  change (∃ y : contactSet A g f q c, y.val = x.val ∧
    rvU ((contactMapP A g f N M P ⟨y.val, contactSet_subset A g f q c y.property⟩).val 0) =
      rvU tElem) ↔
    (cancelRVPair (exactCoords g f x) ∈ omegaSet q c ∧ cancelRange N (rvU a)) ∧
      rvU (a ^ (N : ℕ) + polyEval P b) = rvU tElem
  constructor
  · rintro ⟨y, hy, hrv⟩
    obtain ⟨x', hx', ha, hclose⟩ := y.property
    have hx : x' = x := Subtype.ext (hx'.trans hy)
    subst x'
    have hyx : (⟨y.val, contactSet_subset A g f q c y.property⟩ : A) = x := Subtype.ext hy
    rw [hyx] at hrv
    have hΩ := (hΩiff ha).mpr hclose
    let z := (contactMapP A g f N M P x).val 0
    have hz : z ≠ 0 := (RVOperations.rv_ne_zero _).mp (by
      change rvU z ≠ 0
      rw [hrv]
      exact (RVOperations.rv_ne_zero _).mpr cancel_t_ne)
    have hzval : Values.vfValueHom z = tVal.val := congrArg Values.vrv hrv
    have hdiv : z * (a ^ (N : ℕ))⁻¹ = B := by
      change (a ^ (N : ℕ) * B) * (a ^ (N : ℕ))⁻¹ = B
      rw [mul_comm (a ^ (N : ℕ)), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have hRange : cancelRange N (rvU a) := by
      rw [cancel_range_iff, ← hzval, ← cancel_small_iff a z ha hz, hdiv]
      exact hBpos hΩ
    exact ⟨⟨hΩ, hRange⟩, hsum ha ▸ hrv⟩
  · rintro ⟨⟨hΩ, _⟩, hrv⟩
    have ha : a ≠ 0 := (RVOperations.rv_ne_zero _).mp (hΩ.1 0).1
    refine ⟨⟨x.val, ⟨x, rfl, ha, (hΩiff ha).mp hΩ⟩⟩, rfl, ?_⟩
    simpa only [hsum ha] using hrv

variable (A g f)

/-- **Cancellation for the contact classes of `P`** (proof of Proposition 9.1 (b)). Let
`q = N/M`, `d = gcd(N, M)`, `c_2` the trailing coefficient of `P` and `c ∈ ℂ` with `c_2 c^d = −1`.
If `(g, f)` admits a uniform exact presentation on `Ω_{q,c}` and `v(g) > 0` on `A`, then
`C_{q,P}(c; N) = −D_q(c)`. -/
theorem contactClassP_eq_neg_dq (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    (N M : ℕ+) {P : Polynomial ℂ} (hM : P.natTrailingDegree = M) (c : ℂ)
    (hc : P.trailingCoeff * c ^ Nat.gcd N M = -1)
    (hP : AdmitsUniformExactPresentation A g f (omegaSetDef ((N : ℚ) / M) c)) :
    contactClassP A g f N M P c = -dq A g f ((N : ℚ) / M) c := by
  let q : ℚ := (N : ℚ) / M
  have hq : 0 < q := by
    change 0 < ((N : ℕ) : ℚ) / ((M : ℕ) : ℚ)
    exact div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hc0 : c ≠ 0 := by
    intro h
    have hd : Nat.gcd N M ≠ 0 := (Nat.gcd_pos_of_pos_left M N.pos).ne'
    rw [h, zero_pow hd, mul_zero] at hc
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) hc.symm
  let m := N
  let F (ab : Fin 2 → VFU) := ab 0 ^ (N : ℕ) + polyEval P (ab 1)
  have hinverse {u w : RV0U} {a z : VFU} (huw : ![u, w] ∈ omegaSet q c)
      (ha : rvU a = u) (hz : rvU z = rvU tElem) (hm : cancelRange m u) :
      ∃! b : VFU, rvU b = w ∧ a ^ (N : ℕ) + polyEval P b = z := by
    obtain ⟨b₀, hb₀'⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) w
    have hb₀ : rvU b₀ = w := hb₀'
    have hupper := (cancel_range_iff N a).mp (ha.symm ▸ hm)
    obtain ⟨hbpos, hlead⟩ := poly_contact_rhs N M hc huw ha hb₀ hz hupper
    have hb₀ne : b₀ ≠ 0 := (RVOperations.rv_ne_zero b₀).mp (by
      change rvU b₀ ≠ 0
      rw [hb₀]
      exact (huw.1 1).1)
    rw [← hb₀]
    exact (existsUnique_congr (fun b => and_congr_right (fun _ => eq_sub_iff_add_eq'))).mp
      (contact_poly_root M hM hbpos hb₀ne hlead)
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
  let Q (ab : Fin 2 → VFU) := rvU (F ab) = rvU tElem
  let J (ab : Fin 2 → VFU) := ![ab 0, F ab]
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
    obtain ⟨b, hb, hbuniq⟩ := hinverse hΩ ha hz uw.property.2
    refine ⟨![az 0, b], ⟨?_, ?_, ?_⟩, ?_⟩
    · funext i
      fin_cases i
      · exact ha
      · exact hb.1
    · change rvU (az 0 ^ (N : ℕ) + polyEval P b) = rvU tElem
      rw [hb.2, hz]
    · funext i
      fin_cases i
      · rfl
      · exact hb.2
    · intro ab h
      have h0 : ab 0 = az 0 := congrFun h.2.2 0
      have h1 : ab 1 = b := hbuniq _ ⟨congrFun h.1 1, by
        have he : ab 0 ^ (N : ℕ) + polyEval P (ab 1) = az 1 := congrFun h.2.2 1
        rwa [h0] at he⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  let D := polyContactSlice A g f N M P c
  have hD : D.carrier ⊆ A.carrier := polyContactSlice_subset (g := g) (f := f) N M P c
  let H : GammaGroundMap D (groundUniv (rawVFSpace 2)) :=
    (pairVF (extendMap g) (extendMap (sumPolyMap g f N P))).restrict hD
  have hmem (x : A) : x.val ∈ D.carrier ↔
      cancelRVPair (exactCoords g f x) ∈ T.carrier ∧ Q (exactCoords g f x) := by
    exact poly_mem_contactSlice_iff (f := f) N M hM c hc hc0 hg x
  have hcvol := volume_presentation U T hT R hR hRn D hD Q hmem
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
    (fun x => (cancel_mem_radial_iff (f := f) q hq c hc0 m hI hg x).trans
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
  obtain ⟨_, _, _, _, _, _, _, _, hradial, _⟩ := lemma_7_3_a A g f q hq c hc0
  change VolObj (vfSetObject D) = -dq A g f q c
  rw [hvol, hradial I hI (fun _ hs => hs.1), cancelInterval_chi q hq m]
  simp

end AllExponent.Section9
