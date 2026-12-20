import AllExponentSection9.Arrangement
import «section 2».Henselianity
import Section7.GeneralizedHensel

/-! # Section 9: replacing `A_i` by `L_i` (Lemma 9.3)

For `M = m_2 < m_3 < … < m_ℓ`, a positive integer `N`, `q = N/M`, `d = gcd(N, M)` and
`3 ≤ i ≤ ℓ`: if `(g, f)` admits a uniform exact presentation on `Ω_{q,c}` (Definition 5.2) for every
`c` with `c^d = −1`, then `A_i = L_i` (`lemma_9_3`). By Proposition 5.3 this holds whenever
`q ∉ W_ex` (Section 5's `admits_omegaSet_of_not_mem`).

Proof (the paper's). On `v(f) = 1/m_i` the sum of the powers `f^{m_j}`, `j < i`, has value
`M/m_i < 1`, so `H_{i−1} = 0` implies `g ≠ 0`, `v(g^N) = M/m_i` and `rv(g^N) = −rv(f^M)`: the set
defining `L_i` is contained in the set defining `A_i`. On the latter, `(rv(g), rv(f))` lies in the
union of the sets `Ω_{q,c}`, `c^d = −1`; the uniform exact presentation presents it by the
`RV`-data `{(u, w, ξ) : (u, w) ∈ Ω_{q,c} for some c^d = −1, w^{m_i} = rv(t), ξ ∈ U_{u,w}}`, with
lifting coordinates `a ∈ u^♯`, `b ∈ w^♯` and those over `p_{u,w}(ξ)`. For `b ∈ w^♯` the equation
`a^N = −∑_{2 ≤ j < i} b^{m_j}` has a right-hand side with leading term `−w^M = u^N`, hence exactly
one solution `a ∈ u^♯`. So the same `RV`-data, with the coordinate `a` omitted, present the set
defining `L_i`; the underlying `RV`-sets are the same, so `A_i = L_i`. -/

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

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

section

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

private abbrev replaceRVPair (ab : Fin 2 → VFU) : Fin 2 → RV0U := fun i => rvU (ab i)

private def representative (uw : Fin 2 → RV0U) : Fin 2 → VFU :=
  Classical.choose (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private theorem representative_rv (uw : Fin 2 → RV0U) : replaceRVPair (representative uw) = uw :=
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
      replaceRVPair ab = v ∘ Fin.castAdd l ∧ ξ = v ∘ Fin.natAdd 2 := by
  change Fin.append (replaceRVPair ab) ξ = v ↔ _
  constructor
  · rintro rfl
    exact ⟨funext fun i => (Fin.append_left _ _ i).symm,
      funext fun i => (Fin.append_right _ _ i).symm⟩
  · rintro ⟨hab, hξ⟩
    rw [hab, hξ, append_left_right]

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
    have hΩ : replaceRVPair ab ∈ Ω.carrier := by rw [hab]; exact hT hv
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
    have hΩ : replaceRVPair ab ∈ Ω.carrier := hab ▸ hT hv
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
    {k : ℕ} (hT : T.carrier ⊆ Ω.carrier) (R : GammaGroundMap T (groundUniv (rawRVSpace k)))
    (hR : R.FiniteFibres) (hRn : ∀ (uw : T) i, (R uw).val i ≠ 0) :
    RVObjectOver S_base (k + (U.P ν).family.k) := by
  let F := (U.P ν).family
  let dom := presentationDomain U ν T hT
  let lead : GammaGroundMap dom T := GammaGroundMap.ofGlobal _ _ (leadingPart F.arity)
    (fun v => v.property.1)
  refine ⟨2 + F.arity, dom, pairRV (R.comp lead) (presentationVolume U ν T hT), ?_, ?_⟩
  · intro s
    let s₀ : groundUniv (rawRVSpace k) := ⟨s.val ∘ Fin.castAdd F.k, Set.mem_univ _⟩
    let s₁ := s.val ∘ Fin.natAdd k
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
      simpa only [s₁, Function.comp_apply, Fin.append_right] using congrFun he (Fin.natAdd k i)
    exact Set.mem_iUnion.mpr ⟨uw, Set.mem_iUnion.mpr ⟨hrs,
      x.val ∘ Fin.natAdd 2, ⟨x.property.2, hvs⟩, append_left_right x.val⟩⟩
  · intro x i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (Fin.append (R (lead x)).val _ (Fin.castAdd F.k j)).val ≠ iRVZero
      rw [Fin.append_left]
      exact fun h => hRn (lead x) j (Subtype.ext (h.trans RVOperations.zero_val.symm))
    · change (Fin.append (R (lead x)).val _ (Fin.natAdd k j)).val ≠ iRVZero
      rw [Fin.append_right]
      exact F.volume_ne_zero _ x.property.2 j

private def mapFromGraph {Q R : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc S_base Q)
    (F : Q.Carrier → R.Carrier)
    (hF : GammaGroundDefinable ambient.hc S_base (Q.prod R) {z | z.1 ∈ D.carrier ∧ F z.1 = z.2}) :
    GammaGroundMap D (groundUniv R) := by
  refine ⟨fun x => ⟨F x.val, Set.mem_univ _⟩, hF.congr ?_⟩
  intro z
  exact ⟨fun ⟨hx, he⟩ => ⟨⟨z.1, hx⟩, rfl, he⟩, fun ⟨x, hx, he⟩ => ⟨hx ▸ x.property, hx ▸ he⟩⟩

private abbrev replacePair (g f : GammaGroundMap A
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) (x : A) : Fin 2 → VFU :=
  ![(g x).val 0, (f x).val 0]

private theorem mem_exactFibres (z : (paramMixedSpace 2 n 0).Carrier) :
    z ∈ (exactFibres A g f).carrier ↔ ∃ x : A, z = (replacePair g f x, x.val) := by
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

/-- The new lift presents the same piece if its representatives uniquely restore the original
pair over each leading label. -/
private theorem volume_presentation {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    {k : ℕ} (hT : T.carrier ⊆ Ω.carrier) (R : GammaGroundMap T (groundUniv (rawRVSpace k)))
    (hR : R.FiniteFibres) (hRn : ∀ (uw : T) i, (R uw).val i ≠ 0)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (Q : (Fin 2 → VFU) → Prop)
    (hmem : ∀ x : A, x.val ∈ D.carrier ↔ replaceRVPair (replacePair g f x) ∈ T.carrier ∧ Q (replacePair g f x))
    (J : (Fin 2 → VFU) → (Fin k → VFU))
    (H : GammaGroundMap D (groundUniv (rawVFSpace k)))
    (hH : ∀ x : D, (H x).val = J (replacePair g f ⟨x.val, hD x.property⟩))
    (hJ : ∀ (uw : T) ab, replaceRVPair ab = uw.val → Q ab → DiamondIntegral.Section2.tupleRV 𝕌 (J ab) = (R uw).val)
    (hrestore : ∀ (uw : T) az, DiamondIntegral.Section2.tupleRV 𝕌 az = (R uw).val →
      ∃! ab, replaceRVPair ab = uw.val ∧ Q ab ∧ J ab = az) :
    VolObj (vfSetObject D) = ∑ ν,
      ThetaEquiv (Eb S_context (rvModPClass (presentationObject U ν T hT R hR hRn))) := by
  let abD : GammaGroundMap D (groundUniv (rawVFSpace 2)) :=
    (pairVF (extendMap g) (extendMap f)).restrict hD
  have habD (x : D) : (abD x).val = replacePair g f ⟨x.val, hD x.property⟩ := by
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
      have he : (E y).val = (replacePair g f a, x) := Prod.ext (habD y) rfl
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
          Fin.append (replaceRVPair (e x).val.1) (p.map (e x).val).2.2) := by
      change (Fin.append (H ⟨x.val, hsub ν x.property⟩).val _, _) = _
      rw [hH, ← habD ⟨x.val, hsub ν x.property⟩]
      rfl
    have he (x : piece ν) : (e x).val = (replacePair g f ⟨x.val, hD (hsub ν x.property)⟩, x.val) :=
      Prod.ext (habD _) rfl
    have hm (x : piece ν) : replaceRVPair (e x).val.1 ∈ T.carrier ∧ Q (e x).val.1 := by
      rw [he]
      exact (hmem _).mp (hsub ν x.property)
    have hInto (x : piece ν) : (φ x).val ∈ (liftRV (X ν)).domain.carrier := by
      rw [hφ]
      let ab := (e x).val.1
      let w := p.map (e x).val
      let uw : T := ⟨replaceRVPair ab, (hm x).1⟩
      have hfst : w.1 = ab := p.map_fst _ (e x).property
      have hl : (ab, w.2.2) ∈ F.domain.carrier ∧
          F.volume (ab, w.2.2) = DiamondIntegral.Section2.tupleRV 𝕌 w.2.1 := by
        have hw : w ∈ F.liftCarrier := p.map_image ▸ Set.mem_image_of_mem p.map (e x).property
        change (w.1, w.2.2) ∈ F.domain.carrier ∧ _ at hw
        rwa [hfst] at hw
      have hr : replaceRVPair ab = replaceRVPair (representative uw.val) := (representative_rv _).symm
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
      let uw : T := ⟨replaceRVPair (e x).val.1, (hm x).1⟩
      obtain ⟨ab, _, hab⟩ := hrestore uw (J (e x).val.1) (hJ uw _ rfl (hm x).2)
      have hEq := (hab _ ⟨rfl, (hm x).2, rfl⟩).trans (hab _ ⟨hr.symm, (hm x').2, hj.symm⟩).symm
      have hp' := Prod.ext ((p.map_fst _ (e x).property).trans
        (hEq.trans (p.map_fst _ (e x').property).symm)) (Prod.ext hy hξ)
      exact Subtype.ext (congrArg Prod.snd (p.map_injOn (e x).property (e x').property hp'))
    · rintro ⟨z, v, hv, hvol⟩
      let uw : T := ⟨v.val ∘ Fin.castAdd l, v.property.1⟩
      let t := v.val ∘ Fin.natAdd 2
      let az := z.1 ∘ Fin.castAdd j
      let y₀ := z.1 ∘ Fin.natAdd k
      change Fin.append (R uw).val (F.volume (representative uw.val, t)) = _ at hvol
      have hvol' : Fin.append (R uw).val (F.volume (representative uw.val, t)) =
          Fin.append (DiamondIntegral.Section2.tupleRV 𝕌 az) (DiamondIntegral.Section2.tupleRV 𝕌 y₀) := by
        have hs : Fin.append az y₀ = z.1 := append_left_right _
        exact hvol.trans ((congrArg (DiamondIntegral.Section2.tupleRV 𝕌) hs.symm).trans (tupleRV_append az y₀))
      obtain ⟨hAz, hY⟩ := append_eq hvol'
      obtain ⟨ab, ⟨hAb, hQ, hJab⟩, _⟩ := hrestore uw az hAz.symm
      have hRV : replaceRVPair ab = replaceRVPair (representative uw.val) := hAb.trans (representative_rv _).symm
      have hΩ : replaceRVPair ab ∈ Ω.carrier := by rw [hAb]; exact hT uw.property
      have hdom := (U.uniform_domain ν ab (representative uw.val) hRV hΩ t).mpr v.property.2
      have hl : (ab, (y₀, t)) ∈ F.liftCarrier := ⟨hdom,
        (U.uniform_volume ν ab (representative uw.val) hRV hΩ t hdom).trans hY⟩
      obtain ⟨w, hw, hwmap⟩ := p.map_image.symm ▸ hl
      obtain ⟨x, hx⟩ := (mem_exactFibres w).mp (p.piece_subset hw)
      have hwab : w.1 = ab := (p.map_fst w hw).symm.trans (congrArg Prod.fst hwmap)
      have hAbx : replacePair g f x = ab := (congrArg Prod.fst hx).symm.trans hwab
      have hxD : x.val ∈ D.carrier := (hmem x).mpr (by rw [hAbx, hAb]; exact ⟨uw.property, hQ⟩)
      let xD : D := ⟨x.val, hxD⟩
      have hxP : x.val ∈ (piece ν).carrier := (hpiece ν xD).mpr (by
        have hED' : (E xD).val = (replacePair g f x, x.val) := Prod.ext (habD xD) rfl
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

/-! ### Recovering the first representative -/

private abbrev replacementValuation : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem replacement_hensel_near_one {r : ℕ} (hr : r ≠ 0) {d : VFU}
    (hd : replacementValuation (d - 1) < 1) :
    ∃! y : VFU, replacementValuation (y - 1) < 1 ∧ y ^ r = d := by
  let v := replacementValuation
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

private theorem replacement_root_of_rv_pow {r : ℕ} (hr : r ≠ 0) {w : RV0U}
    (hw : w ≠ 0) {d : VFU} (hd : rvU d = w ^ r) :
    ∃! b : VFU, rvU b = w ∧ b ^ r = d := by
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ replacementValuation (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers replacementValuation Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one replacementValuation x
  obtain ⟨b₀, hb₀⟩ := DiamondIntegral.Section2.rv_surjective w
  have hb₀' : ν b₀ = w := hb₀
  have hb₀nz : b₀ ≠ 0 := by
    intro hz
    apply hw
    rw [← hb₀', hz, map_zero]
  have hR : ν (d / b₀ ^ r) = ν 1 := by
    rw [map_div₀, map_pow, hb₀', show ν d = w ^ r from hd, map_one, div_self (pow_ne_zero _ hw)]
  obtain ⟨y, hy, hunique⟩ := replacement_hensel_near_one hr ((hRV _).mp hR)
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

private theorem replacement_rv_pow_finite {r : ℕ} (hr : r ≠ 0) (v : RV0U) :
    {w : RV0U | w ^ r = v}.Finite := by
  obtain ⟨d, hd⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) v
  let roots : Finset VFU := Polynomial.nthRootsFinset r d
  refine ((roots.finite_toSet.image rvU).insert 0).subset ?_
  intro w hw
  by_cases hw0 : w = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hw0)
  · obtain ⟨b, ⟨hb, hpow⟩, _⟩ := replacement_root_of_rv_pow hr hw0 (hd.trans hw.symm)
    exact Set.mem_insert_iff.mpr (Or.inr ⟨b, (Polynomial.mem_nthRootsFinset
      (Nat.pos_of_ne_zero hr) d).mpr hpow, hb⟩)

private def replaceSecondRV
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)) :
    GammaGroundMap T (groundUniv (rawRVSpace 1)) :=
  GammaGroundMap.ofGlobal _ _ (rvSelectCoordinates (fun _ : Fin 1 => (1 : Fin 2)) _)
    (fun _ => Set.mem_univ _)

private theorem replaceSecondRV_finite
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)}
    {N M : ℕ} (hN : N ≠ 0) (hpow : ∀ uw : T, uw.val 0 ^ N = rvNeg (uw.val 1 ^ M)) :
    (replaceSecondRV T).FiniteFibres := by
  intro s
  have hsecond (uw : T) (h : replaceSecondRV T uw = s) : uw.val 1 = s.val 0 :=
    congrArg (fun z : groundUniv (rawRVSpace 1) => z.val 0) h
  let first (uw : T) := uw.val 0
  apply Set.Finite.of_finite_image (f := first) _ ?_
  · refine (replacement_rv_pow_finite hN (rvNeg (s.val 0 ^ M))).subset ?_
    rintro _ ⟨uw, h, rfl⟩
    change uw.val 0 ^ N = rvNeg (s.val 0 ^ M)
    rw [← hsecond uw h]
    exact hpow uw
  · intro uw hu vw hv he
    apply Subtype.ext
    funext j
    fin_cases j
    · exact he
    · exact (hsecond uw hu).trans (hsecond vw hv).symm

/-- If the equation fixes the first representative over each label and second representative,
both lifts have the same volume. -/
private theorem volume_eq_of_drop_first
    {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier)
    (hTn : ∀ uw : T, ∀ j, uw.val j ≠ 0) (hR : (replaceSecondRV T).FiniteFibres)
    (D E : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (hE : E.carrier ⊆ A.carrier)
    (Q : (Fin 2 → VFU) → Prop)
    (hmemD : ∀ x : A, x.val ∈ D.carrier ↔ replaceRVPair (replacePair g f x) ∈ T.carrier)
    (hmemE : ∀ x : A, x.val ∈ E.carrier ↔
      replaceRVPair (replacePair g f x) ∈ T.carrier ∧ Q (replacePair g f x))
    (hsolve : ∀ (uw : T) (b : VFU), rvU b = uw.val 1 →
      ∃! a : VFU, rvU a = uw.val 0 ∧ Q ![a, b]) :
    VolObj (vfSetObject D) = VolObj (vfSetObject E) := by
  let R : GammaGroundMap T (groundUniv (rawRVSpace 2)) := (GammaGroundMap.id T).toUniv
  have hRf : R.FiniteFibres := by
    intro s
    have hinj : Function.Injective R := fun _ _ he =>
      Subtype.ext (congrArg (fun z : groundUniv (rawRVSpace 2) => z.val) he)
    apply Set.Finite.of_finite_image (f := R) _ hinj.injOn
    exact (Set.finite_singleton s).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  let H := (pairVF (extendMap g) (extendMap f)).restrict hD
  have hfull := volume_presentation U T hT R hRf hTn D hD (fun _ => True)
    (fun x => (hmemD x).trans ⟨fun h => ⟨h, trivial⟩, And.left⟩) id H
    (fun x => by funext j; fin_cases j <;> rfl)
    (fun _ _ hab _ => hab)
    (fun _ ab hab => ⟨ab, ⟨hab, trivial, rfl⟩, fun _ h => h.2.2⟩)
  let J (ab : Fin 2 → VFU) : Fin 1 → VFU := fun _ => ab 1
  have hJ (uw : T) ab (hab : replaceRVPair ab = uw.val) :
      DiamondIntegral.Section2.tupleRV 𝕌 (J ab) = (replaceSecondRV T uw).val :=
    funext fun _ => congrFun hab 1
  have hrestore (uw : T) (bz : Fin 1 → VFU)
      (hbz : DiamondIntegral.Section2.tupleRV 𝕌 bz = (replaceSecondRV T uw).val) :
      ∃! ab, replaceRVPair ab = uw.val ∧ Q ab ∧ J ab = bz := by
    have hb : rvU (bz 0) = uw.val 1 := congrFun hbz 0
    obtain ⟨a, ⟨ha, hQ⟩, huniq⟩ := hsolve uw (bz 0) hb
    refine ⟨![a, bz 0], ⟨?_, hQ, ?_⟩, ?_⟩
    · funext j
      fin_cases j
      · exact ha
      · exact hb
    · funext j
      fin_cases j
      rfl
    · intro ab hab
      have h1 : ab 1 = bz 0 := congrFun hab.2.2 0
      have heta : (![ab 0, bz 0] : Fin 2 → VFU) = ab := by
        funext j
        fin_cases j
        · rfl
        · exact h1.symm
      have h0 := huniq (ab 0) ⟨congrFun hab.1 0, heta.symm ▸ hab.2.1⟩
      funext j
      fin_cases j
      · exact h0
      · exact h1
  have hsmall := volume_presentation U T hT (replaceSecondRV T) hR
    (fun uw _ => hTn uw 1) E hE Q hmemE J ((extendMap f).restrict hE)
    (fun _ => by funext j; fin_cases j; rfl) (fun uw ab hab _ => hJ uw ab hab) hrestore
  rw [hfull, hsmall]
  refine Finset.sum_congr rfl fun ν _ => ?_
  apply congrArg (fun v => ThetaEquiv v)
  exact Eb_depends_only_on_domain S_context
    (presentationObject U ν T hT R hRf hTn)
    (presentationObject U ν T hT (replaceSecondRV T) hR (fun uw _ => hTn uw 1))
    (GammaGroundBijection.ofCarrierEq rfl)

private theorem replace_value_lt_iff (x y : VFU) :
    Values.vfValueHom x < Values.vfValueHom y ↔
      Values.presentationValuation y < Values.presentationValuation x := by
  simpa only [not_le] using
    (not_congr ((Values.vf_pred_iff_gamma_le x y).symm.trans (Values.presentation_compatible x y)))

private theorem replace_slice_positive (k : ℕ+) (b : VFU) (hb : rvU (b ^ (k : ℕ)) = rvU tElem) :
    b ≠ 0 ∧ 1 < Values.vfValueHom b := by
  have hval : Values.vfValueHom (b ^ (k : ℕ)) = tVal.val := congrArg Values.vrv hb
  have hpos : (1 : Values.GammaTop (M := 𝕌)) < tVal.val :=
    DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow k.ne_zero, map_zero, ← Values.infinity_eq_zero] at hval
    exact tVal.property hval.symm
  refine ⟨hb0, (one_lt_pow_iff k.ne_zero).mp ?_⟩
  rwa [← map_pow, hval]

private theorem replace_rv_powSum {m : ℕ → ℕ+} {ℓ i : ℕ}
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hi : 3 ≤ i) (hiℓ : i ≤ ℓ)
    {b : VFU} (hb0 : b ≠ 0) (hb : 1 < Values.vfValueHom b) :
    rvU (∑ j ∈ Finset.Icc 2 (i - 1), b ^ (m j : ℕ)) = rvU (b ^ (m 2 : ℕ)) := by
  let v := Values.presentationValuation (M := 𝕌)
  let s : Finset ℕ := Finset.Icc 2 (i - 1)
  have h2 : 2 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hclose : v (∑ j ∈ s.erase 2, b ^ (m j : ℕ)) < v (b ^ (m 2 : ℕ)) := by
    apply v.map_sum_lt ((map_ne_zero v).mpr (pow_ne_zero _ hb0))
    intro j hj
    have hj' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
    have hj2 : 2 < j := by
      have hne := Finset.ne_of_mem_erase hj
      omega
    have he : (m 2 : ℕ) < (m j : ℕ) :=
      hm ⟨le_rfl, by omega⟩ ⟨hj'.1, by omega⟩ hj2
    have hvb : v b < 1 := by
      rw [← v.map_one]
      apply (replace_value_lt_iff (1 : VFU) b).mp
      simpa only [map_one] using hb
    rw [map_pow, map_pow]
    exact pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hb0)) hvb he
  have hsplit : b ^ (m 2 : ℕ) + (∑ j ∈ s.erase 2, b ^ (m j : ℕ)) = ∑ j ∈ s, b ^ (m j : ℕ) :=
    Finset.add_sum_erase s (fun j => b ^ (m j : ℕ)) h2
  have hbpow : b ^ (m 2 : ℕ) ≠ 0 := pow_ne_zero _ hb0
  let x : VFU := ∑ j ∈ s, b ^ (m j : ℕ)
  let y : VFU := b ^ (m 2 : ℕ)
  have hne : y.val ≠ (0 : VFU).val := fun h => hbpow (Subtype.ext h)
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y
  apply Subtype.ext
  apply (CanonicalRV.encoded_eq_iff_close x.property y.property hne).mpr
  change ¬ VFValued.predV y (x - y)
  rw [Values.presentation_compatible, not_le]
  have hsub : x - y = ∑ j ∈ s.erase 2, b ^ (m j : ℕ) := by
    rw [show x = y + _ from hsplit.symm, add_sub_cancel_left]
  rw [hsub]
  exact hclose

private theorem replace_rv_neg_powSum {m : ℕ → ℕ+} {ℓ i : ℕ}
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hi : 3 ≤ i) (hiℓ : i ≤ ℓ)
    {b : VFU} (hb0 : b ≠ 0) (hb : 1 < Values.vfValueHom b) :
    rvU (-(∑ j ∈ Finset.Icc 2 (i - 1), b ^ (m j : ℕ))) = rvNeg (rvU (b ^ (m 2 : ℕ))) :=
  (rvNeg_rv _).symm.trans (congrArg rvNeg (replace_rv_powSum hm hi hiℓ hb0 hb))

private theorem replace_zero_antidiag {m : ℕ → ℕ+} {ℓ i : ℕ}
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hi : 3 ≤ i) (hiℓ : i ≤ ℓ)
    (N : ℕ+) {a b : VFU} (ht : rvU (b ^ (m i : ℕ)) = rvU tElem)
    (hzero : a ^ (N : ℕ) + ∑ j ∈ Finset.Icc 2 (i - 1), b ^ (m j : ℕ) = 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ rvU (a ^ (N : ℕ)) = rvNeg (rvU (b ^ (m 2 : ℕ))) := by
  obtain ⟨hb0, hb⟩ := replace_slice_positive (m i) b ht
  have hp := congrArg rvU (eq_neg_of_add_eq_zero_left hzero)
  rw [replace_rv_neg_powSum hm hi hiℓ hb0 hb] at hp
  refine ⟨?_, hb0, hp⟩
  intro ha
  rw [ha, zero_pow N.ne_zero] at hp
  have hrv : rvU (-(b ^ (m 2 : ℕ))) ≠ 0 :=
    (RVOperations.rv_ne_zero _).mpr (neg_ne_zero.mpr (pow_ne_zero _ hb0))
  exact hrv ((rvNeg_rv _).symm.trans (hp.symm.trans RVOperations.rv_zero))

private theorem replace_rv_pow (a : VFU) (k : ℕ) : rvU (a ^ k) = rvU a ^ k :=
  map_pow (RVOperations.rvHom (M := 𝕌)) a k

private theorem replace_rv_neg_one_sq : rvU (-1 : VFU) * rvU (-1 : VFU) = 1 := by
  change RVOperations.rvHom (-1 : VFU) * RVOperations.rvHom (-1 : VFU) = 1
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

private theorem replace_antidiag_of_omega (N M : ℕ+) {c : ℂ}
    (hc : c ∈ negOneRoots (Nat.gcd N M)) {uw : Fin 2 → RV0U}
    (huw : uw ∈ omegaSet ((N : ℚ) / M) c) :
    uw 0 ^ (N : ℕ) = rvNeg (uw 1 ^ (M : ℕ)) := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hcd : c ^ d = -1 := by
    change c ∈ negOneRoots d at hc
    simpa only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd] using hc
  have hpow := congrArg (fun x : RV0U => x ^ d) huw.2
  change (uw 1 ^ q.den) ^ d = (rvU (cVF c) * uw 0 ^ q.num.natAbs) ^ d at hpow
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  have hscal : rvU (cVF c) ^ d = rvU (-1 : VFU) := by
    change RVOperations.rvHom (C c) ^ d = RVOperations.rvHom (-1 : VFU)
    rw [← map_pow, ← map_pow, hcd, map_neg C, map_one C]
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm q.den d, Nat.mul_comm q.num.natAbs d,
    show d * q.den = M from slope_den N M, show d * q.num.natAbs = N from slope_num N M,
    hscal] at hpow
  change uw 0 ^ (N : ℕ) = rvU (-1 : VFU) * uw 1 ^ (M : ℕ)
  rw [hpow, ← mul_assoc, replace_rv_neg_one_sq, one_mul]

private theorem replace_negOneRoot_of_pow {d : ℕ} (hd : 0 < d) {z : RV0U}
    (hz : z ≠ 0) (hpow : z ^ d = rvU (-1 : VFU)) :
    ∃ c ∈ negOneRoots d, z = rvU (cVF c) := by
  obtain ⟨a, ha, _⟩ := replacement_root_of_rv_pow hd.ne' hz hpow.symm
  let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  let P : Polynomial ℂ := Polynomial.X ^ d + 1
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [P, zero_pow hd.ne'] at h0
  have haroot : (P.map C).IsRoot a := by
    simp [Polynomial.IsRoot.def, P, ha.2]
  have hamem := (Polynomial.mem_roots (Polynomial.map_ne_zero hP)).mpr haroot
  rw [(IsAlgClosed.splits P).roots_map C, Multiset.mem_map] at hamem
  obtain ⟨c, hc, hca⟩ := hamem
  have hcr := (Polynomial.mem_roots hP).mp hc
  have hcd : c ^ d = -1 := by
    simpa [Polynomial.IsRoot.def, P, eq_neg_iff_add_eq_zero] using hcr
  refine ⟨c, ?_, ha.1.symm.trans (congrArg rvU hca.symm)⟩
  simpa only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd] using hcd

private theorem replace_rv_pow_pos_iff (u : RV0U) (k : ℕ+) :
    1 < Values.vrv (u ^ (k : ℕ)) ↔ 1 < Values.vrv u := by
  change 1 < RVOperations.vrvHom (u ^ (k : ℕ)) ↔ 1 < RVOperations.vrvHom u
  rw [map_pow, one_lt_pow_iff k.ne_zero]

private theorem replace_omega_of_antidiag (N M : ℕ+) {uw : Fin 2 → RV0U}
    (hu : uw 0 ≠ 0) (hw : uw 1 ≠ 0) (hwpos : 1 < Values.vrv (uw 1))
    (hanti : uw 0 ^ (N : ℕ) = rvNeg (uw 1 ^ (M : ℕ))) :
    ∃ c ∈ negOneRoots (Nat.gcd N M), uw ∈ omegaSet ((N : ℚ) / M) c := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  let z := uw 1 ^ q.den / uw 0 ^ q.num.natAbs
  have hzn : z ≠ 0 := div_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ hu)
  have hzd : z ^ d = uw 1 ^ (M : ℕ) / uw 0 ^ (N : ℕ) := by
    rw [show z = _ from rfl, div_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm q.den d, Nat.mul_comm q.num.natAbs d,
      show d * q.den = M from slope_den N M, show d * q.num.natAbs = N from slope_num N M]
  have hanti' : uw 0 ^ (N : ℕ) = rvU (-1 : VFU) * uw 1 ^ (M : ℕ) := hanti
  have hneg : z ^ d = rvU (-1 : VFU) := by
    rw [hzd, div_eq_iff (pow_ne_zero _ hu), hanti', ← mul_assoc, replace_rv_neg_one_sq, one_mul]
  have hnegval : Values.vrv (rvU (-1 : VFU)) = 1 := by
    change Values.vfValueHom (-1 : VFU) = 1
    let C := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
    have h : C (-1) = (-1 : VFU) := by rw [map_neg, map_one]
    rw [← h]
    exact DiamondIntegral.Section8.Milnor.complex_value ambient (-1) (neg_ne_zero.mpr one_ne_zero)
  have hval : Values.vrv (uw 0 ^ (N : ℕ)) = Values.vrv (uw 1 ^ (M : ℕ)) := by
    rw [hanti', RVOperations.vrv_mul, hnegval, one_mul]
  have hupos : 1 < Values.vrv (uw 0) :=
    (replace_rv_pow_pos_iff (uw 0) N).mp
      (hval.symm ▸ (replace_rv_pow_pos_iff (uw 1) M).mpr hwpos)
  obtain ⟨c, hc, hzc⟩ := replace_negOneRoot_of_pow (Nat.gcd_pos_of_pos_left _ N.pos) hzn hneg
  refine ⟨c, hc, ⟨?_, (div_eq_iff (pow_ne_zero _ hu)).mp hzc⟩⟩
  intro j
  fin_cases j
  · exact ⟨hu, hupos⟩
  · exact ⟨hw, hwpos⟩

private theorem replace_restore_first {m : ℕ → ℕ+} {ℓ i : ℕ}
    (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (hi : 3 ≤ i) (hiℓ : i ≤ ℓ)
    (N : ℕ+) {u w : RV0U} (hu : u ≠ 0) (ht : w ^ (m i : ℕ) = rvU tElem)
    (hpow : u ^ (N : ℕ) = rvNeg (w ^ (m 2 : ℕ)))
    (b : VFU) (hb : rvU b = w) :
    ∃! a : VFU, rvU a = u ∧ a ^ (N : ℕ) + ∑ j ∈ Finset.Icc 2 (i - 1), b ^ (m j : ℕ) = 0 := by
  have hp (k : ℕ) : rvU (b ^ k) = w ^ k :=
    (replace_rv_pow b k).trans (congrArg (· ^ k) hb)
  obtain ⟨hb0, hbpos⟩ := replace_slice_positive (m i) b ((hp _).trans ht)
  have hrv : rvU (-(∑ j ∈ Finset.Icc 2 (i - 1), b ^ (m j : ℕ))) = u ^ (N : ℕ) :=
    (replace_rv_neg_powSum hm hi hiℓ hb0 hbpos).trans ((congrArg rvNeg (hp _)).trans hpow.symm)
  obtain ⟨a, ⟨ha, heq⟩, huniq⟩ := replacement_root_of_rv_pow N.ne_zero hu hrv
  refine ⟨a, ⟨ha, ?_⟩, fun a' ha' => huniq a' ⟨ha'.1, eq_neg_of_add_eq_zero_left ha'.2⟩⟩
  rw [heq, neg_add_cancel]

/-! ### Definable slices and their volume partition -/

private theorem replacePowerLabel_definable (k : ℕ) :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 2)
      {uw | uw 1 ^ k = rvU tElem} := by
  let e : Fin 2 → ℤ := ![0, (k : ℤ)]
  let F : (Fin 2 → 𝕌) → 𝕌 := (rvIntegerMonomialTerm e).realize
  have hF : S_base.real.DefinableFun LRV F :=
    Set.DefinableFun.of_empty (rvIntegerMonomialTerm e).definableFun_realize
  have ht : S_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => iRv tElem.val) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show S_base.real.DefinableMap LRV (fun _ : Fin 2 → 𝕌 => ![tElem.val]) from by
        intro i
        fin_cases i
        exact LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient))
  have hFval (uw : Fin 2 → RV0U) : F (rvValues uw) = (uw 1 ^ k).val := by
    simpa only [F, e, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast,
      zpow_zero, one_mul] using rvIntegerMonomialTerm_realize e uw
  let Q := rawRVSpace (M := 𝕌) 2
  apply GammaGroundDefinable.of_real
  change S_base.real.Definable LRV (Q.preimage {uw | uw 1 ^ k = rvU tElem})
  convert (Q.definable_domain S_base.real).inter (hF.ofPred_eq ht) using 1
  ext z
  change (∃ hz : z ∈ Q.domain, Q.decode ⟨z, hz⟩ 1 ^ k = rvU tElem) ↔
    z ∈ Q.domain ∧ F z = iRv tElem.val
  have hdecode (hz : z ∈ Q.domain) :
      Q.decode ⟨z, hz⟩ 1 ^ k = rvU tElem ↔ F z = iRv tElem.val := by
    have h := hFval (Q.decode ⟨z, hz⟩)
    rw [rvValues_decode] at h
    change F z = _ at h
    rw [h]
    exact Subtype.ext_iff
  exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mpr h⟩⟩

private def replaceLabelSet (q : ℚ) (c : ℂ) (k : ℕ) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  ⟨{uw | uw ∈ omegaSet q c ∧ uw 1 ^ k = rvU tElem},
    (overGround (omegaSetDef q c)).definable.inter (replacePowerLabel_definable k)⟩

private theorem mem_replaceLabelSet (q : ℚ) (c : ℂ) (k : ℕ) (ab : Fin 2 → VFU) :
    replaceRVPair ab ∈ (replaceLabelSet q c k).carrier ↔
      replaceRVPair ab ∈ omegaSet q c ∧ rvU (ab 1 ^ k) = rvU tElem := by
  change (replaceRVPair ab ∈ omegaSet q c ∧ (RVOperations.rvHom (M := 𝕌) (ab 1)) ^ k = rvU tElem) ↔ _
  rw [← map_pow]
  rfl

private def replaceSlice (f : GammaGroundMap A
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (k : ℕ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 D)) ((vfMapToS (mapCToS0 (powMap f k))).restrict hD)

private theorem replaceSlice_subset
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (hD : D.carrier ⊆ A.carrier) (k : ℕ) :
    (replaceSlice f D hD k).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact hD a.property

private theorem mem_replaceSlice
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (hD : D.carrier ⊆ A.carrier) (k : ℕ) (x : A) :
    x.val ∈ (replaceSlice f D hD k).carrier ↔
      x.val ∈ D.carrier ∧ rvU ((f x).val 0 ^ k) = rvU tElem := by
  constructor
  · rintro ⟨a, ha, hrv⟩
    have he : (⟨a.val, hD a.property⟩ : A) = x := Subtype.ext ha
    change rvU ((f ⟨a.val, hD a.property⟩).val 0 ^ k) = rvU tElem at hrv
    exact ⟨ha ▸ a.property, he ▸ hrv⟩
  · rintro ⟨hx, hrv⟩
    exact ⟨⟨x.val, hx⟩, rfl, hrv⟩

private abbrev replaceASlice (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :=
  replaceSlice f (antidiagSet A g f N (m 2)) (antidiagSet_subset A g f N (m 2)) (m i)

private abbrev replaceLSlice (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :=
  replaceSlice f (zeroLocusC A (hMap g f N m (i - 1)))
    (zeroLocusC_subset A (hMap g f N m (i - 1))) (m i)

private theorem aClass_replaceSlice (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    aClass A g f N m i = VolObj (vfSetObject (replaceASlice A g f N m i)) := by
  rfl

private theorem lClass_replaceSlice (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) :
    lClass A g f N m i = VolObj (vfSetObject (replaceLSlice A g f N m i)) := by
  rfl

private theorem mem_replaceASlice (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) (x : A) :
    x.val ∈ (replaceASlice A g f N m i).carrier ↔
      (g x).val 0 ≠ 0 ∧ (f x).val 0 ≠ 0 ∧
      rvU ((g x).val 0 ^ N) = rvNeg (rvU ((f x).val 0 ^ (m 2 : ℕ))) ∧
      rvU ((f x).val 0 ^ (m i : ℕ)) = rvU tElem := by
  rw [mem_replaceSlice]
  constructor
  · rintro ⟨⟨y, hy, hg, hf, he⟩, ht⟩
    have e : y = x := Subtype.ext hy
    subst e
    exact ⟨hg, hf, he, ht⟩
  · rintro ⟨hg, hf, he, ht⟩
    exact ⟨⟨x, rfl, hg, hf, he⟩, ht⟩

private theorem mem_replaceLSlice (N : ℕ) (m : ℕ → ℕ+) (i : ℕ) (x : A) :
    x.val ∈ (replaceLSlice A g f N m i).carrier ↔
      (g x).val 0 ^ N + ∑ j ∈ Finset.Icc 2 (i - 1), (f x).val 0 ^ (m j : ℕ) = 0 ∧
      rvU ((f x).val 0 ^ (m i : ℕ)) = rvU tElem := by
  rw [mem_replaceSlice]
  constructor
  · rintro ⟨⟨y, hy, he⟩, ht⟩
    have e : y = x := Subtype.ext hy
    subst e
    rw [hMap_apply] at he
    exact ⟨he, ht⟩
  · rintro ⟨he, ht⟩
    exact ⟨⟨x, rfl, (hMap_apply _ _ _ _ _ _).trans he⟩, ht⟩

private def replaceLeadingMap (g f : GammaGroundMap A
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap (overGround A) (groundUniv (rawRVSpace (M := 𝕌) 2)) :=
  (globalMap (universalTupleRVMap S_base.real 2)).comp (pairVF (extendMap g) (extendMap f))

private theorem replaceLeadingMap_val (x : overGround A) :
    (replaceLeadingMap g f x).val = replaceRVPair (replacePair g f ⟨x.val, x.property⟩) := by
  funext i
  fin_cases i <;> rfl

private def replacePiece (g f : GammaGroundMap A
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  ((replaceLeadingMap g f).restrict hD).preimage T

private theorem replacePiece_subset
    {D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (hD : D.carrier ⊆ A.carrier) (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)) :
    (replacePiece g f D hD T).carrier ⊆ D.carrier :=
  ((replaceLeadingMap g f).restrict hD).preimage_subset T

private theorem mem_replacePiece
    {D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (hD : D.carrier ⊆ A.carrier) (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (x : A) :
    x.val ∈ (replacePiece g f D hD T).carrier ↔
      x.val ∈ D.carrier ∧ replaceRVPair (replacePair g f x) ∈ T.carrier := by
  constructor
  · rintro ⟨y, hy, h⟩
    change (replaceLeadingMap g f ⟨y.val, hD y.property⟩).val ∈ T.carrier at h
    rw [replaceLeadingMap_val] at h
    have e : (⟨y.val, hD y.property⟩ : A) = x := Subtype.ext hy
    exact ⟨hy ▸ y.property, e ▸ h⟩
  · rintro ⟨hx, h⟩
    refine ⟨⟨x.val, hx⟩, rfl, ?_⟩
    change (replaceLeadingMap g f ⟨x.val, hD hx⟩).val ∈ T.carrier
    rw [replaceLeadingMap_val]
    exact h

private theorem replaceVol_eq_sum
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (q : ℚ) (hq : 0 < q) (k : ℕ) (R : Finset ℂ)
    (hcov : ∀ x : A, x.val ∈ D.carrier →
      ∃ c : R, replaceRVPair (replacePair g f x) ∈ (replaceLabelSet q c k).carrier) :
    VolObj (vfSetObject D) =
      ∑ c : R, VolObj (vfSetObject (replacePiece g f D hD (replaceLabelSet q c k))) := by
  let pieces (c : R) := replacePiece g f D hD (replaceLabelSet q c k)
  have hd (c c' : R) (hcc' : c ≠ c') : Disjoint (pieces c).carrier (pieces c').carrier := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    let a : A := ⟨x, hD (replacePiece_subset hD (replaceLabelSet q c k) hx)⟩
    have h := ((mem_replacePiece hD (replaceLabelSet q c k) a).mp hx).2
    have h' := ((mem_replacePiece hD (replaceLabelSet q c' k) a).mp hx').2
    exact Set.disjoint_left.mp
      (omegaSet_disjoint hq hq (fun he => hcc' (Subtype.ext (congrArg Prod.snd he)))) h.1 h'.1
  have hc (x) : x ∈ (vfSetObject D).domain.carrier ↔ ∃ c : R, x ∈ (pieces c).carrier := by
    change x ∈ D.carrier ↔ _
    constructor
    · intro hx
      let a : A := ⟨x, hD hx⟩
      obtain ⟨c, hc⟩ := hcov a hx
      exact ⟨c, (mem_replacePiece hD (replaceLabelSet q c k) a).mpr ⟨hx, hc⟩⟩
    · rintro ⟨c, hc⟩
      exact replacePiece_subset hD (replaceLabelSet q c k) hc
  change Vol (nativeVFClass (vfSetObject D)) = _
  rw [nativeVFClass_finite_partition (vfSetObject D) pieces hd hc, map_sum]
  rfl

end

/-- **Lemma 9.3.** Let `M = m_2 < m_3 < … < m_ℓ`, `3 ≤ i ≤ ℓ`, `q = N/M` and `d = gcd(N, M)`. If
`(g, f)` admits a uniform exact presentation on `Ω_{q,c}` for every `c` with `c^d = −1`, then
`A_i = L_i`. -/
theorem lemma_9_3 (N : ℕ+) (m : ℕ → ℕ+) (ℓ : ℕ) (hm : StrictMonoOn m (Set.Icc 2 ℓ)) (i : ℕ)
    (hi : 3 ≤ i) (hiℓ : i ≤ ℓ)
    (hP : ∀ c ∈ negOneRoots (Nat.gcd N (m 2)),
      AdmitsUniformExactPresentation A g f (omegaSetDef ((N : ℚ) / (m 2 : ℚ)) c)) :
    aClass A g f N m i = lClass A g f N m i := by
  let q : ℚ := (N : ℚ) / (m 2 : ℚ)
  let roots := negOneRoots (Nat.gcd N (m 2))
  have hq : 0 < q := by
    dsimp [q]
    positivity
  let Dₐ := replaceASlice A g f N m i
  let Dₗ := replaceLSlice A g f N m i
  have hDₐ : Dₐ.carrier ⊆ A.carrier :=
    replaceSlice_subset (antidiagSet_subset A g f N (m 2)) (m i)
  have hDₗ : Dₗ.carrier ⊆ A.carrier :=
    replaceSlice_subset (zeroLocusC_subset A (hMap g f N m (i - 1))) (m i)
  have hincl (x : A) (hx : x.val ∈ Dₗ.carrier) : x.val ∈ Dₐ.carrier := by
    obtain ⟨hzero, ht⟩ := (mem_replaceLSlice N m i x).mp hx
    obtain ⟨hg, hf, ha⟩ := replace_zero_antidiag hm hi hiℓ N ht hzero
    exact (mem_replaceASlice N m i x).mpr ⟨hg, hf, ha, ht⟩
  have hcovₐ (x : A) (hx : x.val ∈ Dₐ.carrier) :
      ∃ c : roots, replaceRVPair (replacePair g f x) ∈ (replaceLabelSet q c (m i)).carrier := by
    obtain ⟨hg, hf, ha, ht⟩ := (mem_replaceASlice N m i x).mp hx
    have hfpos := (replace_slice_positive (m i) _ ht).2
    rw [replace_rv_pow, replace_rv_pow] at ha
    obtain ⟨c, hc, hΩ⟩ := replace_omega_of_antidiag N (m 2) (uw := replaceRVPair (replacePair g f x))
      ((RVOperations.rv_ne_zero _).mpr hg) ((RVOperations.rv_ne_zero _).mpr hf) hfpos ha
    exact ⟨⟨c, hc⟩, (mem_replaceLabelSet q c (m i) _).mpr ⟨hΩ, ht⟩⟩
  have hcovₗ (x : A) (hx : x.val ∈ Dₗ.carrier) :
      ∃ c : roots, replaceRVPair (replacePair g f x) ∈ (replaceLabelSet q c (m i)).carrier :=
    hcovₐ x (hincl x hx)
  rw [aClass_replaceSlice, lClass_replaceSlice]
  change VolObj (vfSetObject Dₐ) = VolObj (vfSetObject Dₗ)
  rw [replaceVol_eq_sum Dₐ hDₐ q hq (m i) roots hcovₐ,
    replaceVol_eq_sum Dₗ hDₗ q hq (m i) roots hcovₗ]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨U⟩ := hP c c.property
  let T := replaceLabelSet q c (m i)
  let D := replacePiece g f Dₐ hDₐ T
  let E := replacePiece g f Dₗ hDₗ T
  let Q (ab : Fin 2 → VFU) : Prop :=
    ab 0 ^ (N : ℕ) + ∑ j ∈ Finset.Icc 2 (i - 1), ab 1 ^ (m j : ℕ) = 0
  have hT (uw : T) : uw.val 0 ^ (N : ℕ) = rvNeg (uw.val 1 ^ (m 2 : ℕ)) :=
    replace_antidiag_of_omega N (m 2) c.property uw.property.1
  have hTn (uw : T) (j : Fin 2) : uw.val j ≠ 0 := (uw.property.1.1 j).1
  have hmemD (x : A) : x.val ∈ D.carrier ↔ replaceRVPair (replacePair g f x) ∈ T.carrier := by
    change x.val ∈ (replacePiece g f Dₐ hDₐ T).carrier ↔ _
    rw [mem_replacePiece hDₐ T]
    refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
    obtain ⟨hΩ, ht⟩ := (mem_replaceLabelSet q c (m i) _).mp hx
    have hg := (RVOperations.rv_ne_zero ((g x).val 0)).mp (hΩ.1 0).1
    have hf := (RVOperations.rv_ne_zero ((f x).val 0)).mp (hΩ.1 1).1
    refine (mem_replaceASlice N m i x).mpr ⟨hg, hf, ?_, ht⟩
    simpa only [replace_rv_pow, replaceRVPair, replacePair, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hT ⟨_, hx⟩
  have hmemE (x : A) : x.val ∈ E.carrier ↔
      replaceRVPair (replacePair g f x) ∈ T.carrier ∧ Q (replacePair g f x) := by
    change x.val ∈ (replacePiece g f Dₗ hDₗ T).carrier ↔ _
    rw [mem_replacePiece hDₗ T, mem_replaceLSlice]
    refine ⟨fun ⟨⟨hz, _⟩, ht⟩ => ⟨ht, hz⟩, fun ⟨ht, hz⟩ => ⟨⟨hz, ?_⟩, ht⟩⟩
    exact ((mem_replaceLabelSet q c (m i) _).mp ht).2
  exact volume_eq_of_drop_first U T (fun _ hu => hu.1) hTn (replaceSecondRV_finite N.ne_zero hT)
    D E ((replacePiece_subset hDₐ T).trans hDₐ) ((replacePiece_subset hDₗ T).trans hDₗ)
    Q hmemD hmemE
    (fun uw b hb => replace_restore_first hm hi hiℓ N (hTn uw 0) uw.property.2 (hT uw) b hb)

end AllExponent.Section9
