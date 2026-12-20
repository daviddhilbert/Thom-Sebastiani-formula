import AllExponentSection7.Basic
import AllExponentSection7.ConeCharts

/-! # Section 7: the contact class on prepared pieces (Proposition 7.5)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ`, a slope `q = p/r ∈ ℚ⁺` and `c ∈ ℂ^×`,
Lemma 3.2 applied to `{g ≠ 0, 0 < v(U − c) < ∞}` (`contactDomain`) with the leading-term map
`(rv(g), rv(U − c))` (`contactLabels`), followed by Lemma 3.3 over `ℂ`, gives finitely many pieces
`Z_ν × D_ν^♯` (`ConePiece 2`): `Z_ν ⊆ (𝕂^×)^{m_ν}` definable over `ℂ`, `D_ν ⊆ Γ^{k_ν}` a relatively
open rational cone, and two functions `G_ν(z, u) = z^{α_{ν,0}} u^{a_{ν,0}}`,
`H_ν(z, u) = z^{α_{ν,1}} u^{a_{ν,1}}` representing `rv(g)` and `rv(U − c)`.

* `IsConePresentation S ρ P`: the pieces `P ν` present `S` with functions representing `ρ`: for
  every `T ⊆ RV^e` definable over `𝕊`, the volume of `{x ∈ S : ρ(x) ∈ T}` is the sum over `ν` of
  `Θ 𝔼_b` of `{(z, u) ∈ Z_ν × D_ν^♯ : (F_{ν,j}(z, u))_j ∈ T}`.
* The value functions of `G_ν`, `H_ν` are `α_ν(t) = a_{ν,0} · t` and `e_ν(t) = a_{ν,1} · t`.
  `E_ν(m)` is the class of Corollary 4.3 for the function
  `G_ν^m H_ν = z^{m α_{ν,0} + α_{ν,1}} u^{m a_{ν,0} + a_{ν,1}}`: if `m a_{ν,0} + a_{ν,1} = e a₀`
  with `a₀` primitive, `E_ν(m) = [X_{h,e}] [𝔾_m]^{k_ν − 1}` with `h(z) = z^{m α_{ν,0} + α_{ν,1}}`
  and `X_{h,e} = {(z, c) ∈ Z_ν(ℂ) × ℂ^× : h(z) c^e = 1}` (`contactKummerDomain`).
* `proposition_7_5_a_volume`: a weaker form of Proposition 7.5 (a). There are such pieces,
  independent of `m`, with `C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)` for every
  `m ∈ ℤ⁺` (`ContactFormula`), where the pieces only carry the volume identities of
  `IsConePresentation`.

Proposition 7.5 at the paper's strength, with the pieces given by the definable bijections of
Lemmas 3.2 and 3.3 (`ContactPresentation`), is `proposition_7_5_a` and `proposition_7_5_b` in
`ContactSubdivision`.

The paper's proof uses `v(g) > 0` on the tube (the coefficients `A_j ≥ 0` of `α_ν`); here it is the
hypothesis `hg`. -/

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

/-! ## Pieces `Z × D^♯` with monomial functions, and presentations by them -/

/-- A piece `Z × D^♯` of Lemma 3.3 over `ℂ`: `Z ⊆ (𝕂^×)^m` definable over `ℂ`, a relatively open
rational cone `D ⊆ Γ^k`, and `e` functions `F_j(z, u) = z^{α_j} u^{a_j}` on `Z × D^♯`. -/
structure ConePiece (e : ℕ) where
  /-- The number of residue coordinates `z`. -/
  m : ℕ
  /-- The number of coordinates `u`. -/
  k : ℕ
  /-- `Z ⊆ (𝕂^×)^m`, defined over `ℂ`. -/
  Z : GammaGroundDefSet ambient.hc C_base (rawRVUnitSpace (M := 𝕌) m)
  Z_subset : Z.carrier ⊆ residueTorus m
  /-- The cone `D ⊆ Γ^k`. -/
  D : Set (Fin k → GammaU)
  D_cone : IsRelOpenRatCone D
  /-- The exponents of `z` in the functions. -/
  α : Fin e → Fin m → ℤ
  /-- The exponents of `u` in the functions. -/
  a : Fin e → Fin k → ℤ

namespace ConePiece

variable {e : ℕ} (P : ConePiece e)

/-- The coordinates `z` of a point of `(RV^×)^{m + k}`. -/
def zPart (x : Fin (P.m + P.k) → RVU) : Fin P.m → RVU := x ∘ Fin.castAdd P.k

/-- The coordinates `u` of a point of `(RV^×)^{m + k}`. -/
def uPart (x : Fin (P.m + P.k) → RVU) : Fin P.k → RVU := x ∘ Fin.natAdd P.m

/-- The function `F_j(z, u) = z^{α_j} u^{a_j}`. -/
def coord (j : Fin e) (x : Fin (P.m + P.k) → RVU) : RVU :=
  monomial (P.zPart x) (P.α j) * monomial (P.uPart x) (P.a j)

end ConePiece

/-- The pieces `P ν` present `S ⊆ VF^n` (definable over `ℂ`) with functions representing the
leading-term map `ρ : S → RV^e`: for every `T ⊆ RV^e` and every `D ⊆ VF^n` definable over `𝕊` with
`D = {x ∈ S : ρ(x) ∈ T}`, there are objects `X ν` of `RV[*]` with underlying sets in definable
bijection with `V ν = {(z, u) ∈ Z_ν × D_ν^♯ : (F_{ν,j}(z, u))_j ∈ T}` and
`Vol(D) = ∑_ν Θ 𝔼_b([X ν])`. -/
def IsConePresentation {n e : ℕ} (S : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (ρ : GammaGroundMap S (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) e)))
    {K : ℕ} (P : Fin K → ConePiece e) : Prop :=
  ∀ (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)),
    (∀ x, x ∈ D.carrier ↔ ∃ a : S, a.val = x ∧ (ρ a).val ∈ T.carrier) →
    ∃ (V : ∀ ν, GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) ((P ν).m + (P ν).k)))
      (d : Fin K → ℕ) (X : ∀ ν, RVObjectOver S_base (d ν)),
      (∀ ν, Nonempty (GammaGroundBijection (X ν).domain (V ν))) ∧
      (∀ ν, (V ν).carrier = {x | (P ν).zPart x ∈ (P ν).Z.carrier ∧
        (fun j => vrv ((P ν).uPart x j)) ∈ (P ν).D ∧
        (fun j => ((P ν).coord j x : RV0U)) ∈ T.carrier}) ∧
      VolObj (vfSetObject D) = ∑ ν, ThetaEquiv (Eb S_context (rvModPClass (X ν)))

/-! ## The domain and the leading-term map of Proposition 7.5 -/

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry in
private def vfSubConstMapC (c : ℂ) :
    Map (DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real)
      (DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real) := by
  let P := rawVFSpace (M := 𝕌) 1
  let h (x : P.Carrier) : P.Carrier := fun _ => x 0 - cVF c
  let F (z : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFAdd (z 0) (cVF (-c)).val
  have hF : C_base.real.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfAdd)).comp
      (show C_base.real.DefinableMap LRV (fun z : Fin 1 → 𝕌 => ![z 0, (cVF (-c)).val]) from by
        intro j
        fin_cases j
        · exact Set.DefinableFun.proj LRV
        · exact LRV.definableFun_const _ (DiamondIntegral.Section8.Remark815.CC_complex ambient (-c)))
  have hcode (d : P.domain) : vfValues (h (P.decode d)) = F d.val := by
    funext i
    have hsub : P.decode d 0 - cVF c = P.decode d 0 + cVF (-c) := by
      rw [sub_eq_add_neg, ← map_neg (ambientComplexFieldHom ambient.e)]
    change (P.decode d 0 - cVF c).val = F d.val i
    rw [hsub]
    change iVFAdd (vfValues (P.decode d) 0) (cVF (-c)).val = F d.val i
    rw [vfValues_decode d]
  exact Map.ofCodes _ h F hF
    (fun d => ⟨h (P.decode d), hcode d⟩)
    (fun d => vfValues_injective ((vfValues_decode _).trans (hcode d).symm))

private def pairGShift (q : ℚ) (c : ℂ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2)) :=
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let shift := (GammaGroundMap.ofGlobal V V (vfSubConstMapC c) (fun _ => Set.mem_univ _)).comp
    (ratioMap A g f q)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  append.comp (g.pair shift)

private theorem pairGShift_val (q : ℚ) (c : ℂ) (a : A) :
    (pairGShift A g f q c a).val = ![(g a).val 0, (ratioMap A g f q a).val 0 - cVF c] := by
  funext i
  fin_cases i <;> rfl

open SpecialTransformations.DefinableGeometry in
private theorem vfValues_preimage_definableC {m : ℕ}
    (R : Set (Fin m → 𝕌)) (hR : C_base.real.Definable LRV R) :
    (rawVFSpace (M := 𝕌) m).Definable C_base.real {p | vfValues p ∈ R} := by
  let P := rawVFSpace (M := 𝕌) m
  change C_base.real.Definable LRV (P.preimage {p | vfValues p ∈ R})
  convert (P.definable_domain C_base.real).inter hR using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R at hzR
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z := Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact ⟨hz, hcode ▸ hzR⟩
  · rintro ⟨hz, hzR⟩
    refine ⟨hz, ?_⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z := Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact hcode.symm ▸ hzR

/-- The set `{x ∈ A : g(x) ≠ 0, 0 < v(U(x) − c) < ∞}` is definable over `ℂ`. -/
theorem contactDomain_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (ratioMap A g f q a).val 0 - cVF c ≠ 0 ∧
        1 < Values.vfValueHom ((ratioMap A g f q a).val 0 - cVF c)} := by
  have hzero : C_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => (0 : VFU).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfZero)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 2 → 𝕌 => Fin.elim0) from fun j => j.elim0)
  have h0 : C_base.real.Definable LRV {z : Fin 2 → 𝕌 | z 0 ≠ (0 : VFU).val} :=
    ((Set.DefinableFun.proj LRV (A := C_base.real) (i := (0 : Fin 2))).ofPred_eq hzero).compl
  have h1 : C_base.real.Definable LRV {z : Fin 2 → 𝕌 | z 1 ≠ (0 : VFU).val} :=
    ((Set.DefinableFun.proj LRV (A := C_base.real) (i := (1 : Fin 2))).ofPred_eq hzero).compl
  have hrvOne : C_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => iRVOne) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvOne)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 2 → 𝕌 => Fin.elim0) from fun j => j.elim0)
  have hF : C_base.real.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![iRv (z 1), iRVOne]) := by
    intro j
    fin_cases j
    · exact DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real (1 : Fin 2)
    · exact hrvOne
  have hpos : C_base.real.Definable LRV {z : Fin 2 → 𝕌 | ¬ iLe (iRv (z 1)) iRVOne} :=
    ((raw_le_definable C_base.real).preimage_map hF).compl
  have hR : C_base.real.Definable LRV
      {z : Fin 2 → 𝕌 | z 0 ≠ (0 : VFU).val ∧ z 1 ≠ (0 : VFU).val ∧ ¬ iLe (iRv (z 1)) iRVOne} :=
    h0.inter (h1.inter hpos)
  have hT : GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 2)
      {y : Fin 2 → VFU | y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ 1 < Values.vfValueHom (y 1)} := by
    refine GammaGroundDefinable.of_real ?_
    convert vfValues_preimage_definableC _ hR using 1
    ext y
    change (y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ 1 < Values.vfValueHom (y 1)) ↔
      (y 0).val ≠ (0 : VFU).val ∧ (y 1).val ≠ (0 : VFU).val ∧ ¬ iLe (iRv (y 1).val) iRVOne
    refine and_congr (not_congr Subtype.ext_iff) (and_congr (not_congr Subtype.ext_iff) ?_)
    rw [← RVOperations.one_val (M := 𝕌)]
    change 1 < Values.vfValueHom (y 1) ↔ ¬ iLe (CanonicalRV.encodedRv (y 1)).val (1 : RV0U).val
    rw [← Values.vrv_le_iff, RVOperations.vrv_one, not_le]
    rfl
  apply ((pairGShift A g f q c).definable_preimage hT).congr
  intro x
  change (∃ a : A, a.val = x ∧
      (pairGShift A g f q c a).val 0 ≠ 0 ∧ (pairGShift A g f q c a).val 1 ≠ 0 ∧
      1 < Values.vfValueHom ((pairGShift A g f q c a).val 1)) ↔ _
  simp only [pairGShift_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- The set `{x ∈ A : g(x) ≠ 0, 0 < v(U(x) − c) < ∞}` to which Lemma 3.2 is applied in the proof of
Proposition 7.5. -/
def contactDomain (q : ℚ) (c : ℂ) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (g a).val 0 ≠ 0 ∧ (ratioMap A g f q a).val 0 - cVF c ≠ 0 ∧
    1 < Values.vfValueHom ((ratioMap A g f q a).val 0 - cVF c)}
  definable := contactDomain_definable A g f q c

theorem contactDomain_subset (q : ℚ) (c : ℂ) : (contactDomain A g f q c).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- The graph of `x ↦ (rv(g(x)), rv(U(x) − c))` is definable over `ℂ`. -/
theorem contactLabelsA_graph_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawRVSpace (M := 𝕌) 2))
      {z | ∃ a : A, a.val = z.1 ∧
        ![rvU ((g a).val 0), rvU ((ratioMap A g f q a).val 0 - cVF c)] = z.2} := by
  let rvMap := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2))
    (universalTupleRVMap C_base.real 2) (fun _ => Set.mem_univ _)
  apply ((rvMap.comp (pairGShift A g f q c)).graph_definable).congr
  intro z
  change (∃ a : A, a.val = z.1 ∧ (fun i : Fin 2 => rvU ((pairGShift A g f q c a).val i)) = z.2) ↔ _
  have heq (a : A) :
      (fun i : Fin 2 => rvU ((pairGShift A g f q c a).val i)) =
        ![rvU ((g a).val 0), rvU ((ratioMap A g f q a).val 0 - cVF c)] := by
    funext i
    fin_cases i <;> simp [pairGShift_val]
  simp only [heq]
  rfl

/-- The map `x ↦ (rv(g(x)), rv(U(x) − c)) : A → RV₀²`. -/
def contactLabelsA (q : ℚ) (c : ℂ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) where
  toFun a := ⟨![rvU ((g a).val 0), rvU ((ratioMap A g f q a).val 0 - cVF c)], Set.mem_univ _⟩
  graph_definable := contactLabelsA_graph_definable A g f q c

/-- The leading-term map `(rv(g), rv(U − c))` on `{g ≠ 0, 0 < v(U − c) < ∞}`. -/
def contactLabels (q : ℚ) (c : ℂ) :
    GammaGroundMap (contactDomain A g f q c) (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) :=
  (contactLabelsA A g f q c).restrict (contactDomain_subset A g f q c)

/-! ## The classes `E_ν(m)` and the formula of Proposition 7.5 (a) -/

/-- The domain of `X_{h,e} = {(z, c) ∈ Z(ℂ) × ℂ^× : h(z) c^e = 1}` for the function
`h(z) = z^{m α_0 + α_1}` of `G^m H` on a piece (with `z` written as complex residues through the
Kummer frame `finiteFrame 1 0`, as in Corollary 4.3). -/
def contactKummerDomain (P : ConePiece 2) (m e : ℕ+) {N : ℕ} (hN : N = P.m + 1) : Set (Fin N → ℂ) :=
  {c | (∀ i, c i ≠ 0) ∧ ∃ z ∈ P.Z.carrier,
    (∀ i : Fin P.m, (z i).val.val =
      ambient.e (Sum.inr (finiteFrame 1 0 (fun l => c ((Fin.castAdd 1 l).cast hN.symm)) i))) ∧
    ∃ y : RVU, y.val.val =
        ambient.e (Sum.inr (finiteFrame 1 0 (fun _ : Fin 1 => c ((Fin.last P.m).cast hN.symm)) 0)) ∧
      monomial z ((m : ℤ) • P.α 0 + P.α 1) * y ^ (e : ℕ) = 1}

/-- The formula of Proposition 7.5 (a) for pieces `P`: for every `m ∈ ℤ⁺`,
`C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)`, where `E_ν(m) = [X_{h,e}] [𝔾_m]^{k_ν − 1}`
is the class of Corollary 4.3 for `G_ν^m H_ν`: `m a_{ν,0} + a_{ν,1} = e_ν a₀_ν` with `a₀_ν`
primitive, and `X_{h,e}` has the weights `0` on `z` and `1/e_ν` on `c`. -/
def ContactFormula (q : ℚ) (c : ℂ) {K : ℕ} (P : Fin K → ConePiece 2) : Prop :=
  ∀ (m : ℕ+) (e : Fin K → ℕ+) (a₀ : ∀ ν, Fin (P ν).k → ℤ),
    (∀ ν, (m : ℤ) • (P ν).a 0 + (P ν).a 1 = (e ν : ℤ) • a₀ ν) →
    (∀ ν, IsPrimitiveVector (a₀ ν)) →
    ∀ (X : Fin K → DiagonalConstructible.Object) (hr : ∀ ν, (X ν).arity = (P ν).m + 1),
    (∀ ν j, (X ν).weights (j.cast (hr ν).symm) =
      Fin.append (fun _ : Fin (P ν).m => (0 : ℚ)) (fun _ : Fin 1 => 1 / ((e ν : ℕ) : ℚ)) j) →
    (∀ ν, (X ν).domain = contactKummerDomain (P ν) m (e ν) (hr ν)) →
    contactClass A g f q c m =
      ∑ ν, (chiOf S_base {t ∈ (P ν).D | monomial t ((m : ℤ) • (P ν).a 0 + (P ν).a 1) = ratVal 1} :
          KMuHatVar) * dcClass (X ν) * torusVar ^ ((P ν).k - 1)

private def toConePiece {e : ℕ} (C : ConeChart e) : ConePiece e :=
  ⟨C.m, C.k, C.Z, C.Z_subset, C.D, C.D_cone, C.α, C.a⟩

private theorem monomial_add {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a b : Fin N → ℤ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, zpow_add, Finset.prod_mul_distrib]

private theorem monomial_neg {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a : Fin N → ℤ) : monomial x (-a) = (monomial x a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem monomial_smul {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (c : ℤ) (a : Fin N → ℤ) : monomial x (c • a) = (monomial x a) ^ c := by
  rw [monomial, monomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem monomial_map {G H : Type*} [CommGroup G] [CommGroup H] {N : ℕ}
    (h : G →* H) (x : Fin N → G) (a : Fin N → ℤ) :
    h (monomial x a) = monomial (fun i => h (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem monomial_value {N : ℕ} (x : Fin N → RVU) (a : Fin N → ℤ) :
    vrv (monomial x a) = monomial (fun i => vrv (x i)) a :=
  monomial_map vrv x a

private theorem ratVal_zero : ratVal 0 = 1 := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, zero_smul,
    DiamondIntegral.Section8.GammaCells.ι_one]

private theorem ratVal_zpow (q : ℚ) (c : ℤ) : ratVal q ^ c = ratVal (c * q) := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
    DiamondIntegral.Section8.GammaCells.ι_qpow, mul_smul, Int.cast_smul_eq_zsmul]

private theorem ratVal_neg (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  simpa using (ratVal_zpow q (-1)).symm

private theorem rvScalarT_one : rvScalarT 1 = Section2.rv 𝕌 tElem := by
  simp only [rvScalarT, cVF, map_one, one_mul]

private theorem rvU_zero : rvU 0 = 0 :=
  map_zero RVOperations.rvHom

private theorem rvU_mul (x y : VFU) : rvU (x * y) = rvU x * rvU y :=
  RVOperations.rv_mul x y

private theorem rvU_pow (x : VFU) (k : ℕ) : rvU (x ^ k) = rvU x ^ k :=
  map_pow RVOperations.rvHom x k

private theorem rv_tElem_ne_zero : Section2.rv 𝕌 tElem ≠ 0 := by
  intro hz
  have hval : (Section2.rv 𝕌 tElem).val = iRVZero :=
    (congrArg Subtype.val hz).trans RVOperations.zero_val
  have hv : Values.vrv (Section2.rv 𝕌 tElem) = (ratVal 1).val := by
    change Values.vfValueHom tElem = (ratVal 1).val
    rw [DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]
  exact (ratVal 1).property (hv.symm.trans ((Values.vrv_eq_infinity_iff _).mpr hval))

private theorem isRationalPolyhedralSet_univ {k : ℕ} :
    IsRationalPolyhedralSet (Set.univ : Set (Fin k → GammaU)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

private theorem isRationalPolyhedralSet_ratHalfspace {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet (ratHalfspace a q) := by
  refine ⟨1, fun _ => a, fun _ => q, fun b => b 0, ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_compl {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRationalPolyhedralSet D) : IsRationalPolyhedralSet Dᶜ := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  refine ⟨N, a, q, fun b => !(β b), ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_inter {k : ℕ} {D₁ D₂ : Set (Fin k → GammaU)}
    (h₁ : IsRationalPolyhedralSet D₁) (h₂ : IsRationalPolyhedralSet D₂) :
    IsRationalPolyhedralSet (D₁ ∩ D₂) := by
  obtain ⟨N, a, q, β, rfl⟩ := h₁
  obtain ⟨M, a', q', β', rfl⟩ := h₂
  refine ⟨N + M, Fin.append a a', Fin.append q q',
    fun b => β (b ∘ Fin.castAdd M) && β' (b ∘ Fin.natAdd N), ?_⟩
  ext s
  simp [Function.comp_def]

private theorem isRationalPolyhedralSet_biInter {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin k → GammaU)) (hF : ∀ i ∈ s, IsRationalPolyhedralSet (F i)) :
    IsRationalPolyhedralSet (⋂ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      isRationalPolyhedralSet_univ
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact isRationalPolyhedralSet_inter (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem isRationalPolyhedralSet_monomial_eq {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | monomial s a = ratVal q} := by
  have hset : {s : Fin k → GammaU | monomial s a = ratVal q} =
      ratHalfspace a q ∩ ratHalfspace (-a) (-q) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ratHalfspace, monomial_neg, ratVal_neg,
      inv_le_inv_iff, le_antisymm_iff]
  rw [hset]
  exact isRationalPolyhedralSet_inter
    (isRationalPolyhedralSet_ratHalfspace a q) (isRationalPolyhedralSet_ratHalfspace (-a) (-q))

private theorem isRationalPolyhedralSet_one_lt_monomial {k : ℕ} (a : Fin k → ℤ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | 1 < monomial s a} := by
  have hset : {s : Fin k → GammaU | 1 < monomial s a} = (ratHalfspace a 0)ᶜ := by
    ext s
    simp [ratHalfspace, ratVal_zero]
  rw [hset]
  exact isRationalPolyhedralSet_compl (isRationalPolyhedralSet_ratHalfspace a 0)

private theorem isRationalPolyhedralSet_of_relOpenRatCone {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : IsRationalPolyhedralSet D := by
  obtain ⟨-, EqSet, IneqSet, rfl⟩ := hD
  have hset :
      {s : Fin k → GammaU | (∀ a ∈ EqSet, monomial s a = 1) ∧ ∀ c ∈ IneqSet, 1 < monomial s c} =
        (⋂ a ∈ EqSet, {s : Fin k → GammaU | monomial s a = ratVal 0}) ∩
          (⋂ c ∈ IneqSet, {s : Fin k → GammaU | 1 < monomial s c}) := by
    ext s
    simp [ratVal_zero]
  rw [hset]
  exact isRationalPolyhedralSet_inter
    (isRationalPolyhedralSet_biInter EqSet _ fun a _ => isRationalPolyhedralSet_monomial_eq a 0)
    (isRationalPolyhedralSet_biInter IneqSet _ fun c _ => isRationalPolyhedralSet_one_lt_monomial c)

private theorem isRationalPolyhedralSet_contactSlice {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (b : Fin k → ℤ) :
    IsRationalPolyhedralSet {t ∈ D | monomial t b = ratVal 1} :=
  isRationalPolyhedralSet_inter (isRationalPolyhedralSet_of_relOpenRatCone hD)
    (isRationalPolyhedralSet_monomial_eq b 1)

open DiamondIntegral.Section4 in
private theorem chiOf_empty {k : ℕ} :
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
private theorem rvMonomial_eq_t_definable {k : ℕ} (a : Fin k → ℤ) :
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
private def contactTarget (m : ℕ+) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  let U : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 2) :=
    ⟨{u | (monomial u ![(m : ℤ), 1]).val = Section2.rv 𝕌 tElem},
      rvMonomial_eq_t_definable ![(m : ℤ), 1]⟩
  (GammaGroundMap.ofGlobal U (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 2) S_base.real))
    (fun _ => Set.mem_univ _)).image

private theorem mem_contactTarget (m : ℕ+) (y : Fin 2 → RV0U) :
    y ∈ (contactTarget m).carrier ↔ y 0 ^ (m : ℕ) * y 1 = Section2.rv 𝕌 tElem := by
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
      exact rv_tElem_ne_zero hy.symm
    have hy1 : y 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero] at hy
      exact rv_tElem_ne_zero hy.symm
    let u : Fin 2 → RVU := ![Units.mk0 (y 0) hy0, Units.mk0 (y 1) hy1]
    refine ⟨⟨u, ?_⟩, ?_⟩
    · simpa only [Set.mem_ofPred_eq, monomial, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zpow_natCast, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, u,
        Units.val_mk0] using hy
    · funext i
      fin_cases i <;> rfl

/-- **Proposition 7.5 (a), volume form.** A weaker form of Proposition 7.5 (a), in which the pieces
only carry the volume identities of `IsConePresentation`; the paper's form, with the definable
bijections of Lemmas 3.2 and 3.3, is `proposition_7_5_a` (`ContactSubdivision`). Let
`q = p/r ∈ ℚ⁺` and `c ∈ ℂ^×`, and let `v(g) > 0` on `A` (as on the tube). There are finitely many
pieces `Z_ν × D_ν^♯` as in Lemma 3.3, with functions
`G_ν = z^{α_{ν,0}} u^{a_{ν,0}}` and `H_ν = z^{α_{ν,1}} u^{a_{ν,1}}` representing `rv(g)` and
`rv(U − c)` on `{g ≠ 0, 0 < v(U − c) < ∞}`, all independent of `m`, whose value functions
`α_ν(t) = a_{ν,0} · t` and `e_ν(t) = a_{ν,1} · t` are positive on `D_ν`, such that for every
`m ∈ ℤ⁺`, `C_q(c; m) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1} E_ν(m)`, where `E_ν(m)` is the class
given by Corollary 4.3 for the function `G_ν^m H_ν`. -/
theorem proposition_7_5_a_volume (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) :
    ∃ (K : ℕ) (P : Fin K → ConePiece 2),
      IsConePresentation (contactDomain A g f q c) (contactLabels A g f q c) P ∧
      (∀ ν, ∀ t ∈ (P ν).D, 1 < monomial t ((P ν).a 0) ∧ 1 < monomial t ((P ν).a 1)) ∧
      ContactFormula A g f q c P := by
  have _ := hq
  have _ := hc
  have hρ : ∀ a : contactDomain A g f q c, ∀ i : Fin 2, (contactLabels A g f q c a).val i ≠ 0 := by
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
  obtain ⟨K, C, hZne, hreal, hvol⟩ :=
    coneCharts_volume_realized (contactDomain A g f q c) (contactLabels A g f q c) hρ
  refine ⟨K, fun ν => toConePiece (C ν), hvol, ?_, ?_⟩
  · intro ν t ht
    obtain ⟨z, hz⟩ := hZne ν
    choose u hu using fun j => rvUnitValueHom_surjective (M := 𝕌) (t j)
    let x : Fin ((C ν).m + (C ν).k) → RVU := Fin.append z u
    have hzx : (C ν).zPart x = z := by
      funext i
      exact Fin.append_left z u i
    have hux : (C ν).uPart x = u := by
      funext j
      exact Fin.append_right z u j
    have htu : (fun j => vrv ((C ν).uPart x j)) = t := by
      funext j
      rw [hux, hu]
    obtain ⟨a, ha⟩ := hreal ν x (hzx.symm ▸ hz) (htu.symm ▸ ht)
    obtain ⟨a₀, ha₀_eq, -, -, hpos_uc⟩ := a.property
    have ha_sub : (⟨a.val, contactDomain_subset A g f q c a.property⟩ : A) = a₀ :=
      Subtype.ext ha₀_eq.symm
    have hcoord_val (j : Fin 2) : vrv ((C ν).coord j x) = monomial t ((C ν).a j) := by
      rw [ConeChart.coord, map_mul, monomial_value, monomial_value, hzx, htu]
      have hz1 : ∀ i, vrv (z i) = 1 := (C ν).Z_subset hz
      simp [monomial, hz1]
      rfl
    constructor
    · have h0 : rvU ((g a₀).val 0) = ((C ν).coord 0 x : RV0U) := by
        have h := congrFun ha 0
        change rvU ((g ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0) = _ at h
        rwa [ha_sub] at h
      have hv0 : Values.vfValueHom ((g a₀).val 0) = (monomial t ((C ν).a 0)).val := by
        rw [← hcoord_val 0]
        exact congrArg Values.vrv h0
      have hlt := hg a₀
      rw [hv0] at hlt
      exact hlt
    · have h1 : rvU ((ratioMap A g f q a₀).val 0 - cVF c) = ((C ν).coord 1 x : RV0U) := by
        have h := congrFun ha 1
        change rvU ((ratioMap A g f q ⟨a.val, contactDomain_subset A g f q c a.property⟩).val 0 - cVF c) = _ at h
        rwa [ha_sub] at h
      have hv1 : Values.vfValueHom ((ratioMap A g f q a₀).val 0 - cVF c) =
          (monomial t ((C ν).a 1)).val := by
        rw [← hcoord_val 1]
        exact congrArg Values.vrv h1
      rw [hv1] at hpos_uc
      exact hpos_uc
  · intro m e a₀ ha ha₀ X hr hw hdom
    let D := milnorSlice (mixedToS (setCToS0 (contactSet A g f q c)))
      (vfMapToS (mapCToS0 ((contactMap A g f q c (m : ℕ)).restrict (contactSet_subset A g f q c))))
    have hD : ∀ x, x ∈ D.carrier ↔
        ∃ a : contactDomain A g f q c, a.val = x ∧
          (contactLabels A g f q c a).val ∈ (contactTarget m).carrier := by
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
          exact rv_tElem_ne_zero (hrv.symm.trans rvU_zero)
        have hmem : a.val ∈ (contactDomain A g f q c).carrier :=
          ⟨a₁, ha₁_eq, hg₁, huc₁, hpos₁⟩
        refine ⟨⟨a.val, hmem⟩, rfl, ?_⟩
        rw [mem_contactTarget]
        have ha_sub' : (⟨a.val, contactDomain_subset A g f q c hmem⟩ : A) = a₁ :=
          Subtype.ext ha₁_eq.symm
        change rvU ((g ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0) ^ (m : ℕ) *
            rvU ((ratioMap A g f q ⟨a.val, contactDomain_subset A g f q c hmem⟩).val 0 - cVF c) =
          Section2.rv 𝕌 tElem
        rw [ha_sub', ← rvU_pow, ← rvU_mul]
        exact hrv
      · rintro ⟨a, rfl, hT⟩
        obtain ⟨a₁, ha₁_eq, hg₁, -, hpos₁⟩ := a.property
        have hmem : a.val ∈ (contactSet A g f q c).carrier := ⟨a₁, ha₁_eq, hg₁, hpos₁⟩
        refine ⟨⟨a.val, hmem⟩, rfl, ?_⟩
        rw [mem_contactTarget] at hT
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
        rw [ha_sub', rvU_mul, rvU_pow]
        exact hT
    obtain ⟨V, d, Y, hbij, hV, hsum⟩ := hvol (contactTarget m) D hD
    change VolObj (vfSetObject D) = _
    rw [hsum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    let P := toConePiece (C ν)
    let E : Set (Fin P.k → GammaU) :=
      {t ∈ P.D | monomial t ((m : ℤ) • P.a 0 + P.a 1) = ratVal 1}
    have hV' : (V ν).carrier =
        {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E ∧
          (monomial (P.zPart x) ((m : ℤ) • P.α 0 + P.α 1) *
            monomial (P.uPart x) ((m : ℤ) • P.a 0 + P.a 1)).val = rvScalarT 1} := by
      rw [hV ν]
      ext x
      simp only [Set.mem_ofPred_eq, mem_contactTarget, rvScalarT_one]
      have hprod : ((C ν).coord 0 x : RV0U) ^ (m : ℕ) * ((C ν).coord 1 x : RV0U) =
          (monomial (P.zPart x) ((m : ℤ) • P.α 0 + P.α 1) *
            monomial (P.uPart x) ((m : ℤ) • P.a 0 + P.a 1)).val := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
        congr 1
        change (monomial (P.zPart x) (P.α 0) * monomial (P.uPart x) (P.a 0)) ^ (m : ℕ) *
            (monomial (P.zPart x) (P.α 1) * monomial (P.uPart x) (P.a 1)) = _
        rw [mul_pow, mul_mul_mul_comm, ← zpow_natCast, ← zpow_natCast,
          ← monomial_smul, ← monomial_smul, ← monomial_add, ← monomial_add]
      rw [hprod]
      constructor
      · rintro ⟨hz, hDmem, hEq⟩
        have hv1 : monomial (fun i => vrv (P.uPart x i)) ((m : ℤ) • P.a 0 + P.a 1) = ratVal 1 := by
          have hz1 : ∀ l, vrv (P.zPart x l) = 1 := P.Z_subset hz
          have hval : vrv (monomial (P.zPart x) ((m : ℤ) • P.α 0 + P.α 1) *
              monomial (P.uPart x) ((m : ℤ) • P.a 0 + P.a 1)) =
              monomial (fun i => vrv (P.uPart x i)) ((m : ℤ) • P.a 0 + P.a 1) := by
            rw [map_mul, monomial_value, monomial_value]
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
        { m := P.m
          k := P.k
          Z := P.Z
          Z_subset := P.Z_subset
          E := E
          E_nonempty := hne
          E_poly := isRationalPolyhedralSet_contactSlice P.D_cone ((m : ℤ) • P.a 0 + P.a 1)
          J := 1
          h := fun _ => gammaGroundRVUnitRectangularMonomialMap P.Z
            (fun _ : Fin 1 => (m : ℤ) • P.α 0 + P.α 1)
          h_residue := fun _ z => by
            change vrv (monomial z.val ((m : ℤ) • P.α 0 + P.α 1)) = 1
            rw [monomial_value]
            have hz1 : ∀ l, vrv (z.val l) = 1 := P.Z_subset z.property
            simp [monomial, hz1]
          a := fun _ => (m : ℤ) • P.a 0 + P.a 1
          a_const := fun _ s₁ hs₁ s₂ hs₂ => hs₁.2.trans hs₂.2.symm }
      have hV_prep : (V ν).carrier =
          {x | x ∈ Q.carrier ∧ (Q.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
        rw [hV']
        ext x
        simp only [Set.mem_ofPred_eq, PreparedPiece.carrier, PreparedPiece.H, Q]
        change (P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E ∧
            (monomial (P.zPart x) ((m : ℤ) • P.α 0 + P.α 1) *
              monomial (P.uPart x) ((m : ℤ) • P.a 0 + P.a 1)).val = rvScalarT 1) ↔
          ((P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp E) ∧
            (if hz : P.zPart x ∈ P.Z.carrier then
              monomial (P.zPart x) ((m : ℤ) • P.α 0 + P.α 1) *
                monomial (P.uPart x) ((m : ℤ) • P.a 0 + P.a 1)
              else 1).val = rvScalarT 1)
        constructor
        · rintro ⟨hz, hu, hEq⟩
          exact ⟨⟨hz, hu⟩, by simp only [hz, ↓reduceDIte]; exact hEq⟩
        · rintro ⟨⟨hz, hu⟩, hEq⟩
          simp only [hz, ↓reduceDIte] at hEq
          exact ⟨hz, hu, hEq⟩
      have hdom_eq : kummerSingleDomain Q ⟨0, Nat.zero_lt_one⟩ (e ν) (hr ν) =
          contactKummerDomain P m (e ν) (hr ν) := by
        have hQh (z : Q.Z) : (Q.h ⟨0, Nat.zero_lt_one⟩ z).val 0 =
            monomial z.val ((m : ℤ) • P.α 0 + P.α 1) := rfl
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
        (chiOf S_base E : KMuHatVar) * dcClass (X ν) * torusVar ^ (P.k - 1)
      rw [hE_empty, chiOf_empty, Int.cast_zero, zero_mul, zero_mul,
        rvModPClass, AllExponent.Section2.rvClass,
        gammaGroundRVSemiringClass_of_empty (Y ν) hY_empty,
        map_zero, map_zero, map_zero, map_zero]

end AllExponent.Section7
