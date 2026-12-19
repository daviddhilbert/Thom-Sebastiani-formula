import AllExponentSection2

/-! # Section 4.4, proof of Lemma 4.6: label spaces and auxiliary bases

Definitions shared by the files of the proof of Lemma 4.6 (see `AngularGerms`, `AngularGround`,
`AngularRepresentatives`, `AngularSpreading`, `AngularGermInvariant`, `AngularIndependence`).

* `Labels e`: definable subsets of `RV₀^e` over `𝕊₀` (label spaces).
* `PaperLabels Λ`: the label spaces of the two cases of the paper: `Λ ⊆ 1^♯` (case (i)), or
  `Λ ⊆ (kβ)^♯ × β^♯` with `k ∈ ℤ⁺`, `β ∈ ℚ⁺` (case (ii)).
* For an `RV`-tuple `r` and a `VF`-tuple `a`: `Br r` (the base `𝕊₀` with `r` adjoined as real
  parameters), `W a` (`𝕊₀` with `a` adjoined), `Vr r a` (both).
* `Transfer B C`, `RVTransfer B C`: every set definable over `B` (in every tuple of sorts, resp. in
  `RV`-sorts only) is definable over `C`.
* `SmallBase B`: both parts of `B` are smaller than the saturation of `𝕌`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AllExponent.Section4

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2

/-- Label spaces: definable subsets of `RV₀^e` over `𝕊₀`. -/
abbrev Labels (e : ℕ) := GammaGroundDefSet ambient.hc S0_base (rawRVSpace (M := 𝕌) e)

/-- The label spaces of the two cases of the paper (Section 4.4): every label lies in `1^♯`
(case (i), `e = 1`), or in `(kβ)^♯ × β^♯` for some `k ∈ ℤ⁺` and `β ∈ ℚ⁺` (case (ii), `e = 2`). -/
def PaperLabels {e : ℕ} (Λ : Labels e) : Prop :=
  (∃ h : e = 1, ∀ r ∈ Λ.carrier, Values.vrv (r (Fin.cast h.symm 0)) = (ratVal 1).val) ∨
  (∃ (h : e = 2) (k : ℕ) (β : ℚ), 0 < k ∧ 0 < β ∧ ∀ r ∈ Λ.carrier,
    Values.vrv (r (Fin.cast h.symm 0)) = (ratVal ((k : ℚ) * β)).val ∧
      Values.vrv (r (Fin.cast h.symm 1)) = (ratVal β).val)

/-- The base `𝕊₀` with the coordinates of the `RV`-tuple `r` adjoined as real parameters. -/
def Br {e : ℕ} (r : Fin e → RV0U) : Base (M := 𝕌) :=
  ⟨S0_base.real ∪ Set.range (rvValues r), S0_base.gamma⟩

/-- The base `𝕊₀` with the coordinates of the `VF`-tuple `a` adjoined as real parameters. -/
def W {e : ℕ} (a : Fin e → VFU) : Base (M := 𝕌) :=
  ⟨S0_base.real ∪ Set.range (vfValues a), S0_base.gamma⟩

/-- The base `𝕊₀` with both `r` and `a` adjoined. -/
def Vr {e : ℕ} (r : Fin e → RV0U) (a : Fin e → VFU) : Base (M := 𝕌) :=
  ⟨S0_base.real ∪ Set.range (rvValues r) ∪ Set.range (vfValues a), S0_base.gamma⟩

/-- Every set definable over `B`, in every tuple of sorts, is definable over `C`. -/
def Transfer (B C : Base (M := 𝕌)) : Prop :=
  ∀ {m : ℕ} (s : Fin m → SortTag) (D : Set (Fin m → 𝕌)),
    DefinableOverBase B s D → DefinableOverBase C s D

/-- Every set of `RV`-tuples definable over `B` is definable over `C`. -/
def RVTransfer (B C : Base (M := 𝕌)) : Prop :=
  ∀ {m : ℕ} (D : Set (Fin m → 𝕌)),
    DefinableOverBase B (fun _ => SortTag.rv) D → DefinableOverBase C (fun _ => SortTag.rv) D

/-- Both parts of `B` are smaller than the saturation of `𝕌`. -/
def SmallBase (B : Base (M := 𝕌)) : Prop :=
  Cardinal.mk B.real < ambient.G.κ ∧ Cardinal.mk B.gamma < ambient.G.κ

end AllExponent.Section4
