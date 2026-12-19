import AllExponentSection2.Ground

/-! # Section 3: common definitions

All the data of Section 3 are defined over `ℂ`, possibly with rational values, and none of the
statements involves the element `t`.

* `C_base`: the base `ℂ` (complex numbers in `VF`, no `Γ`-parameters): "a formula over `ℂ`".
* `rvU`: the leading term map `rv : VF(𝕌) → RV₀(𝕌)`.
* `cEval F a`: the value at `a ∈ VF(𝕌)^n` of a complex polynomial `F ∈ ℂ[A]`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AllExponent.Section3

open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 (𝕌 VFU RV0U)

/-- The base `ℂ`: the complex numbers in the sort `VF`, and no `Γ`-parameters. A set definable
over `C_base` is a set defined by a formula over `ℂ`. -/
def C_base : Base (M := 𝕌) := ⟨Remark815.CC ambient, ∅⟩

/-- The leading term map `rv : VF(𝕌) → RV₀(𝕌)`. -/
abbrev rvU (x : VFU) : RV0U := DiamondIntegral.Section2.rv 𝕌 x

/-- The value `F(a) ∈ VF(𝕌)` of a complex polynomial `F ∈ ℂ[A]` at `a ∈ VF(𝕌)^n`. -/
def cEval {n : ℕ} (F : MvPolynomial (Fin n) ℂ) (a : Fin n → VFU) : VFU :=
  MvPolynomial.eval a (Milnor.fN ambient F)

end AllExponent.Section3
