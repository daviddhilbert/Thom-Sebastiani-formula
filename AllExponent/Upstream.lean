import «section 8».ClosedStatements

/-! # The starting point: the motivic Milnor fiber as a motivic volume

The paper works with the motivic Milnor fiber in the form of Forey--Yin, *Bounded integral and
motivic Milnor fiber*: for a complex polynomial `f`, it is the motivic volume of the set
`{x : rv f(x) = rv t}` over the Laurent series field `ℂ((t))`, computed in a saturated,
strongly homogeneous extension of the Puiseux series field. This is Remark 8.15 of that paper,
formalized in `diamond-integral` (release `formalization-v1.0`) as
`DiamondIntegral.Section8.Closed.remark_8_15`.

This module records that statement under the name used by the rest of the formalization. The
layers that follow (the operators `R_m` on equivariant classes, the polyhedral `χ_b`, the
preparation lemmas, the volumes of prepared pieces, and the main theorems) are built on it. -/

set_option autoImplicit false

noncomputable section

namespace AllExponent

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
open DiamondIntegral DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Hm DiamondIntegral.Section8.RationalSeries
  DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Closed

/-- The motivic Milnor fiber of a complex polynomial `f` in `d` variables is the motivic volume
of `{x : rv f(x) = rv t}` (Forey--Yin, Remark 8.15). -/
theorem milnorClass_eq_volume_rv_eq_rv_t {d : ℕ} (f : MvPolynomial (Fin d) ℂ) :
    milnorClass ambient ValueGroup compatible base_nontrivial_value f =
      puiseuxBoundedVFVolume ambient (Algebra.GrothendieckAddGroup.of
        (gammaGroundVFSemiringClass (Remark815.XtObj ambient Remark815.g0 f))) :=
  remark_8_15 f

end AllExponent
