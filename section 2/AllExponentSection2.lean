import AllExponentSection2.Angular
import AllExponentSection2.Ground
import AllExponentSection2.Integration
import AllExponentSection2.LeadingBall
import AllExponentSection2.MilnorFiber
import AllExponentSection2.MilnorOperator
import AllExponentSection2.Rm

/-! # Section 2 of the paper: preliminaries

* `Ground`: the ambient, the grounds `𝕊 = ℂ((t))` and `𝕊₀ = ℂ ∪ ℚ`, the tube (Section 2.1), and the
  maps `∫`, `𝔼_b`, `χ_b`, `Θ`, `Vol` of Section 2.2.
* `Integration`: equations (2.1)–(2.4) and the values of `χ_b` (Section 2.2).
* `LeadingBall`: a prescribed leading ball has volume one, `𝔼_b([{u}]₁) = 1` and `Vol(u^♯) = 1`
  (Section 2.2).
* `MilnorFiber`: the motivic Milnor fiber as the motivic volume of `{x : rv f(x) = rv t}`
  (Section 2.3), from `diamond-integral`.
* `MilnorOperator`: the operator `𝒮_h([D])` and its comparison with the motivic Milnor fiber
  (Section 2.3).
* `Rm`: the operators `R_m` on `K^μ̂ Var_ℂ`, Lemma 2.1, and `P_m` (Section 2.4).
* `Angular`: the angular category `RV^ac_ϑ[*]` over `ℂ ∪ ℚ`, `Π̇_ϑ`, `Π̈_ϑ`, `ev_t`, `Vol_t`, the
  convolutions `Ψ_ϑ`, and Remark 2.2 (Section 2.5).
-/
