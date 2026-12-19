import AllExponentSection5.Basic
import AllExponentSection5.Walls
import AllExponentSection5.OrthantChi
import AllExponentSection5.NewtonFaces
import AllExponentSection5.Exceptional
import AllExponentSection5.ResolutionWalls

/-! # Section 5 of the paper: Walls and exceptional pairs

* `Basic`: rational points, `𝒮_h([v(φ) ∈ I])`, data over `ℂ` regarded over `𝕊₀`.
* `Walls`: the slice functions (5.1), step functions and their integrals, Proposition 5.1 (the walls
  of the slice functions), the jumps (5.5), the intrinsic walls.
* `OrthantChi`: `χ_b` of slices of open orthants (the computation (5.3)–(5.4)).
* `NewtonFaces`: the sets `Ω_{q,c}`; leading terms of complex polynomials off the `Ω_{q,c}`.
* `Exceptional`: Definition 5.3 (uniform exact presentations), Proposition 5.4 (exceptional pairs),
  the closing remarks, `W_ex`, `W`, `ρ(g, f)` (5.8).
* `ResolutionWalls`: Remark 5.2, for the data an embedded resolution yields (the step "embedded
  resolution ⇒ these data" is not formalized; see note 8 of `TARGETS.md`).

See `TARGETS.md` in this folder. -/
