import AllExponentSection5.Basic
import AllExponentSection5.Walls
import AllExponentSection5.OrthantChi
import AllExponentSection5.NewtonFaces
import AllExponentSection5.Exceptional

/-! # Section 5 of the paper: Walls and exceptional pairs

* `Basic`: rational points, `𝒮_h([v(φ) ∈ I])`, data over `ℂ` regarded over `𝕊₀`.
* `Walls`: the slice functions (5.1), step functions and their integrals, Proposition 5.1 (the walls
  of the slice functions), the jumps (5.5), the intrinsic walls.
* `OrthantChi`: `χ_b` of slices of open orthants (the computation (5.3)–(5.4) in the paper's proof of
  Proposition 5.1; the proof here goes through Lemma 4.5 instead).
* `NewtonFaces`: the sets `Ω_{q,c}`; leading terms of complex polynomials off the `Ω_{q,c}`.
* `Exceptional`: Definition 5.2 (uniform exact presentations), Proposition 5.3 (exceptional pairs),
  the closing remarks, `W_ex`, `W`, `ρ(g, f)` (5.6).

Remark 5.2 (walls from an embedded resolution of `gf`) was removed from the paper on 19 December 2026;
it is not formalized.

See `TARGETS.md` in this folder. -/
