# Section 5 status

Started and finished on 19 December 2026. Library `AllExponentSection5`, root module
`AllExponentSection5` (imports every module below; none has a `sorry`). The targets, their Lean names
and status are in `TARGETS.md`.

* `Basic.lean`: rational points of `Γ` as rational polyhedral sets, `𝒮_h([v(φ) ∈ I])`, data over `ℂ`
  regarded over `𝕊₀`.
* `Walls.lean` (Proposition 5.1, (5.1), (5.5)): done. Lemma 4.5 applied to `A ∩ {f ≠ 0}` with `(g, f)`
  and to `A ∩ {g ≠ 0}` with `(f, g)`; the slice functions as finite sums `∑_ν χ_b(D_{ν,s}) E_ν`, constant
  on the cells cut out by the rational points of Lemma 4.5 (b) (for `A_f`, through `s ↦ 1/s`); the cells
  of `Γ_{>0}` cut out by finitely many rational points, their definability and partition property, the
  refinement invariance of `stepIntegral` by additivity of `χ_b`, and the integral of Lemma 4.5 (a)
  cell by cell; one-sided limits and jumps of step functions on `ℚ⁺`.
* `OrthantChi.lean` (the computation (5.3)–(5.4)): done. A column `(0, 0)` gives a factor `Γ_{>0}` and
  `χ_b = 0`; in rank one the slices are empty off the common slope; in rank two a nonempty slice is a
  bounded relatively open polyhedron of dimension `k − 2` (two coordinates solved by Cramer's rule in
  the divisible hull), with `χ_b = (−1)^{k−2}`, and nonempty exactly between the extreme column slopes;
  the second form by a rational scaling. (The paper's proof of Proposition 5.1 uses this computation; the
  proof here goes through Lemma 4.5 instead, so no other module uses `OrthantChi`.)
* `NewtonFaces.lean`: done. `Ω_{q,c}`; the leading term of `P(a, b)` for `P ∈ ℂ[A, B]` and `a, b` in the
  maximal ideal: perturbation bounds for the valuation, the faces of positive slope of the Newton
  polygon, the face polynomials, and residues of their values at units (roots in the residue field are
  complex).
* `Exceptional.lean` (Definition 5.2, Proposition 5.3, the closing remarks, (5.6)): done. Definability of
  the sets `Ω_{q,c}`, `Ω_q` and of the exact fibers over `ℂ`; Lemma 3.2 over `ℂ` on the exact fibers,
  Lemma 3.1 on the domains and designated maps of the families, `leadingTerm_off_omega`, and the
  restriction of a presentation to the parameters in `Ω`.
* The remark on walls from an embedded resolution (Remark 5.2 of an earlier version of the paper, since
  removed from it): not formalized: a remark the paper did not use (it assumed an embedded resolution of
  `gf`).

Every row of `TARGETS.md` is proved except the removed remark (not formalized); `lake build` and the axiom
audit pass (709 declarations of the formalization, 19 December 2026). No warning comes from the
Section 5 files.
