# Section 3 status

Started and finished on 19 December 2026. Library `AllExponentSection3`, root module
`AllExponentSection3` (imports every module below; none has a `sorry`). The targets, their Lean names
and status are in `TARGETS.md`.

* `Basic.lean`: the base `ℂ` (complex numbers in `VF`, no `Γ`-parameters), the leading term map,
  and complex polynomials evaluated in `VF(𝕌)`.
* `Elimination.lean` (Lemma 3.1): done. A set definable over `ℂ` (more generally over a base whose
  `VF`-elements are complex numbers, with any `RV`- and `Γ`-parameters), with free variables in `RV₀`
  and `Γ` besides the `VF`-tuple `a`, has fibers that only depend on the leading terms of finitely many
  complex polynomials in `a`. Proved from quantifier elimination in the `RV` language, by an induction
  over quantifier-free well-sorted formulas.
* `Lifting.lean` (Lemma 3.2): done. Families with `VF`-parameters, over `𝕊₀`, over `ℂ`, and over any
  base with real part `ℂ`: a finite partition into parts with fiberwise bijections onto families of
  lifts of `RV[*]`-objects that keep the labels, all definable uniformly in the parameters; also for
  subsets of `VF^n × RV₀^{e′}` with finite fibers, and, for data over `ℂ`, with a presentation
  definable over `ℂ` (the last sentence of the lemma). Proved from
  the partial contraction program of the integration-in-ACVF formalization (the labels are adjoined as
  `RV`-coordinates, which the program keeps), and a partition by the vanishing volume coordinates.
* `Homogeneous.lean` (Lemma 3.3 and the remark after it): done. Over `ℂ`, finite partitions of graphs
  of `RV`-maps into pieces `Z × D^♯` after unimodular monomial changes of coordinates, with `Z` in a
  residue torus and definable over `ℂ`, `D` a relatively open (in fact open) rational polyhedral cone
  spanning `ℚ^k`; with rational value parameters, the same with relatively open rational polyhedra and
  `Z` still definable over `ℂ`. Proved from the angular value partition and the monomial
  decomposition of the Fubini formalization, `Γ`-cell partitions, and saturated lattices.
* `Constructible.lean` (Lemma 3.3 (a), constructibility): done. A subset of the residue torus
  definable over `ℂ` is constructible over `ℂ`, so the residue factor of every piece is. Proved from
  the purity of the residue field (a definable residue set is definable in the ring language over the
  residues of the base, which are residues of complex numbers) and quantifier elimination for
  algebraically closed fields.
* `ZeroCoordinates.lean` (Lemma 3.3, last sentence): done. Sets and maps in `RV₀`: the graph is
  partitioned according to its vanishing coordinates, and Lemma 3.3 is applied to the nonvanishing
  coordinates of each part.

Every row of `TARGETS.md` is proved; `lake build` and the axiom audit pass (369 declarations of
the formalization, 19 December 2026).
