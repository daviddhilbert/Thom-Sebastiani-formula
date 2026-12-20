# Section 7 hand-over

## Conventions (all sections)

* Library `AllExponentSection7` in this folder, root module `AllExponentSection7`, namespace
  `AllExponent.Section7`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection7.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 7

Data over `ℂ`: `A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace n 0)` (the tube `𝒳`, or any
set definable over `ℂ`), maps `g f : GammaGroundMap A (univ C_base (rawVFSpace 1))`. A slope is a
rational `q` with `p = q.num.natAbs`, `r = q.den`; for `N M : ℕ+`, `q = N/M` and `d = gcd(N, M)`.

* `Basic`:
  * `equalSlice A g f N M` (over `𝕊₀`): the slice `{v(g^N) = v(f^M) = v(t)}`, with `gPowSlice`,
    `fPowSlice` (`g^N`, `f^M` on it) and `gPowSlice_value`, `fPowSlice_value`;
  * `angularInputB A g f N M = B_{N,M}` (Definition 7.1), an element of
    `KLabelledRVModP (labelSpace WeightSeq.oneOne)`;
  * `ratioMap A g f q` (`U = f^r (g^p)⁻¹`, `0⁻¹ = 0`), `ySet A g f q c γ = Y^γ_q(c)` (over `𝕊₀`),
    `dq A g f q c = D_q(c)`, `radialSet A g f q c I hI` (`{gf ≠ 0, rv(U) = c, p v(g) ∈ I}`);
  * `contactSet A g f q c` (`{g ≠ 0, v(U − c) > 0}`, over `ℂ`), `contactMap A g f q c m`
    (`g^m (U − c)`, over `ℂ`), `contactClass A g f q c m = C_q(c; m)` (Section 6's `milnorOpC`),
    `negOneRoots d` (`{c : c^d = −1}`), `contactTerm A g f q d = K_q(d)`.
* `ConeCharts`: `ConeChart`, `coneCharts_volume`, `coneCharts_volume_realized` (Lemma 3.2 and
  Lemma 3.3 over `ℂ` combined: volumes of preimages of a leading-term map over `ℂ` on cone charts),
  public versions of the private tools of Section 6's `Rescaling.lean`.
* `AngularInputs`: (7.1) as `eq_7_1_a` (`Ψ̇(B_{N,M})` is `milnorOp` of the slice with
  `(vfMapToS (sumPowMap g f N M)).restrict _`, in the style of Section 6's tails) and `eq_7_1_b`
  (`Ψ̈(B_{N,M})` is the volume of `antidiagonalLocus (gPowSlice ..) (fPowSlice ..)`), and
  `antidiagonalLocus_slice_carrier`.
* `Radial`: `lemma_7_3_a`, `lemma_7_3_a_gamma` (`Vol(Y^γ_q(c)) = D_q(c)`, used in Section 9 with
  `γ = r/m_i`), `lemma_7_3_b` (`Ψ̈(B_{N,M}) = ∑_{c ∈ negOneRoots d} D_q(c)`, used in Section 8).
* `ContactPieces`: the domain `contactDomain`, the labels `contactLabels`, pieces `ConePiece`,
  `IsConePresentation`, `ContactFormula`. `ContactPresentation`: `ContactPresentation A g f q c`
  (pieces as in Lemma 3.3 with the bijections of Lemmas 3.2 and 3.3), `contactPresentation_nonempty`,
  and Proposition 7.5 (a) for every presentation (`ContactPresentation.contactFormula`).
  `ContactSubdivision`: Proposition 7.5 (b) as a simplicial subdivision of the pieces of a
  presentation (`ContactPresentation.simplicial_subdivision`), and the paper's statements
  `proposition_7_5_a`, `proposition_7_5_b`. Proposition 7.5 is not used by the main theorem; it
  underlies Remark 8.2. `ContactSimplicial` holds `IsSimplicialCone`; `proposition_7_5_a_volume`
  (`ContactPieces`) and `proposition_7_5_b_volume` (`ContactSimplicial`) are weaker forms.
* `Cancellation`: `theorem_7_6` (`C_q(c; m) = −D_q(c)` under a uniform exact presentation on
  `Ω_{q,c}`), `corollary_7_7_a`, `corollary_7_7_b`, `corollary_7_7_c` (for any `E` of
  Proposition 5.3). These take `hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)` (`v(g) > 0`,
  true on the tube).
* `SliceCancellation`: `contactSliceClass A g f q c m α = C_{q,c;m}(α)` (over `𝕊₀`) and
  `contactSliceClass_eq_dq` (also named `theorem_7_6_slice`), `contactSlice_integrand_eq_zero`
  (`C_{q,c;m}(α) = D_q(c)` for rational `α ∈ (0, 1)` under the hypotheses of `theorem_7_6`;
  Remark 8.2).

## Notes

* Upstream modules imported by Section 7 beyond the earlier sections: `«section 2».DefinableVFInverse`,
  `«section 2».Henselianity` (diamond-integral), `Section7.GeneralizedHensel`
  (special-transformations), `HilbertMathlib.Foundation.Polyhedra.Triangulation`; all are prebuilt.
* The private lemmas of `Cancellation.lean` and `SliceCancellation.lean` (presentations built from a
  uniform exact presentation, the Hensel step) may be made public for later use: removing `private`
  changes no statement.
