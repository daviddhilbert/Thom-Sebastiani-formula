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
* `ContactPieces`, `ContactSimplicial`: Proposition 7.5 (not used by the main theorem; Remark 8.2).
* `Cancellation`: `theorem_7_6` (`C_q(c; m) = −D_q(c)` under a uniform exact presentation on
  `Ω_{q,c}`), `corollary_7_7_a`, `corollary_7_7_b`, `corollary_7_7_c` (for any `E` of
  Proposition 5.3). These take `hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)` (`v(g) > 0`,
  true on the tube).

## Notes for later sections

* Section 8 (proof of Theorem 8.1): on the region `N v(g) = M v(f) < 1`, the Milnor slice of
  `g^N + f^M` is the disjoint union over `c ∈ negOneRoots d` of
  `{g ≠ 0, v(U − c) > 0, rv(g^N (U − c)) = (d c^{d−1})^{−1} rv(t)}`; Lemma 4.4 (`lemma_4_4`) applied
  to `contactMap A g f q c N` (over `ℂ`, so also over `𝕊₀`) turns each into `contactClass A g f q c N`.
  With `q = N/M`, `N = d * q.num.natAbs`, so the sum is `contactTerm A g f q d − ∑ dq` and Lemma 7.3 (b)
  gives `Ψ̈(B_{N,M})`.
* `Cancellation` (Theorem 7.6) gives `C_q(c; m) = −D_q(c)` for every `m` once `(g, f)` admits a
  uniform exact presentation on `Ω_{q,c}`; for `(q, c)` outside a set `E` of Proposition 5.3 this is
  `corollary_7_7_a`. Theorem 8.1 (c), (d) then follow from `corollary_7_7_a`, `corollary_7_7_c` and
  Section 5's `wallsEx`, `rhoGF`.
* Section 9 (Proposition 9.1) has a modified contact class `C_{q,P}(c; N)` with `D_q(c)` unchanged:
  it can reuse `dq`, `ySet`, `lemma_7_3_a_gamma`, and the structure of the proof of `theorem_7_6`
  (the private lemmas of `Cancellation.lean`, which may be made public: removing `private` changes
  no statement).
* Upstream modules imported by Section 7 beyond the earlier sections: `«section 2».DefinableVFInverse`,
  `«section 2».Henselianity` (diamond-integral), `Section7.GeneralizedHensel`
  (special-transformations), `HilbertMathlib.Foundation.Polyhedra.Triangulation`; all are prebuilt.

## Sentence for the README (to be added by the coordinating session)

Section 7 (the region of equal order) is formalized in full: the classes `B_{N,M}` and (7.1), the
radial invariance of Lemma 7.3 (with the formula for `D_q(c)` as a combination of classes with the
trivial action, and `Ψ̈(B_{N,M}) = ∑_{c^d = −1} D_q(c)`), the contact classes and contact terms,
Proposition 7.5 (both parts, the simplicial subdivision included), the cancellation
`C_q(c; m) = −D_q(c)` of Theorem 7.6 and Corollary 7.7, for any set `A` and functions `g`, `f`
definable over `ℂ`, with `v(g) > 0` on `A` as a hypothesis where the paper uses it (it holds on the
tube).
