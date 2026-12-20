# Section 7 targets

Section 7 (The region of equal order) of the paper `paper/all-exponent.tex`. Angular inputs on the ray of slope `N/M`, contact terms and their cancellation.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026; the rows of the modules `ContactPresentation`,
`ContactSubdivision` and `SliceCancellation` on 20 December 2026).

All declarations are in the namespace `AllExponent.Section7`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| The slice `N v(g) = M v(f) = 1` with `g^N`, `f^M` on it | `equalSlice`, `equalSlice_definable`, `equalSlice_subset`, `gPowSlice`, `fPowSlice`, `gPowSlice_value`, `fPowSlice_value` | `Basic` | proved |
| Definition 7.1 (the classes `B_{N,M}`) | `angularInputB` | `Basic` | proved |
| (7.1) | `eq_7_1_a`, `eq_7_1_b`, `antidiagonalLocus_slice_carrier` | `AngularInputs` | proved |
| `U = f^r / g^p` | `ratioMap`, `ratioMap_graph_definable` | `Basic` | proved |
| Definition 7.2 (`Y^γ_q(c)`, `D_q`) | `ySet`, `ySet_definable`, `dq` | `Basic` | proved |
| The sets of Lemma 7.3 (a) | `radialSet`, `radialSet_definable` | `Basic` | proved |
| Lemma 7.3 (radial invariance), (a) with its last assertion, (b) | `lemma_7_3_a`, `lemma_7_3_a_gamma`, `lemma_7_3_b` | `Radial` | proved |
| Definition 7.4 (contact classes, contact terms) | `contactSet`, `contactSet_definable`, `contactSet_subset`, `contactMap`, `contactMap_graph_definable`, `contactClass`, `negOneRoots`, `contactTerm` | `Basic` | proved |
| Cone charts (Lemma 3.2 and Lemma 3.3 over `ℂ`, as in Section 6) | `ConeChart`, `coneCharts_volume`, `coneCharts_volume_realized` | `ConeCharts` | proved |
| Proposition 7.5: pieces, the domain and the labels, the classes `E_ν(m)`, the formula | `ConePiece`, `IsConePresentation`, `contactDomain`, `contactLabelsA`, `contactLabels`, `contactKummerDomain`, `ContactFormula` | `ContactPieces` | proved |
| Proposition 7.5: presentations by pieces as in Lemma 3.3 | `ContactPresentation`, `contactPresentation_nonempty`, `ContactPresentation.isConePresentation` | `ContactPresentation` | proved |
| Proposition 7.5 (a) for every presentation | `ContactPresentation.contactFormula`, `contactPresentation_formula` | `ContactPresentation` | proved |
| Proposition 7.5 (b) for every presentation | `IsSimplicialCone` (`ContactSimplicial`), `ContactFormulaSub`, `ContactPresentation.value_pos`, `ContactPresentation.simplicial_subdivision` | `ContactSubdivision` | proved |
| Proposition 7.5 (a), (b) | `proposition_7_5_a`, `proposition_7_5_b` | `ContactSubdivision` | proved |
| Weaker forms of Proposition 7.5 (see note 5) | `proposition_7_5_a_volume`, `proposition_7_5_b_volume` | `ContactPieces`, `ContactSimplicial` | proved |
| Theorem 7.6 (cancellation) | `theorem_7_6` | `Cancellation` | proved |
| Corollary 7.7 (support of the contact terms), (a), (b), (c) | `corollary_7_7_a`, `corollary_7_7_b`, `corollary_7_7_c` | `Cancellation` | proved |
| Theorem 7.6 on the slices `m v(g) = α` (the claim of Remark 8.2 that the integrand `C_{q,c;m}(α) − D_q(c)` vanishes) | `contactSliceSet`, `contactSliceSet_definable`, `contactSliceSet_subset`, `contactSliceClass`, `contactSliceClass_eq_dq`, `theorem_7_6_slice`, `contactSlice_integrand_eq_zero` | `SliceCancellation` | proved |

## Notes

1. **Generality.** As in Sections 4–6, the tube `𝒳` is replaced by any `A ⊆ VF^n` definable over
   `ℂ`, and `g`, `f` by maps definable over `ℂ`. Where the paper uses `v(g) > 0` on the tube
   (Theorem 7.6: `0 < m v(g(x)) < 1` and `(rv(g(x)), rv(f(x))) ∈ Ω_{q,c}` on the contact set;
   Proposition 7.5: the coefficients `A_j ≥ 0`), it is the hypothesis
   `hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)` (zeros of `g` allowed); Corollary 7.7
   and the slice form `contactSliceClass_eq_dq` inherit it.
2. **Slopes.** A slope is a rational `q` with `p = |q.num|`, `r = q.den`, as in Section 5's
   `omegaSet`; the statements assume `0 < q`. For Definition 7.1 and Lemma 7.3 (b), `q = N/M` and
   `d = gcd(N, M)` for `N M : ℕ+`.
3. **`U` and the sets over `𝕊₀`.** `ratioMap A g f q` is `f^r (g^p)⁻¹` with `0⁻¹ = 0`, the paper's
   `U` on `{g ≠ 0}`; `rv(U(x)) = c` is `rvU (U x) = rvU (cVF c)`. The slice of `B_{N,M}`, the sets
   `Y^γ_q(c)` and the sets of Lemma 7.3 (a) carry rational value conditions, so they are definable
   over `𝕊₀ = ℂ ∪ ℚ`; the contact domain `{g ≠ 0, v(U − c) > 0}` and `g^m (U − c)` are over `ℂ`.
   For `m < p`, `g^m (U − c)` is the rational function `g^{m−p}(f^r − c g^p)` on `{g ≠ 0}`.
4. **Lemma 7.3 (a).** "Constructible sets `Z_ν` over `ℂ` ... `[Z_ν(ℂ)]` with the trivial actions":
   diagonal constructible objects all of whose weights are `0` (their domains are constructible
   subsets of `ℂ^m`). "Rational polyhedral cones with positive linear functions": relatively open
   rational cones `D_ν ⊆ Γ^{k_ν}` with integral vectors `ℓ_ν`, `ℓ_ν · t > 0` on `D_ν`. The sets `I`
   are the rational polyhedral sets `I ⊆ Γ_{>0}`, as in the paper. The sentence after the lemma (`D_q(c)` lies in the image of `K Var_ℂ`) is
   the formula for `D_q(c)` in (a).
5. **Proposition 7.5.** "Pieces `Z_ν × D_ν^♯` as in Lemma 3.3, with functions `G_ν` and `H_ν`
   representing `rv(g)` and `rv(U − c)`, all independent of `m`" is a `ContactPresentation`, the
   data of Lemma 3.2 followed by Lemma 3.3 (over `ℂ`) for `{g ≠ 0, 0 < v(U − c) < ∞}`, the set to
   which the paper applies Lemma 3.2:
   * a partition of the set into parts `A_ν` definable over `ℂ`;
   * definable bijections `A_ν → 𝕃 U_ν` onto the lifts of objects `U_ν` of `RV[*]` over `ℂ`;
   * definable bijections `U_ν → Z_ν × D_ν^♯`, with `Z_ν ⊆ (𝕂^×)^{m_ν}` nonempty and defined over
     `ℂ`, and `D_ν ⊆ Γ^{k_ν}` a relatively open rational cone spanning `ℚ^{k_ν}`;
   * under these bijections `(rv(g), rv(U − c))` becomes
     `(G_ν, H_ν) = (z^{α_{ν,0}} u^{a_{ν,0}}, z^{α_{ν,1}} u^{a_{ν,1}})`.

   Such presentations exist (`contactPresentation_nonempty`), and both parts are proved for every
   presentation. The paper's statement is `proposition_7_5_a` (a presentation, with `α_ν`, `e_ν`
   positive on `D_ν` and the formula for every `m`) and `proposition_7_5_b` (a presentation with
   the formula, and a simplicial subdivision of its pieces as below). (a) for every presentation is
   `ContactPresentation.contactFormula` (`contactPresentation_formula` is its existential form,
   without the positivity). `E_ν(m)` is the class of Corollary 4.3,
   `[X_{h,e}] [𝔾_m]^{k_ν − 1}`, written as in `corollary_4_3`: the formula holds for every
   admissible choice of `e`, `a₀` and `X_{h,e}`. (b) is `ContactPresentation.simplicial_subdivision`:
   * each `D_ν` of the presentation is the disjoint union of finitely many simplicial cones
     `D'_{ν,i} ⊆ D_ν`, independent of `m` (`IsSimplicialCone`: the open cone over `r` linearly
     independent integral vectors, of dimension `r`);
   * with the same `Z_ν`, `G_ν`, `H_ν`, the formula of (a) holds for the subdivided pieces
     (`ContactFormulaSub`);
   * every nonzero coefficient `χ_b{t ∈ D'_{ν,i} : m α_ν(t) + e_ν(t) = 1}` is
     `(−1)^{dim D'_{ν,i} − 1}`.

   (b) and the positivity use `hg`, through `ContactPresentation.value_pos`. The earlier
   `proposition_7_5_a_volume` and `proposition_7_5_b_volume` (`ContactPieces`, `ContactSimplicial`)
   are weaker: their pieces carry only the volume identities of `IsConePresentation`, not the
   bijections, and (b) there gives some pieces with simplicial cones, not a subdivision of the
   pieces of (a).

   Caveat: `ContactPresentation.contactFormula` and `contactPresentation_formula` do not assume
   `hg`. At an `m` where `m a_{ν,0} + a_{ν,1} = 0` for some `ν`, no primitive `a₀` exists, so the
   hypotheses of `ContactFormula` cannot be met and the formula holds vacuously at that `m`. The
   paper-named `proposition_7_5_a` and `proposition_7_5_b` assume `hg`, which rules this out: by
   `ContactPresentation.value_pos`, `m α_ν + e_ν > 0` on the nonempty cone `D_ν`, so
   `m a_{ν,0} + a_{ν,1} ≠ 0`.
6. **`E(g, f)` and `W_ex`.** Corollary 7.7 (a), (c) hold for every finite set `E` with the property
   of Proposition 5.3 (`hE`, `hEP`), as in Section 5's notes; (b) quantifies over `c ∈ ℂ^×` (for
   `c = 0` the definitions are not the paper's objects).
7. The remark after Definition 7.4 ("these definitions make sense at every slope") is an explanation,
   not a statement.
8. **Review.** The statements were reviewed for faithfulness to the paper (19 December 2026): all
   faithful and true, no change needed. The statements added on 20 December 2026 (modules
   `ContactPresentation`, `ContactSubdivision`, `SliceCancellation`, and the paper-named
   `proposition_7_5_a`, `proposition_7_5_b`, `theorem_7_6_slice`) were re-audited against the paper
   on 20 December 2026: at least as strong as the paper, with no vacuity in the paper-named
   statements (see the caveat in note 5 for the helpers without `hg`).
9. **Proofs.** They follow the paper's.
   * Lemma 7.3 (a): cone charts (`ConeCharts`: Lemma 3.2 and Lemma 3.3 over `ℂ`, with every chart
     point realizing a value of the leading-term map) for `rv(g^p)` on
     `{(rv(g), rv(f)) ∈ Ω_{q,c}}`; each chart contributes `χ_b(D_ν ∩ ℓ_ν^{-1}(I)) [Z_ν(ℂ)] [𝔾_m]^{k_ν}`;
     radial invariance of `χ_b` on cones by Lemma 4.1 and rational scaling. Lemma 7.3 (b): the
     antidiagonal locus is the disjoint union of the `Y^{1/d}_q(c)`, `c^d = −1` (residue roots of
     `X^d + 1` are complex).
   * Proposition 7.5 (a): a presentation is built from Lemma 3.2 over `ℂ` and Lemma 3.3 over `ℂ`
     (the pieces of the graph of the labels, with the monomial change of coordinates as the chart).
     For any presentation, the volumes of preimages of the labels are computed through the lifts
     (`IsConePresentation`), and Corollary 4.3 applies on each piece.
     (b): every relatively open rational cone of `Γ^k` is a finite disjoint union of relatively open
     simplicial cones (triangulations of bounded rational polyhedra in `ℚ^k`, transferred to `Γ^k`
     through sign conditions of rational linear forms); on a simplicial cone the slice is an open
     simplex or has an open ray as a factor.
   * Theorem 7.6: the contact set and `{gf ≠ 0, rv(U) = c, 0 < p v(g) < p/m}` are presented by
     lifts of `RV`-objects with the same underlying set (built from the uniform exact presentation,
     with the lifting coordinate `b` replaced by `z ∈ rv(t)^♯` through Hensel's lemma), so they have
     the same volume; Lemma 7.3 (a) with `χ_b((0, p/m)) = −1` concludes.
10. **Remark 8.2.** The remark says that the proof of Theorem 7.6 shows that the integrand
    `C_{q,c;m}(α) − D_q(c)` vanishes when the exact fibers are uniformly presented. This is
    `contactSlice_integrand_eq_zero`, for every `m ∈ ℤ⁺` and every rational `α ∈ (0, 1)`, under the
    hypotheses of `theorem_7_6`. Here `C_{q,c;m}(α) = 𝒮_{g^m (U − c)}([v(U − c) > 0, m v(g) = α])` is
    `contactSliceClass`, defined over `𝕊₀`, since `α` is a rational value. The proof is that of
    Theorem 7.6, with `0 < m v(g) < 1` replaced by `m v(g) = α`. The slice is compared with
    `{gf ≠ 0, rv(U) = c, p v(g) = pα/m}`, whose volume is `χ_b({pα/m}) D_q(c) = D_q(c)` by
    Lemma 7.3 (a). So `C_{q,c;m}(α) = D_q(c)` (`contactSliceClass_eq_dq`, also named
    `theorem_7_6_slice`). The sign agrees with
    Theorem 7.6: integrating over `(0, 1)`, where `χ_b((0, 1)) = −1`, gives `C_q(c; m) = −D_q(c)`.
