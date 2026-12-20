# Section 7 targets

Section 7 (The region of equal order) of the paper `paper/all-exponent.tex`. Angular inputs on the ray of slope `N/M`, contact terms and their cancellation.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026).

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
| Proposition 7.5 (a): pieces, the presentation, the classes `E_ν(m)`, the formula | `ConePiece`, `IsConePresentation`, `contactDomain`, `contactLabelsA`, `contactLabels`, `contactKummerDomain`, `ContactFormula`, `proposition_7_5_a` | `ContactPieces` | proved |
| Proposition 7.5 (b) | `IsSimplicialCone`, `proposition_7_5_b` | `ContactSimplicial` | proved |
| Theorem 7.6 (cancellation) | `theorem_7_6` | `Cancellation` | proved |
| Corollary 7.7 (support of the contact terms), (a), (b), (c) | `corollary_7_7_a`, `corollary_7_7_b`, `corollary_7_7_c` | `Cancellation` | proved |

## Notes

1. **Generality.** As in Sections 4–6, the tube `𝒳` is replaced by any `A ⊆ VF^n` definable over
   `ℂ`, and `g`, `f` by maps definable over `ℂ`. Where the paper uses `v(g) > 0` on the tube
   (Theorem 7.6: `0 < m v(g(x)) < 1` and `(rv(g(x)), rv(f(x))) ∈ Ω_{q,c}` on the contact set;
   Proposition 7.5: the coefficients `A_j ≥ 0`), it is the hypothesis
   `hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)` (zeros of `g` allowed); Corollary 7.7
   inherits it.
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
   rational cones `D_ν ⊆ Γ^{k_ν}` with integral vectors `ℓ_ν`, `ℓ_ν · t > 0` on `D_ν`. "`I ⊆ ℚ⁺`" is
   read as `I ⊆ Γ_{>0}`. The sentence after the lemma (`D_q(c)` lies in the image of `K Var_ℂ`) is
   the formula for `D_q(c)` in (a).
5. **Proposition 7.5.** "Pieces `Z_ν × D_ν^♯` as in Lemma 3.3 with functions `G_ν`, `H_ν`
   representing `rv(g)` and `rv(U − c)`" is `IsConePresentation` on `{g ≠ 0, 0 < v(U − c) < ∞}` (the
   set to which the paper applies Lemma 3.2): the volume of every preimage under
   `(rv(g), rv(U − c))` is computed piecewise, with the functions `z^α u^a` that Lemma 3.3 gives. The
   value functions `α_ν`, `e_ν` are positive on `D_ν`. `E_ν(m)` is the class of Corollary 4.3,
   `[X_{h,e}] [𝔾_m]^{k_ν − 1}`, written as in `corollary_4_3` (the formula holds for every admissible
   choice of `e`, `a₀` and `X_{h,e}`). (b) uses simplicial cones (`IsSimplicialCone`: the open cone
   over `r` linearly independent integral vectors, of dimension `r`).
6. **`E(g, f)` and `W_ex`.** Corollary 7.7 (a), (c) hold for every finite set `E` with the property
   of Proposition 5.3 (`hE`, `hEP`), as in Section 5's notes; (b) quantifies over `c ∈ ℂ^×` (for
   `c = 0` the definitions are not the paper's objects).
7. The remark after Definition 7.4 ("these definitions make sense at every slope") is an explanation,
   not a statement.
8. **Review.** The statements were reviewed for faithfulness to the paper (19 December 2026): all
   faithful and true, no change needed.
9. **Proofs.** They follow the paper's.
   * Lemma 7.3 (a): cone charts (`ConeCharts`: Lemma 3.2 and Lemma 3.3 over `ℂ`, with every chart
     point realizing a value of the leading-term map) for `rv(g^p)` on
     `{(rv(g), rv(f)) ∈ Ω_{q,c}}`; each chart contributes `χ_b(D_ν ∩ ℓ_ν^{-1}(I)) [Z_ν(ℂ)] [𝔾_m]^{k_ν}`;
     radial invariance of `χ_b` on cones by Lemma 4.1 and rational scaling. Lemma 7.3 (b): the
     antidiagonal locus is the disjoint union of the `Y^{1/d}_q(c)`, `c^d = −1` (residue roots of
     `X^d + 1` are complex).
   * Proposition 7.5 (a): cone charts for `(rv(g), rv(U − c))` and Corollary 4.3 on each piece.
     (b): every relatively open rational cone of `Γ^k` is a finite disjoint union of relatively open
     simplicial cones (triangulations of bounded rational polyhedra in `ℚ^k`, transferred to `Γ^k`
     through sign conditions of rational linear forms); on a simplicial cone the slice is an open
     simplex or has an open ray as a factor.
   * Theorem 7.6: the contact set and `{gf ≠ 0, rv(U) = c, 0 < p v(g) < p/m}` are presented by
     lifts of `RV`-objects with the same underlying set (built from the uniform exact presentation,
     with the lifting coordinate `b` replaced by `z ∈ rv(t)^♯` through Hensel's lemma), so they have
     the same volume; Lemma 7.3 (a) with `χ_b((0, p/m)) = −1` concludes.
