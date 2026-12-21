# A local Thom–Sebastiani formula for all exponents

This repository contains a paper, and its Lean 4 formalization, on the motivic
Milnor fiber of `g^N + f^M` for two regular functions `g`, `f` vanishing at a point of a smooth
complex variety, for all positive integers `N`, `M`.

The formula consists of the terms of the local Thom–Sebastiani formula of Fichou and Yin
(*Motivic integration and Milnor fiber*, arXiv:1810.03561), together with three corrections:

- two sums of jumps of step functions attached to the valuative slices of `f` and `g`;
- a contact term on the ray of slope `N/M`.

Above an explicit threshold all corrections vanish. This removes the hypothesis
"sufficiently large" from the formula of Fichou and Yin, also for sums of several powers.

The proofs use neither resolution of singularities nor cross-sections of the valuation. Every
term is a motivic volume in the sense of Forey and Yin, *Bounded integral and motivic Milnor
fiber* ([diamond-integral](https://github.com/daviddhilbert/diamond-integral)), over the field
of complex Laurent series.

## Contents

- [`paper/all-exponent.tex`](paper/all-exponent.tex): the paper, with its compiled
  [PDF](paper/all-exponent.pdf).
- `section 1`, ..., `section 11`: the Lean 4 formalization, one folder and one library
  `AllExponentSectionN` per section of the paper, each with `TARGETS.md` (the
  statements of the section and their Lean names and status), `STATUS.md` and `HANDOFF.md`;
  [`AllExponent.lean`](AllExponent.lean) imports them all.
- [`verification/AxiomAudit.lean`](verification/AxiomAudit.lean): the axiom audit.
- [`blueprint/`](blueprint/README.md): the blueprint, published at
  <https://daviddhilbert.github.io/Thom-Sebastiani-formula/>: every item of the paper with its
  statement, dependencies, formalization status and links to the Lean declarations, and a
  [dependency graph](https://daviddhilbert.github.io/Thom-Sebastiani-formula/dependency-graph.svg).

## Building the paper

The paper is written for the Tectonic engine:

```
tectonic paper/all-exponent.tex
```

## Formalization

The Lean 4 formalization follows the paper section by section: the folder `section N` holds
the library `AllExponentSectionN`, and the root library `AllExponent` imports them all. It is
built on
[diamond-integral](https://github.com/daviddhilbert/diamond-integral) (release
`formalization-v1.0`), which formalizes the motivic Milnor fiber as a motivic volume,
[Fubini-theorems](https://github.com/daviddhilbert/Fubini-theorems) and
[integration-in-ACVF](https://github.com/daviddhilbert/integration-in-ACVF). The pins of all
dependencies are those of that release of diamond-integral, with Lean 4.35.0 and Mathlib
`56a0058`.

The formalization covers Sections 2–10. Section 1 has no statements of its own: the Main Theorem
of the introduction is stated and proved in Section 8, and its identification with the formula of
Fichou and Yin in Section 10 ([`section 1/TARGETS.md`](section%201/TARGETS.md) points to the
declarations). Section 11 (Examples) is not formalized.

Section 2 (Preliminaries) is formalized in full; [`section 2/TARGETS.md`](section%202/TARGETS.md)
lists its statements with their Lean names. It contains:

- the ground `ℂ((t))`, the smaller base `ℂ ∪ ℚ` of Fichou and Yin, and the tube of the point;
- equations (2.1)–(2.4): the monomial evaluation of the bounded retraction, the values of the
  bounded Euler characteristic (also on convex polyhedra), the Kummer description of the
  comparison `Θ`, and the motivic volume of a set with a monomial decomposition;
- the operator `𝒮_h([D])` and its comparison with the motivic Milnor fiber of Denef and Loeser;
- the operators `R_m` and Lemma 2.1;
- the angular category `RV^ac_ϑ[*]` of Fichou and Yin over `ℂ ∪ ℚ`, the operators `Π̇_ϑ` and
  `Π̈_ϑ`, the evaluation at `rv(t)`, the convolutions `Ψ_ϑ`, and Remark 2.2.

A few inputs are used in the form in which the paper cites them, for instance Hensel's lemma for
an étale chart; the notes of `TARGETS.md` list them.

Section 3 (Uniform preparation) is formalized in full as well;
[`section 3/TARGETS.md`](section%203/TARGETS.md) lists its statements with their Lean names. It
contains:

- Lemma 3.1 (elimination): the fiber over a tuple `a` of a set definable over `ℂ`, also with
  `RV`- or `Γ`-parameters (in particular rational values), depends only on the leading terms of
  finitely many complex polynomials in `a`;
- Lemma 3.2 (lifts retaining the labels), uniformly in the `VF`-parameters, over `ℂ ∪ ℚ` and
  over `ℂ`;
- Lemma 3.3 (homogeneous decomposition):
  - over `ℂ`, with relatively open rational polyhedral cones;
  - with rational value parameters, with relatively open rational polyhedra;
  - with residue factors that are constructible over `ℂ`;
  - for sets in `RV₀^n`, by the partition according to the vanishing coordinates;
- the remark after Lemma 3.3: the value set of each piece spans `ℚ^k`.

Section 4 (Motivic volumes of prepared sets) is formalized in full;
[`section 4/TARGETS.md`](section%204/TARGETS.md) lists its statements with their Lean names. It
contains:

- Lemma 4.1 (polyhedral Fubini for the bounded Euler characteristic);
- Lemma 4.2 (evaluation of motivic volumes on prepared pieces) and Corollary 4.3, with the
  Kummer varieties `X_{h,e}`;
- Lemma 4.4 (scalar invariance) and Lemma 4.5 (integration over a value coordinate);
- leading-term maps, presentations (4.1) and the angular class `∫^ac[A, ρ]`;
- Lemma 4.6 (the angular class does not depend on the presentation), in both cases of the paper,
  with no hypothesis, following the paper's proof by germs of labelled classes at a label;
- Lemma 4.7 (the convolutions of an angular class as volumes).

As in the paper, Lemmas 4.4–4.7 hold for every set definable over `ℂ ∪ ℚ`, not only for subsets
of the tube.

Section 5 (Walls and exceptional pairs) is formalized in full;
[`section 5/TARGETS.md`](section%205/TARGETS.md) lists its statements with their Lean names. It
contains:

- the slice functions (5.1) and Proposition 5.1 (the walls of the slice functions), with the
  computation on slices of open orthants from its proof;
- the jumps (5.5), which vanish off the walls, and the intrinsic set of points where a slice
  function is not locally constant;
- Definition 5.2 (uniform exact presentations) and Proposition 5.3 (exceptional pairs);
- the statements after Proposition 5.3, and the sets `W_ex`, `W` and the number `ρ(g, f)` of (5.6).

The integral `∫_I A_g(s) dχ_b(s)` of Proposition 5.1 (b) is defined, as in the paper, as a finite
sum over the cells cut out by the walls. Proposition 5.1 is stated for every set definable over `ℂ ∪ ℚ`,
and Proposition 5.3 for every set definable over `ℂ`. Proposition 5.1 is proved through Lemma 4.5;
of the computation (5.2)–(5.4) in the paper's proof, only the constancy on slices of one open orthant
is formalized.

Section 6 (The two tails) is formalized in full;
[`section 6/TARGETS.md`](section%206/TARGETS.md) lists its statements with their Lean names. It
contains:

- the regions of unequal order and the tails `T_g` and `T_f`;
- Lemma 6.1 (rescaling), for every tuple `φ` of functions definable over `ℂ`;
- the integrals of a step function over `(q, ∞)` and `(0, t₀]` as sums of its jumps;
- Proposition 6.2 (both tails and both attaching identities).

These results are stated for any set `A` and functions `g`, `f` definable over `ℂ`. Proposition 6.2
takes `v(g) > 0` and `v(f) > 0` on `A` as hypotheses, where the paper uses them; they hold on the
tube.

Section 7 (The region of equal order) is formalized in full;
[`section 7/TARGETS.md`](section%207/TARGETS.md) lists its statements with their Lean names. It
contains:

- the classes `B_{N,M}` (Definition 7.1) and the two formulas (7.1) for their images;
- the sets `Y^γ_q(c)` and the classes `D_q(c)` (Definition 7.2);
- Lemma 7.3 (radial invariance), both parts, with `Vol(Y^γ_q(c)) = D_q(c)` for every `γ`;
- the contact classes and contact terms (Definition 7.4), and Proposition 7.5: (a) for every
  presentation of the contact set by pieces as in Lemma 3.3, and (b) a simplicial subdivision of
  those pieces;
- Theorem 7.6 (cancellation), also on each slice `m v(g) = α` that enters Remark 8.2, and
  Corollary 7.7 (support of the contact terms).

These results are stated for any set `A` and functions `g`, `f` definable over `ℂ`. Proposition 7.5,
Theorem 7.6 and Corollary 7.7 take `v(g) > 0` on `A` as a hypothesis, where the paper uses it; it
holds on the tube.

Section 8 (The formula for all exponents) is formalized in full;
[`section 8/TARGETS.md`](section%208/TARGETS.md) lists its statements with their Lean names. It
contains:

- the decomposition of the Milnor fiber of `g^N + f^M` by comparing `N v(g)` and `M v(f)`, and the
  contribution `∑_{c^d = −1} C_q(c; N)` of the region `N v(g) = M v(f) < 1`;
- Theorem 8.1 (a)–(d) with (8.1), for any set `A` and functions `g`, `f` definable over `ℂ`, with
  `v(g) > 0` on `A` as the only hypothesis;
- Remark 8.2: the slices `𝒞_{q,c;m}(α)` as combinations of the classes `E_ν(m)` of Proposition 7.5
  with constructible coefficients, the contact term `K_q(d)` as an integral over `(0, 1)`, and the
  vanishing of the integrand under uniform exact presentations;
- the Main Theorem of the introduction, (a)–(d), as closed statements on the tube of the origin of an
  affine variety `X = V(F) ⊆ 𝔸^n`, for complex polynomials `g`, `f` with `g(0) = 0`, with `W` the
  set (5.6) in (c) and (d); there the left side is the motivic volume of the nonarchimedean Milnor
  fiber of `g^N + f^M`, which Section 2 compares with the motivic Milnor fiber of Denef and Loeser.

In (d) the corrections vanish and the formula reduces to
`𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M})`; that this is the formula of Fichou–Yin,
Theorem 5.37, for `ℓ = 2` is the subject of Section 10.

The numbered results of Section 9 (Several powers) are formalized;
[`section 9/TARGETS.md`](section%209/TARGETS.md) lists its statements with their Lean names. It
contains:

- Proposition 9.1 (a) and (b), the formula for `g^N + P(f)`, for every nonzero complex polynomial
  `P` without constant term, with `M` its lowest degree and `c_2` the coefficient of `Y^M`; (b) gives
  `C_{q,P}(c; N) + D_q(c) = 0` off the exceptional pairs for the `c` with `c_2 c^d = −1`, which are
  the `c` that enter `K_{q,P}`;
- the arrangement of Fichou and Yin: the weight sequences `ϑ^{(i)}`, the slices `S_i` and their
  angular classes `B_i`, with `B_2 = B_{N,M}`;
- Lemma 9.2, `Ψ_{ϑ^{(i)}}(B_i) = A_i`, with no hypothesis on the exact fibers, and Lemma 9.3,
  `A_i = L_i` under uniform exact presentations;
- Theorem 9.4 (a) and (b), for exponents `M = m_2 < … < m_ℓ` and any `N`.

These results are stated for any set `A` and functions `g`, `f` definable over `ℂ`. Proposition 9.1
(a) and Theorem 9.4 (a) take `v(g) > 0` and `v(f) > 0` on `A`, and the parts (b) take `v(g) > 0`;
both hold on the tube.

Section 10 (Comparison with the formula of Fichou and Yin) is formalized in full, except Remarks
10.4 and 10.5; [`section 10/TARGETS.md`](section%2010/TARGETS.md) lists its statements with their
Lean names. It contains:

- the objects of Fichou and Yin that the section uses, defined without a cross-section: the sets
  `𝒳^♯_{h,γ}` of [FY, Notation 5.29], the two conditions of [FY, Definition 5.23], and the angular
  integral `∫^ac_ϑ` of [FY, Remark 5.27];
- Proposition 10.1 (a) and (b);
- Remark 10.2: the maps `g_i^N ⊕ f_i^{b'_i}`, which are the inputs of [FY, Theorem 5.37] read as in
  the remark; their angular classes are the classes `B_i` of Section 9, with `B_{N,M}` at `i = 2`,
  and the convolutions of their angular integrals in the sense of Fichou and Yin are those of the
  `B_i`;
- Theorem 10.3, the formula of [FY, Theorem 5.37] for all `m_2 < … < m_ℓ` and `N/m_2 > ρ(g, f)`,
  without [FY, Hypothesis 5.35], for any set `A` with `v(g) > 0` and `v(f) > 0`, and as a closed
  statement on the tube of the origin for complex polynomials with `g(0) = f(0) = 0`;
- the identification announced in the Main Theorem (d): on the tube, for complex polynomials with
  `g(0) = 0`, the reduced formula is the formula of [FY, Theorem 5.37] for `ℓ = 2`.

The sets `𝒳^♯_{h,γ}` are the scalar case of [FY, Notation 5.29]. The second condition of
[FY, Definition 5.23] is formalized in a sufficient strengthening, the uniform form that
[FY, Remark 5.27] uses: the fibers are presented by one presentation whose objects depend only on
the leading terms. The angular integral is built from a chosen such presentation, and its
convolutions are proved not to depend on the choice. Theorem 10.3 is the section-free form of
[FY, Theorem 5.37], with the inputs corrected as in Remark 10.2, for `A`, `g`, `f` definable over
`ℂ`. Remark 10.4 (the dictionary with the twistback) is outside the formalization, and Remark
10.5 is not used in the paper.


Build and audit:

```
lake exe cache get
lake build
lake env lean verification/AxiomAudit.lean
```

The audit fails if a declaration of the formalization depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (a `sorry` shows up as `sorryAx`), or if the formalization
declares an axiom. Continuous integration runs both steps on every push.

## License

Everything in this repository, the paper included, is licensed under the Apache License,
Version 2.0. See [LICENSE](LICENSE).
