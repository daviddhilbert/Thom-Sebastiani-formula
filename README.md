# A local Thom–Sebastiani formula for all exponents

This repository contains a paper, and its Lean 4 formalization (in progress), on the motivic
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

- [`paper/all-exponent.tex`](paper/all-exponent.tex): the paper (draft), with its compiled
  [PDF](paper/all-exponent.pdf).
- `section 1`, ..., `section 11`: the Lean 4 formalization, one folder and one library
  `AllExponentSectionN` per section of the paper (in progress), each with `TARGETS.md` (the
  statements of the section and their Lean names and status), `STATUS.md` and `HANDOFF.md`;
  [`AllExponent.lean`](AllExponent.lean) imports them all.
- [`verification/AxiomAudit.lean`](verification/AxiomAudit.lean): the axiom audit.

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

Section 3 (Uniform preparation) is formalized as well;
[`section 3/TARGETS.md`](section%203/TARGETS.md) lists its statements with their Lean names. It
contains:

- Lemma 3.1 (elimination): the fiber over a tuple `a` of a set definable over `ℂ`, also with
  `RV`- or `Γ`-parameters (in particular rational values), depends only on the leading terms of
  finitely many complex polynomials in `a`;
- Lemma 3.2 (lifts retaining the labels), uniformly in the `VF`-parameters, over `ℂ ∪ ℚ` and
  over `ℂ`;
- Lemma 3.3 (homogeneous decomposition), over `ℂ` with relatively open rational polyhedral cones,
  and with rational value parameters with relatively open rational polyhedra;
- the remark after Lemma 3.3: the value set of each piece spans `ℚ^k`.

Two points of Lemma 3.3 are not formalized:

- the residue factors are proved definable over `ℂ`, but their constructibility is not restated;
- the reduction of sets in `RV₀^n` to sets in `(RV^×)^n`, by the vanishing coordinates, is left
  out.

The results of Sections 4–11 are not formalized yet.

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
