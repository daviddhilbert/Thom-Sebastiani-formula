# A local Thom–Sebastiani formula for all exponents

This repository contains a paper, and later its Lean 4 formalization, on the motivic Milnor
fiber of `g^N + f^M` for two regular functions `g`, `f` vanishing at a point of a smooth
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
- [`AllExponent`](AllExponent): the Lean 4 library (in progress).
- [`verification/AxiomAudit.lean`](verification/AxiomAudit.lean): the axiom audit.

## Building the paper

The paper is written for the Tectonic engine:

```
tectonic paper/all-exponent.tex
```

## Formalization

The Lean 4 library `AllExponent` is built on
[diamond-integral](https://github.com/daviddhilbert/diamond-integral) (release
`formalization-v1.0`), which formalizes the motivic Milnor fiber as a motivic volume,
[Fubini-theorems](https://github.com/daviddhilbert/Fubini-theorems) and
[integration-in-ACVF](https://github.com/daviddhilbert/integration-in-ACVF). The pins of all
dependencies are those of that release of diamond-integral, with Lean 4.35.0 and Mathlib
`56a0058`.

So far the library contains only its starting point: the motivic Milnor fiber of a complex
polynomial as the motivic volume of `{x : rv f(x) = rv t}` (Forey–Yin, Remark 8.15), taken from
diamond-integral. The results of the paper are not formalized yet.

Build and audit:

```
lake exe cache get
lake build
lake env lean verification/AxiomAudit.lean
```

The audit fails if a declaration of the library depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (a `sorry` shows up as `sorryAx`), or if the library declares
an axiom. Continuous integration runs both steps on every push.

## License

Everything in this repository, the paper included, is licensed under the Apache License,
Version 2.0. See [LICENSE](LICENSE).
