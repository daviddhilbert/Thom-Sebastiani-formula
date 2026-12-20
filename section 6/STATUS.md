# Section 6 status

* 19 December 2026: every target stated, reviewed for faithfulness to the paper (two fixes applied)
  and proved: `Basic`, `StepIntegrals`, `Rescaling` (Lemma 6.1) and `Tails` (Proposition 6.2). All
  four modules are imported by the section root. `lake build` passes with no warning from Section 6 files; the axiom audit
  passes (760 declarations). Statements checked against the reviewed versions (textually, and the
  elaborated types of Lemma 6.1).
* 20 December 2026: notes and docstrings updated for the revised paper, in which Lemma 6.1 no longer
  assumes that the `φ_i` have no zeros and the proof of Proposition 6.2 says where it uses
  `v(g) > 0` on the tube. No statement or proof changed.
