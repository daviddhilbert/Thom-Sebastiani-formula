# Section 7 status

* 19 December 2026: every target stated, reviewed for faithfulness to the paper (no change needed)
  and proved: `Basic` (definitions, Definitions 7.1, 7.2, 7.4), `ConeCharts` (cone charts over `ℂ`),
  `AngularInputs` ((7.1)), `Radial` (Lemma 7.3), `ContactPieces` (Proposition 7.5 (a)),
  `ContactSimplicial` (Proposition 7.5 (b)) and `Cancellation` (Theorem 7.6, Corollary 7.7). All
  seven modules are imported by the section root. `lake build` passes with no warning from Section 7
  files; the axiom audit passes (855 declarations). Statements checked textually against the
  reviewed versions.
* 20 December 2026: Proposition 7.5 and the slice form of Theorem 7.6 claimed in Remark 8.2, in
  three new modules, all proved:
  * `ContactPresentation`: presentations by pieces as in Lemma 3.3, and (a) for every presentation;
  * `ContactSubdivision`: (b), as a simplicial subdivision of the pieces of a presentation;
  * `SliceCancellation`: `C_{q,c;m}(α) = D_q(c)` for rational `α ∈ (0, 1)`.

  Each module builds on its own with no warning. The axiom audit of Sections 1–7 with the three
  modules passes (895 declarations; 855 before). The statements were re-audited against the paper
  on 20 December 2026.
* 20 December 2026, later: the three modules are imported by the section root. The paper's names
  go to the paper-strength statements: `proposition_7_5_a` and `proposition_7_5_b`, new in
  `ContactSubdivision`. The earlier, weaker forms are renamed `proposition_7_5_a_volume` and
  `proposition_7_5_b_volume`. The slice form of Theorem 7.6 is also named `theorem_7_6_slice`.
  Docstrings are updated (`I ⊆ Γ_{>0}` in Lemma 7.3 (a)). `lake build AllExponentSection7` passes
  with no warning from Section 7 files; the axiom audit of Sections 1–7 through the section root
  passes (912 declarations).
