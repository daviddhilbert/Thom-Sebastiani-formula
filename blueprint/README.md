# Blueprint

Published at <https://daviddhilbert.github.io/Thom-Sebastiani-formula/>
([dependency graph](https://daviddhilbert.github.io/Thom-Sebastiani-formula/dependency-graph.svg)).

This blueprint follows the paper *A local Thom–Sebastiani formula for all exponents*
([`paper/all-exponent.pdf`](../paper/all-exponent.pdf)) and links its items to the Lean
formalization. Sections and numbers are the paper's. Each node is one item: every numbered
definition, lemma, proposition, theorem, corollary, remark, example and equation, the Main Theorem
of the introduction, and every notion defined in running text that a later statement uses (these
are numbered by their subsection, as §2.3). Each node has a status (formalized, partial, not
formalized); the reason for each partial or unformalized one follows the notes of the section's
`TARGETS.md`.

## Files

- `nodes.json`: the registry. One entry per node: paper number and label, statement, proof
  outline, dependencies, formalization status and note, and the Lean declarations with their
  anchors (provider, file, line).
- `sections.json`: the section titles and introductions.
- `src/content.tex` and `src/source-links.tsv` are generated from these two files; do not edit
  them by hand.
- `proof-source-manifest.json`: the revision the source links point to, the provider pins, and
  fingerprints of the paper, the root module, the axiom audit and the dependency manifests.
- `scripts/check.py`: validation and regeneration; `scripts/lean_anchors.py`: the declaration
  index of this repository and its providers.

## Build and check

The declaration index reads the Lean sources of this repository and of the six providers at
their pinned revisions (diamond-integral, hilbert-mathlib, Fubini-theorems, integration-in-ACVF,
special-transformations, ACVF-QE). In a checkout that has been built they are in
`.lake/packages`; otherwise clone them there at the revisions of `lake-manifest.json` (as the
workflow does), or point `BLUEPRINT_PACKAGES` at a directory holding them. Then, with Python,
Graphviz and its development headers available, at the repository root:

```sh
python -m pip install -r blueprint/requirements.txt
python blueprint/scripts/check.py
leanblueprint web
python blueprint/scripts/check.py --rendered
```

Open `blueprint/web/index.html` and select **Open the theorem dependency graph**. The print
version is `src/print.tex` (`leanblueprint pdf`, or any LaTeX engine run in `src`).

After an edit of `nodes.json` or `sections.json`, or a change of the Lean sources, run
`python blueprint/scripts/check.py --write` to regenerate the TeX and the links and to refresh
the anchors and fingerprints; `--revision <commit>` moves the links to a new pushed commit. The
check fails when a declaration has moved, lies in a module that the root `AllExponent` does not
import, or when the Lean sources differ from the linked revision.

The workflow `.github/workflows/blueprint.yml` runs these steps on GitHub and publishes the site
with GitHub Pages (source: GitHub Actions) on every push to `main` that touches its inputs.

## Reuse and attribution

The scaffolding, the clickable graph helper and the validation approach are adapted from the
blueprint of [diamond-integral](https://github.com/daviddhilbert/diamond-integral/tree/main/blueprint),
itself adapted from the MIT-licensed blueprints of
[Fubini-theorems](https://github.com/daviddhilbert/Fubini-theorems/tree/main/blueprint) and
[ACVF-QE](https://github.com/daviddhilbert/ACVF-QE/tree/main/blueprint), which credit the
special-transformations blueprint; `src/dependency_graph.py` keeps its MIT notice. The renderer
is Patrick Massot's `leanblueprint` 0.0.20. Like the rest of the repository, the blueprint is
licensed under the Apache License 2.0 (see the repository README).
