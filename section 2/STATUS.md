# Section 2 status

Started and worked on 18 December 2026. Library `AllExponentSection2`, root module
`AllExponentSection2` (imports every module below that has no `sorry`). The targets, their Lean
names and status are in `TARGETS.md`.

* `Ground.lean` (Section 2.1 and the maps of Section 2.2): done. The ambient `𝕌`, the ground
  `𝕊 = ℂ((t))` and the base `𝕊₀ = ℂ ∪ ℚ` (complex numbers in `VF`, rational values in `Γ`), the
  tubes of `𝔸^d` and of an affine variety, and the maps `∫`, `𝔼_b`, `χ_b`, `Θ`, `Vol` of the
  formalization of Forey–Yin over a ground context.
* `Integration.lean` (Section 2.2): done. Equations (2.1)–(2.4), the values (2.2) of `χ_b`, its
  values on open and closed convex polyhedra, invariance under rational affine maps and definable
  bijections, monomial decompositions (also those deleting exactly the vanishing coordinates), and
  `∫` as a ring isomorphism.
* `MilnorFiber.lean`, `MilnorOperator.lean` (Section 2.3): done. The operator `𝒮_h([D])` for a
  definable set `D` and a definable function `h`, its comparison with the motivic Milnor fiber of
  diamond-integral (Denef–Loeser on `𝔸^d`, Remark 8.15 on affine varieties, the smooth case under the
  étale-chart hypothesis), and `v(h(x)) = 1` on the Milnor slice.
* `Rm.lean` (Section 2.4): done. `R_m` on `K^μ̂ Var_ℂ` through the Kummer-coordinate description
  of `μ_{mN} ×^{μ_N} X`, Lemma 2.1 (a), (b), `P_m`, `P_1 = 1`.
* `Angular.lean` (Section 2.5): done. Weight sequences, the category `RV^ac_ϑ[*]` over `𝕊₀`,
  `K RV^ac_ϑ[*] / (P − 1)` as a `K RV[*]`-module, `Π̇_ϑ`, `Π̈_ϑ`, `Π_ϑ` (with the inductive step
  down to `ϑ = (1,1)`), `ev_t`, `Vol_t`, `Ψ̇_ϑ`, `Ψ̈_ϑ`, `Ψ_ϑ`, and Remark 2.2, for objects whose
  underlying sets correspond by any label-preserving definable bijection, of any degrees.
* `LeadingBall.lean` (Section 2.2): done. A prescribed leading ball has volume one: for every
  `u ∈ RV^×` with `{u}` definable, `𝔼_b([{u}]₁) = 1`, `∫ [u^♯] = [{u}]₁` and `Vol(u^♯) = 1`; more
  generally `𝔼_b([U]) = 1` for every object of `RV[k]` whose underlying set is a point. Checked as a
  single module (20 December 2026); not yet imported by the root.

Every row of `TARGETS.md` is proved; `lake build` and the axiom audit pass (257 declarations of the
formalization, 18 December 2026).

Not formalized (cited, see the notes of `TARGETS.md`): Hensel's lemma for an étale chart and the
existence of such a chart at a smooth point (diamond-integral's hypothesis `Milnor.EtaleChart` is
used); the presentation of every object of `VF_*` by lifts (Forey–Yin, Theorem 3.22); the
identification of the zeta function with the jet series for smooth `X ≠ 𝔸^d`; the internal product
of `K RV^ac_ϑ[*]`.
