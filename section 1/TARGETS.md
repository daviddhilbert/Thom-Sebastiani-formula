# Section 1 targets

Section 1 (Introduction) of the paper `paper/all-exponent.tex`. Section 1 itself has no
declarations: the Main Theorem of the introduction is formalized in Section 8 (namespace
`AllExponent.Section8`, module `AllExponentSection8.Tube`), and the identification in (d) with the
formula of Fichou and Yin in Section 10 (namespace `AllExponent.Section10`, module
`AllExponentSection10.Tube`). The rows below point to those declarations.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

The statements are closed statements on the tube `𝒳` of the origin of an affine variety
`X = V(F) ⊆ 𝔸^n` (`AllExponent.Section8.tubeC F`, Section 2's `varietyTube` regarded over `ℂ`; for
no equations, `𝔸^n`), for complex polynomials `g`, `f` with `g(0) = 0`. See note 4 of Section 8's
`TARGETS.md` for how this matches the paper's setting.

| Paper | Lean | Status |
| --- | --- | --- |
| Main Theorem (a): the formula (1.1) for all exponents | `AllExponent.Section8.main_theorem_a` | proved |
| Main Theorem (b): finiteness of the jumps | `AllExponent.Section8.main_theorem_b` | proved |
| Main Theorem (c): the finite set `W = W_sl ∪ W_ex` of (5.6), containing the walls, outside which the contact terms vanish | `AllExponent.Section8.main_theorem_c` | proved |
| Main Theorem (d): above `W`, all corrections vanish | `AllExponent.Section8.main_theorem_d` | proved |
| Main Theorem (d): above `W`, (1.1) is the formula of Fichou and Yin, Theorem 5.37, for `ℓ = 2` | `AllExponent.Section10.main_theorem_d_fy` | proved |
| The terms `𝒮_h` of (1.1) on the tube are the motivic Milnor fibers | `AllExponent.Section8.milnorOpC_tubeC`, `AllExponent.Section8.milnorSumPow_tubeC` (Section 2's `milnorOp` of the polynomials on `𝒳`), with `AllExponent.Section2.milnorOp_variety_eq_exact_fiber`, `AllExponent.Section2.milnorOp_smooth_hasLimit`, `AllExponent.Section2.milnorOp_affine_eq_milnorClass` | proved |
