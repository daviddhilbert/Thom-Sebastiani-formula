# Section 6 targets

Section 6 (The two tails) of the paper `paper/all-exponent.tex`: rescaling of value conditions for a
power `h^m`, and the contributions of the two regions where one function dominates, as sums of jumps.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026).

All declarations are in the namespace `AllExponent.Section6`. The section has no numbered equations.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Sets of values: `(q, ∞)`, `(a, b]`, `mI`; they are rational polyhedral; `m(q, ∞) = (mq, ∞)`, `m(a, b] = (ma, mb]` | `ratIoi`, `ratIoc`, `scaleSet`, `isRationalPolyhedralSet_ratIoi`, `isRationalPolyhedralSet_ratIoc`, `isRationalPolyhedralSet_scaleSet`, `scaleSet_ratIoi`, `scaleSet_ratIoc` | `Basic` | proved |
| `D₀ ∩ {v(φ) ∈ I}` and `𝒮_h([D₀ ∩ {v(φ) ∈ I}])` for a tuple `φ = (φ_1, …, φ_s)` | `valueRestrictTuple`, `valueRestrictTuple_definable`, `valueRestrictTuple_subset`, `milnorOnValuesTuple` | `Basic` | proved |
| `h^m`; `𝒮_h([A])`; the zero set `Z_φ` over `ℂ` and `𝒮_h([Z_φ])` | `powMap`, `powMap_graph_definable`, `milnorOpC`, `zeroLocusC`, `zeroLocusC_definable`, `zeroLocusC_subset`, `milnorOpZero` | `Basic` | proved |
| The regions `N v(g) < M v(f)`, `M v(f) < N v(g)`; `g^N + f^M`, `𝒮_{g^N + f^M}`; the tails `T_g`, `T_f` | `regionLt`, `regionLt_definable`, `regionLt_subset`, `sumPowMap`, `milnorSumPow`, `tailG`, `tailF` | `Basic` | proved |
| Lemma 6.1 (rescaling); its case `s = 1` | `lemma_6_1`, `lemma_6_1_one` | `Rescaling` | proved |
| Proof of Proposition 6.2: integrals of step functions over `(q, ∞)` and `(0, t₀]` as sums of jumps; reversal of order under `t' = 1/w` | `stepIntegral_ratIoi`, `stepIntegral_ratIoc`, `leftLimit_comp_inv` | `StepIntegrals` | proved |
| Proof of Proposition 6.2: `T_g = 𝒮_{g^N}([v(f) > 1/M])`, `T_f = 𝒮_{f^M}([v(g) > 1/N]) = 𝒮_{f^M} − 𝒮_{f^M}([0 < v(g) ≤ 1/N])`; `T_g = 𝒮_{g^N}([Z_f]) + R_N ∫_{(q,∞)} A_g dχ_b`, `T_f = 𝒮_{f^M} − R_M ∫_{(0,1/q]} Ã_f dχ_b` | `tailG_eq_milnor`, `tailF_eq_milnor`, `tailF_eq_sub`, `tailG_eq_stepIntegral`, `tailF_eq_stepIntegral` | `Tails` | proved |
| Proposition 6.2 (a) (the two tails), each tail and both together | `proposition_6_2_a_g`, `proposition_6_2_a_f`, `proposition_6_2_a` | `Tails` | proved |
| Proposition 6.2 (b) (the attaching identities), each and both together | `proposition_6_2_b_g`, `proposition_6_2_b_f`, `proposition_6_2_b` | `Tails` | proved |
| Proposition 6.2 | `proposition_6_2` | `Tails` | proved |

## Notes

1. **Generality.** As in Sections 4 and 5, the tube `𝒳` is replaced by any `A ⊆ VF^n` definable
   over `ℂ`, and `g`, `f`, `h`, `φ` by maps definable over `ℂ` (`C_base`). Lemma 6.1 needs data
   over `ℂ`, not over `𝕊₀`: its proof uses that the value sets of the pieces are cones (for
   `D₀ = {v(x) = 1/2}`, `h = x`, `m = 2` the identity fails). Section 5's slice functions, walls
   and jumps are applied to `setCToS0 A`, `mapCToS0 g`, `mapCToS0 f`.
2. **Lemma 6.1.** As in the paper, the `φ_i` may vanish on `D₀`: since `I ⊆ Γ^s`, a point where
   some `φ_i` vanishes lies in neither `{v(φ) ∈ I}` nor `{v(φ) ∈ mI}`. `mI` is `{m s : s ∈ I}`,
   written multiplicatively (`scaleSet`).
3. **The tails.** `T_g` and `T_f` are the motivic volumes of the parts of the Milnor fiber
   `{rv(g^N + f^M) = rv(t)}` in the regions `N v(g) < M v(f)` and `M v(f) < N v(g)`, with `v(0) = ∞`
   (`regionLt A h₁ h₂ a b` is `{v(h₁^a) < v(h₂^b)}`, for positive integers `a`, `b`). On the tube, `g` and `f` vanish at `o`, so
   `v(g) > 0` and `v(f) > 0` on `𝒳`; in Lean these are hypotheses (`1 < Values.vfValueHom (g x)`),
   used only where the paper's proof uses them: for `T_f` and for the attaching identities. The
   formula for `T_g` holds without them.
4. **Sums over walls.** `∑_{w > q}`, `∑_{w ≥ q}` and `∑_w` run over any set of walls `W` of
   Proposition 5.1 (`IsSliceWallSet`); the jumps vanish off `W` (Section 5), so these are the
   paper's sums over all `w`, and the results do not depend on the choice of `W`.
5. **Review.** The statements were reviewed for faithfulness to the paper
   (19 December 2026): all faithful and true; two changes applied (positive exponents in `regionLt`,
   `tailG`, `tailF`; the zero set `zeroLocusC` kept over `ℂ`, so that Section 4's Lemma 4.4 applies
   to it in Section 9).
6. **Proofs.** Lemma 6.1 follows the paper's proof: Lemma 3.2 over `ℂ` and Lemma 3.3
   over `ℂ` give charts with cone value sets, uniform in the exponent and the value condition;
   Corollary 4.3 evaluates each chart for `h` and for `h^m`; `s' ↦ s'^m` maps the value set of `h^m`
   onto that of `h` (same `χ_b`); `R_m(X_{h,e}) ≅ X_{h^m, me}` by forgetting the coordinate
   `ε = h(z) c'^e`.
7. The remark after Proposition 6.2 (the endpoint conventions) is an explanation, not a statement.
