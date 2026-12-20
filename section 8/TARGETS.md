# Section 8 targets

Section 8 (The formula for all exponents) of the paper `paper/all-exponent.tex`, and the Main
Theorem of the introduction. The local Thom-Sebastiani formula for all exponents.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

Every row is proved (19 December 2026; the Main Theorem (c), (d) restated on 20 December 2026 to
provide the data of (5.6); Remark 8.2 with the classes `E_ν(m)` of Proposition 7.5 and the vanishing
of its integrand added on 20 December 2026; the earlier presentation by Lemma 4.5 renamed
`remark_8_2_presentation_cells`).

All declarations are in the namespace `AllExponent.Section8`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| `q = N/M = p/r`, `d = gcd(N, M)`: `N = dp`, `M = dr` | `slope_num`, `slope_den` | `Basic` | proved |
| Proof of Theorem 8.1: the region `N v(g) = M v(f) < 1` and its contribution; the scalar `(d c^{d−1})^{−1}` | `cancelRegion`, `cancelRegion_definable`, `cancelRegion_subset`, `cancelContribution`, `cancelScalar` | `Basic` | proved |
| Proof of Theorem 8.1: the decomposition of the Milnor fiber by comparing `N v(g)` and `M v(f)` | `milnorSumPow_decomposition` | `Decomposition` | proved |
| Proof of Theorem 8.1: the region `N v(g) = M v(f) < 1` contributes `∑_{c^d = −1} C_q(c; N)` | `cancelPiece`, `cancelRegion_milnorSlice_carrier`, `cancelPiece_pairwiseDisjoint`, `cancelPiece_volume`, `cancelContribution_eq` | `CancelRegion` | proved |
| Theorem 8.1 (a), equation (8.1) | `theorem_8_1_a` | `MainFormula` | proved |
| Theorem 8.1 (b), (c), (d) | `theorem_8_1_b`, `theorem_8_1_c`, `theorem_8_1_d` | `MainFormula` | proved |
| Theorem 8.1 | `theorem_8_1` | `MainFormula` | proved |
| The tube `𝒳` of `X = V(F) ⊆ 𝔸^n` over `ℂ`, polynomial functions on it, `v(h) > 0` on `𝒳` if `h(0) = 0`, the Milnor fibers of polynomials | `tubeC`, `polyMapC`, `polyMapC_graph_definable`, `polyMapC_value_pos`, `powMap_polyMapC`, `milnorSumPow_polyMapC`, `milnorOpC_tubeC`, `milnorSumPow_tubeC` | `Tube` | proved |
| Main Theorem (introduction) (a), equation (1.1), (b), (c), (d); the set `W = W_sl ∪ W_ex` of (5.6) is a set of walls | `main_theorem_a`, `main_theorem_b`, `main_theorem_c`, `main_theorem_d`, `isSliceWallSet_wallsAll` | `Tube` | proved |
| The paragraph after Theorem 8.1: if `h` (for instance `g^N + f^M`) vanishes identically near `o`, then `𝒮_h = 0` | `milnorOpC_eq_zero_of_forall_eq_zero`, `polyMapC_tubeC_eq_zero_of_vanishing`, `milnorOp_tubeC_eq_zero_of_vanishing`, `milnorSumPow_tubeC_eq_zero_of_vanishing` | `Tube` | proved |
| Remark 8.2: `𝒞_{q,c;m}(α)`, the step function, the formula for `K_q(d)` | `ratIoo`, `isRationalPolyhedralSet_ratIoo`, `contactSlice`, `remark_8_2_walls`, `remark_8_2` | `Remark` | proved |
| Remark 8.2: a presentation as in Proposition 7.5, retaining `α`, expresses `𝒞_{q,c;m}(α)` by the fixed classes `E_ν(m)`, with coefficients that are constructible functions of `α` (with `v(g) > 0`, as on the tube) | `remark_8_2_presentation` | `RemarkPresentation` | proved |
| — for every presentation of Proposition 7.5 | `ContactSliceFormula`, `ContactPresentation.contactSliceFormula` | `RemarkPresentation` | proved |
| — the coefficients, for every piece | `contactSliceCell`, `contactSliceCell_piecewiseConstant` | `RemarkSlice`, `RemarkCells` | proved |
| Remark 8.2: the integrand `𝒞_{q,c;m}(α) − D_q(c)` vanishes when the exact fibers are uniformly presented on `Ω_{q,c}` (the hypotheses of Theorem 7.6) | `remark_8_2_integrand_eq_zero` | `RemarkSlice` | proved |
| Remark 8.2: `𝒞_{q,c;m}(α)` is Section 7's `C_{q,c;m}(α)` | `contactSlice_eq_contactSliceClass` | `RemarkSlice` | proved |
| Remark 8.2, a weaker presentation: some fixed classes (Lemma 4.5) with constructible coefficients | `remark_8_2_presentation_cells` | `Remark` | proved |

## Notes

1. **Generality.** As in Sections 5–7, Theorem 8.1, the decomposition of the Milnor fiber and
   Remark 8.2 are stated for any `A ⊆ VF^n` and maps `g, f : A → VF` definable over `ℂ` (the paper:
   the tube `𝒳` and the functions `g`, `f`). The only property of the tube used is `v(g) > 0`
   (`hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)`, zeros of `g` allowed), where the proof uses
   it: for the tail `T_f` in (a), for Theorem 7.6 in (c) and (d), and in Remark 8.2 (there
   `0 < N v(g) < 1` on the Milnor fiber of `g^N (U − c)` on the contact set). `v(f) > 0` is not used.
   The decomposition (`milnorSumPow_decomposition`) and the computation of the region
   `N v(g) = M v(f) < 1` (`cancelContribution_eq`) need no hypothesis.
2. **Choices.** `W_sl`, `E(g, f)` and `ρ(g, f)` are any choices of Proposition 5.1
   (`IsSliceWallSet`), Proposition 5.3 (`hE`, `hEP`) and (5.6) (`rhoGF`), as in Sections 5–7; the
   sums of (8.1) run over such a `W_sl` (the jumps vanish off it, so the sum is the paper's sum over
   all `w`).
3. **Theorem 8.1 (b)–(d).** (b) is stated for `w ∈ ℚ⁺` (the slice functions live on `ℚ⁺`; the
   Lean jumps are defined at every rational, and `J_f(0)` need not vanish). (c) is the inclusion of
   the set of `(q, c) ∈ ℚ⁺ × ℂ^×` with `C_q(c; m) + D_q(c) ≠ 0` for some `m ∈ ℤ⁺` in `E(g, f)`.
   (d) says that every jump in the two correction sums vanishes (`J_g(w)` for `w > q`, `J_f(w)` for
   `w ≥ q`) and `K_q(d) = 0`, so the corrections vanish over any index set.
4. **The Main Theorem.** `X = V(F) ⊆ 𝔸^n` is the affine variety of complex polynomials
   `F = (F_1, …, F_k)` (`𝔸^n` itself for `k = 0`), `o` the origin, `g`, `f` complex polynomials;
   the tube is Section 2's `varietyTube` regarded over `ℂ` (`tubeC F`). The paper's `X` is smooth
   and connected and `o` is any point: the statements do not use smoothness, and a translation moves
   `o` to the origin (smoothness and an étale chart enter only in Section 2's identification of
   `𝒮_h([𝒳])` with the motivic Milnor fiber, `milnorOp_smooth_hasLimit`). Only `g(o) = 0` is
   assumed; it gives `v(g) > 0` on the tube (`polyMapC_value_pos`). The sums over `w > q`, `w ≥ q`
   are `finsum`s over all rationals, finite by (b). In (c) and (d), `W` is the set of (5.6): the
   statements provide a set `W_sl` of Proposition 5.1 (`IsSliceWallSet`) and a set `E = E(g, f)` of
   Proposition 5.3 (pairs in `ℚ⁺ × ℂ^×`, with a uniform exact presentation off their sets
   `Ω_{q,c}`), and state every conclusion for `W = W_sl ∪ pr₁ E` (`wallsAll Wsl E`): it is a set of
   walls of `A_g`, `A_f` in the sense of Proposition 5.1, and `K_q(d) = 0` for `q ∉ W`. (d) includes
   (c) for the same data, and states, for `q` larger than every element of `W`, the vanishing of the
   three corrections and the reduced formula
   `𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M})`. Its identification with the formula of
   Fichou–Yin, Theorem 5.37 (for `ℓ = 2`), is Section 10's `main_theorem_d_fy`. `milnorOpC_tubeC` and
   `milnorSumPow_tubeC` identify the terms
   `𝒮_h` and `𝒮_{g^N + f^M}` with Section 2's `milnorOp` of the polynomials on `𝒳`, so with the
   motivic Milnor fiber (Section 2: `milnorOp_variety_eq_exact_fiber`, `milnorOp_smooth_hasLimit`,
   `milnorOp_affine_eq_milnorClass`). The last sentence of the paragraph after Theorem 8.1 ("if `h`
   vanishes identically near `o` ... then `𝒮_h = 0`") is `milnorOp_tubeC_eq_zero_of_vanishing` (for a
   complex polynomial `h`, both for `milnorOpC` and for Section 2's `milnorOp` on `𝒳`) and
   `milnorSumPow_tubeC_eq_zero_of_vanishing` (for `h = g^N + f^M`, the left side of (1.1)). "`h`
   vanishes identically near `o`" is stated algebraically: `(P h)^e` lies in the ideal generated by
   `F_1, …, F_k` for a polynomial `P` with `P(0) ≠ 0` and some `e ∈ ℕ`, that is, `h` vanishes on the
   neighborhood `X ∩ {P ≠ 0}` of `o` (by the Nullstellensatz), or `h` is nilpotent in the local ring
   of `X` at `o`. Then `h = 0` on `𝒳` (`polyMapC_tubeC_eq_zero_of_vanishing`, since `P(x)` is a unit
   there), so the Milnor fiber is empty (`milnorOpC_eq_zero_of_forall_eq_zero`, for any `A`).
5. **Remark 8.2.** `contactSlice A g f q c m α` is the paper's `𝒞_{q,c;m}(α)` (the slice
   `m v(g) = α` of the contact set, written `v(g^m) = α`); it is Section 5's slice function `A_g` for
   the contact set, `g^m (U − c)` and `g^m`; `contactSlice_eq_contactSliceClass` identifies it with
   Section 7's `contactSliceClass`. "A presentation as in Proposition 7.5, retaining the value `α`,
   is uniform over `(0, 1)`: it expresses `𝒞_{q,c;m}(α)` as a combination of the fixed classes
   `E_ν(m)` with coefficients that are constructible functions of `α`" is `remark_8_2_presentation`:
   there is a presentation of Proposition 7.5 (`ContactPresentation`, pieces `Z_ν × D_ν^♯` with `G_ν`,
   `H_ν` representing `rv(g)`, `rv(U − c)`) such that, with the same classes, (a) Proposition 7.5 (a)
   holds (`ContactFormula`), (b) for every `m ∈ ℤ⁺` and every rational `α`,
   `𝒞_{q,c;m}(α) = ∑_ν χ_b{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α} E_ν(m)`, with the classes
   `E_ν(m)` of Corollary 4.3 for `G_ν^m H_ν`, exactly as in Section 7's `ContactFormula`
   (`ContactSliceFormula`), and (c) for each `m` the coefficients are constant on the cells cut out
   by finitely many rational points. (b) holds for every presentation
   (`ContactPresentation.contactSliceFormula`) and (c) for every piece
   (`contactSliceCell_piecewiseConstant`). The formula is stated for every rational `α`, not only
   `α ∈ (0, 1)`. The paper-named `remark_8_2_presentation` assumes `v(g) > 0` on `A` (the paper's
   remark is on the tube, where it holds) and also states that the value functions `α_ν`, `e_ν` are
   positive on `D_ν` (from Section 7's `ContactPresentation.value_pos`), as Section 7's
   `proposition_7_5_a` does: `ContactFormula` and `ContactSliceFormula` quantify over the
   factorizations `m a_{ν,0} + a_{ν,1} = e_ν a₀_ν` with `a₀_ν` primitive, and without the positivity a
   piece with `m a_{ν,0} + a_{ν,1} = 0` (no primitive `a₀_ν`) would make them hold vacuously at that
   `m`. The supporting statements for every presentation and every piece need no hypothesis. The
   weaker `remark_8_2_presentation_cells` (Lemma 4.5: some fixed classes and coefficients `χ_b` of
   fibers of rational polyhedral sets) remains. The integral
   `∫_{(0,1)} … dχ_b(α)` of the step function `α ↦ 𝒞_{q,c;N}(α) − D_q(c)` is Section 5's
   `stepIntegral W _ (ratIoo 0 1)`, for any finite `W ⊆ ℚ⁺` off which the integrands are constant
   (`remark_8_2_walls`: such `W` exist). The formula is stated for every slope `q > 0` and `d ∈ ℤ⁺`,
   with `N = d |q.num|`. "The proof of Theorem 7.6 shows that it vanishes whenever the exact fibers
   are uniformly presented on the relevant leading polydiscs" is `remark_8_2_integrand_eq_zero`:
   under the hypotheses of Theorem 7.6 (`c ≠ 0`, a uniform exact presentation of `(g, f)` on
   `Ω_{q,c}`, `v(g) > 0`), `𝒞_{q,c;m}(α) − D_q(c) = 0` for every `m ∈ ℤ⁺` and every rational
   `α ∈ (0, 1)` (Section 7's `theorem_7_6_slice`). The remark's sentence on
   Fichou–Yin's large exponents and its last sentence (bounded Euler integration can annihilate a
   nonzero constructible function) are commentary, not statements.
6. **Review.** The statements were reviewed for faithfulness to the paper (19 December 2026): all
   faithful and true; one optional strengthening applied (the presentation by Lemma 4.5, now
   `remark_8_2_presentation_cells`, states the piecewise constancy of the coefficients). On
   20 December 2026 the Main Theorem (c), (d) were restated to provide the data `W_sl`, `E` of (5.6)
   and to state their conclusions for `W = W_sl ∪ W_ex`, as in the paper's (c); and Remark 8.2 was
   completed by `remark_8_2_presentation` (the classes `E_ν(m)` of Proposition 7.5) and
   `remark_8_2_integrand_eq_zero`.
7. **Proofs.** They follow the paper's proof of Theorem 8.1.
   * `milnorSumPow_decomposition`: the Milnor fiber of `g^N + f^M` is the disjoint union of its parts
     in `N v(g) < M v(f)`, `M v(f) < N v(g)`, `N v(g) = M v(f) = 1` and `N v(g) = M v(f) < 1` (on
     `N v(g) = M v(f) > 1`, including `g = f = 0`, the ultrametric inequality gives
     `v(g^N + f^M) > 1`); `Vol` is additive on finite partitions.
   * `cancelContribution_eq`: with `Q_c(Y) = ∑_{i<d} c^{d−1−i} Y^i`,
     `1 + U^d = (U − c) Q_c(U)` and `rv(Q_c(U)) = rv(d c^{d−1})` on `v(U − c) > 0`; the residue of `U`
     is a root of `1 + Y^d`, hence one of the `d` complex roots (Section 7's residue lifting); the
     pieces are disjoint and each has volume `C_q(c; N)` by Lemma 4.4.
   * `theorem_8_1_a`: the decomposition, Proposition 6.2 (a), (7.1), `cancelContribution_eq`,
     `N = dp`, Lemma 7.3 (b) and `Ψ = Ψ̈ − Ψ̇`. (b)–(d): Section 5's vanishing of the jumps off
     `W_sl`, Corollary 7.7 (a), (c) and the definition of `ρ(g, f)`.
   * Main Theorem: Theorem 8.1 on the tube, with a set of walls from Proposition 5.1, and
     `W = W_sl ∪ W_ex` from Propositions 5.1 and 5.3 for (c), (d).
   * `remark_8_2`: `C_q(c; N) = 𝒮_{g^N (U − c)}([v(U − c) > 0, N v(g) ∈ (0, 1)])`, Proposition 5.1 (b)
     for the triple of `contactSlice`, linearity of `stepIntegral` and `χ_b((0, 1)) = −1` (the cells
     of the walls partition `Γ_{>0}`).
   * `ContactPresentation.contactSliceFormula`: the proof of Proposition 7.5 (a) from the volumes
     computed by a presentation, with the target `{y : y_0^m y_1 = rv(t), v(y_0) = α/m}` in place of
     `{y_0^m y_1 = rv(t)}`; on each piece `v(G_ν^m) = m α_ν(t)` since the residue coordinates have
     value `0`, and Corollary 4.3 applies to the rational polyhedral set
     `{t ∈ D_ν : m α_ν(t) + e_ν(t) = 1, m α_ν(t) = α}`.
   * `contactSliceCell_piecewiseConstant`: the sets are the fibers over `α` of one rational polyhedral
     set, so `χ_b` of the fibers is constant on the cells of finitely many rational points (as in
     Lemma 4.5 (b)).
   * `remark_8_2_integrand_eq_zero`: `contactSlice_eq_contactSliceClass` and Section 7's
     `theorem_7_6_slice`.
