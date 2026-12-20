# Section 8 hand-over

## Conventions (all sections)

* Library `AllExponentSection8` in this folder, root module `AllExponentSection8`, namespace
  `AllExponent.Section8`. The root library `AllExponent` imports every section library.
* Every numbered statement of the paper gets a declaration named after it (`lemma_2_1`,
  `theorem_7_6`, `eq_2_3`, ...), with a docstring giving its number and title. Several conclusions
  (a), (b), ... get one declaration each (`lemma_2_1_a`, `lemma_2_1_b`).
* The ground is `ℂ((t))` inside the Puiseux ambient of diamond-integral; data are over `ℂ` and the
  rationals. No cross-section of the valuation and no twistback.
* A module is imported by its section's root only when it compiles without `sorry`, so that the
  library and CI stay free of `sorry`. Statements in progress live in modules that the root does
  not import yet.
* Check a module with `lake build +AllExponentSection8.<Module>` (or `lake env lean <file>`), and
  the whole library with `lake build` and `lake env lean verification/AxiomAudit.lean`. The audit
  allows only `propext`, `Classical.choice` and `Quot.sound`.

## What later sections use from Section 8

Data over `ℂ` as in Sections 6 and 7: `A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace n 0)`,
maps `g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace 1))`, `N M : ℕ+`,
`q = N/M`, `d = gcd(N, M)`.

* `Basic`: `slope_num`, `slope_den` (`d * |q.num| = N`, `d * q.den = M`); `cancelRegion A g f N M`
  (`{v(g^N) = v(f^M) < v(t)}`, over `𝕊₀`), `cancelContribution` (its part of `𝒮_{g^N + f^M}`),
  `cancelScalar d c = (d c^{d−1})⁻¹`.
* `Decomposition`: `milnorSumPow_decomposition`
  (`𝒮_{g^N + f^M} = T_g + T_f + 𝒮_{g^N + f^M}([N v(g) = M v(f) = 1]) + cancelContribution`, no
  hypotheses).
* `CancelRegion`: `cancelPiece` (`{g ≠ 0, v(U − c) > 0, rv(g^N (U − c)) = λ_c rv(t)}`),
  `cancelRegion_milnorSlice_carrier`, `cancelPiece_pairwiseDisjoint`, `cancelPiece_volume`,
  `cancelContribution_eq` (`= ∑_{c^d = −1} C_q(c; N)`).
* `MainFormula`: `theorem_8_1_a` ((8.1), sums over any `W` with `IsSliceWallSet`), `theorem_8_1_b`,
  `theorem_8_1_c`, `theorem_8_1_d`, `theorem_8_1`; the hypothesis is `hg : ∀ x : A, 1 < v(g x)`.
* `Tube`: `tubeC F` (Section 2's `varietyTube` of `X = V(F) ⊆ 𝔸^n` over `ℂ`), `polyMapC A h` (a
  complex polynomial as a map over `ℂ`), `polyMapC_value_pos` (`v(h) > 0` on the tube if
  `h(0) = 0`), `powMap_polyMapC`, `milnorSumPow_polyMapC`, `milnorOpC_tubeC`, `milnorSumPow_tubeC`
  (links to Section 2's `milnorOp` of polynomials); `isSliceWallSet_wallsAll` (`W_sl ∪ W_ex` is a
  set of walls, for any `A`, `g`, `f`); `main_theorem_a` ((1.1) with `finsum`s), `main_theorem_b`,
  `main_theorem_c`, `main_theorem_d`. The last two provide `Wsl`, `E` with the data of (5.6)
  (`IsSliceWallSet … Wsl`, `∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0`,
  `AdmitsUniformExactPresentation … (omegaOffEDef E)`) and state their conclusions for
  `W = wallsAll Wsl E`; (d) adds, for `q` above every element of `W`, the vanishing of the
  corrections and the reduced formula `𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M})`.
* `Remark`: `ratIoo a b` (`(a, b) ⊆ Γ`, rational polyhedral), `contactSlice A g f q c m α`
  (`𝒞_{q,c;m}(α)`), `remark_8_2_presentation`, `remark_8_2_walls`, `remark_8_2`.

## Private lemmas that may be reused

Removing `private` from these changes no statement.

* `Decomposition.lean`: `milnorOp_eq_sum_four_restrict`, the four-piece partition of a Milnor slice.
* `CancelRegion.lean`: `cancelRegion_scalar_iff`: on `v(u − c) > 0`,
  `rv(G (1 + u^d)) = rv(t) ↔ rv(G (u − c)) = λ_c rv(t)`, via
  `1 + u^d = (u − c) ∑_{i<d} u^i c^{d−1−i}`.
* `Remark.lean`, for `stepIntegral` over `(0, 1)`: the cells of a set of walls
  (`exists_mem_posCell`, `posCell_disjoint`, `posCell_definable`) and `sum_chiOf_ratIoo_cells`
  (`∑_C χ_b((0, 1) ∩ C) = −1`).
