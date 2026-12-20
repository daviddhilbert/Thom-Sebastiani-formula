# Section 2 targets

Section 2 (Preliminaries) of the paper `paper/all-exponent.tex`: the ground and the tube, integration
and the motivic volume, Milnor fibers, the operators `R_m`, angular classes and convolution.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started); **cited** (used as
in the paper, from an upstream formalization or the literature, not restated here).

All declarations are in the namespace `AllExponent.Section2`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| §2.1: the ambient `𝕌`, the ground `𝕊 = ℂ((t))`; rationals and `rv(t)` are definable over `𝕊` | `𝕌`, `S_base`, `tVal`, `ratVal`, `ratVal_definable_S`, `rv_t_definable_S` | `Ground` | proved |
| §2.1: the base `𝕊₀ = ℂ ∪ ℚ`; definable over `𝕊₀` implies definable over `𝕊` | `S0_base`, `definable_S_of_S0` | `Ground` | proved |
| §2.1: the tube `𝒳 = X(𝔪)`; an étale chart identifies it with `𝔪^d` | `affineTube`, `varietyTube`, `varietyTube_etale_bijection`, `varietyTube_etale_bijection_apply` | `Ground` | proved, under diamond-integral's hypothesis `Milnor.EtaleChart` (note 2) |
| §2.2: `VF_*`, `RV[k]`, the lift `𝕃`, `∫` a ring isomorphism with `∫[𝕃U] = [U]` | `VFStarObject`, `RVObjectOver`, `liftRV`, `hkIntegral`, `hkIntegral_lift`, `hkIntegral_bijective` | `Ground`, `Integration` | proved; the presentation of every object by lifts is cited (note 3) |
| §2.2: decompositions `h_{M_i}(U_i) = V_i × I_i^♯` | `MonomialDecompositionData`, `exists_monomialDecomposition`, `DeletesZeros`, `exists_monomialDecomposition_deletesZeros` | `Integration` | proved (note 4) |
| (2.1): the monomial evaluation of `𝔼_b`; `𝔼_b` only depends on underlying sets | `eq_2_1`, `eq_2_1_piece`, `Eb_depends_only_on_domain` | `Integration` | proved, for every decomposition (note 4) |
| (2.2): the values of `χ_b` on a point, `(α, β)`, `(α, β]`, `(α, ∞)` | `eq_2_2_point`, `eq_2_2_open_interval`, `eq_2_2_half_open_interval`, `eq_2_2_ray`, `eq_2_2_positive_ray` | `Integration` | proved |
| §2.2: `χ_b(D) = (−1)^{dim D}` on bounded relatively open convex polyhedra, `χ_b(D) = 1` on closed convex polyhedra | `chi_b_open_convex_polyhedron`, `chi_b_closed_convex_polyhedron` | `Integration` | proved |
| §2.2: invariance of `χ_b` under injective rational affine maps and piecewise ones | `chi_b_rat_affine_inj`, `chi_b_definable_bijection` | `Integration` | proved (invariance under every definable bijection) |
| §2.2: a prescribed leading ball has volume one: for `u ∈ RV^×` with `{u}` definable, `𝔼_b([{u}]₁) = 1` and `Vol(u^♯) = 1`; `𝔼_b([RV^{∘∘}]) = 0` | `singletonObject`, `Eb_singleton`, `Eb_point_eq_one`, `leadingBall`, `leadingBallObject`, `leadingBall_vfClass_eq_lift`, `hkIntegral_leadingBall`, `Vol_leadingBall`, `Vol_leadingBall_rv_t`, `Eb_singleton_one`, `Eb_rvPositive_zero` | `LeadingBall`, `Integration` | proved (`𝔼_b([U]) = 1` for every object `U` of `RV[k]` whose underlying set is a point, in any degree) |
| (2.3): the Kummer description of `Θ`; `Θ([γ^♯]) = [𝔾_m]`; residue sets | `ThetaEquiv`, `eq_2_3`, `eq_2_3_exists`, `Theta_torus`, `Theta_ratSharp`, `Theta_complexResidue` | `Ground`, `Integration` | proved (note 5) |
| (2.4): `Vol = Θ ∘ 𝔼_b ∘ ∫` and its evaluation on a decomposition | `Vol`, `Vol_eq_comp`, `eq_2_4` | `Ground`, `Integration` | proved |
| §2.3: the motivic Milnor fiber of a polynomial as a volume (Forey–Yin, Remark 8.15) | `milnorClass_eq_volume_rv_eq_rv_t` | `MilnorFiber` | proved, for `𝔸^d` (from diamond-integral) |
| §2.3: the operator `𝒮_h([D])`, `Z_h`; `rv(h(x)) = rv(t)` forces `v(h(x)) = 1` | `milnorSlice`, `milnorOp`, `zeroLocus`, `polyMapOn`, `milnorSlice_value` | `MilnorOperator` | proved |
| §2.3: `𝒮_f` is the motivic Milnor fiber (Forey–Yin, Theorem 8.11, Remarks 8.14, 8.15) | `milnorOp_affine_eq_milnorClass`, `milnorOp_affine_denefLoeser`, `milnorOp_affine_eq_exact_fiber`, `milnorOp_variety_eq_exact_fiber`, `milnorOp_smooth_hasLimit` | `MilnorOperator` | proved; for smooth `X ≠ 𝔸^d` in diamond-integral's form (note 6) |
| §2.4: the operators `R_m`, Lemma 2.1 (a), (b); `P_m`, `P_1 = 1` | `rmObject`, `rmDomain_eq_of_level`, `dcClass_closure`, `Rm`, `Rm_dcClass`, `lemma_2_1_a`, `lemma_2_1_b`, `P`, `P_one` | `Rm` | proved (note 1) |
| §2.5: weight sequences, the label spaces `1^♯` and `ϑ₁^♯ × (1/λ)^♯`, the objects of `RV^ac_ϑ[*]` over `𝕊₀` | `WeightSeq`, `ratSharp`, `oneSharp`, `labelSpace`, `LabelledRVObject`, `LabelledRVIso`, `RVACObject1`, `RVACObject` | `Angular` | proved |
| §2.5: `K RV^ac_ϑ[*] / (P − 1)` as a `K RV[*]`-module | `labelledPresentation`, `KLabelledRV`, `moduleHom`, `moduleHom_class`, `pSubmodule`, `KLabelledRVModP`, `labelledClass` | `Angular` | proved (note 7) |
| §2.5: `Π̇_ϑ`, `Π̈_ϑ`, `Π_ϑ` (Fichou–Yin, Definition 5.16) | `rvNeg`, `rvFibreAdd`, `piDotObj`, `piDdotObj`, `piStepObj`, `piDot`, `piDdot`, `piConv`, `piDot_oneOne_class`, `piDdot_oneOne_class`, `piDot_step_class`, `piDdot_step_class` | `Angular` | proved |
| §2.5: `ev_t`, `Vol_t`, `Ψ̇_ϑ`, `Ψ̈_ϑ`, `Ψ_ϑ` | `evTObj`, `evT`, `evT_class`, `Vol_t`, `psiDot`, `psiDdot`, `psiConv` | `Angular` | proved |
| Remark 2.2: `Vol_t`, `Ψ̇_ϑ`, `Ψ̈_ϑ` depend only on underlying sets and labels | `remark_2_2_vol_t`, `remark_2_2_psi` | `Angular` | proved |

## Notes

1. **`R_m` in coordinates.** `K^μ̂ Var_ℂ` (modulo the linear-action relations) is
   `EquivariantVariety.ModifiedRing`, additively generated by the classes `dcClass X` of diagonal
   constructible objects (`dcClass_closure`). For `X ⊆ ℂ^r` with weights `a_j / N`, `R_m(X)` is the
   set `{(ε, z) : ε^m = 1, ∃ η, η^{mN} = 1, η^N = ε, (η^{-a_j} z_j)_j ∈ X}` with the weights
   `(1/m, a_1/(mN), …, a_r/(mN))` (`rmObject`), the image of `μ_{mN} ×^{μ_N} X` under
   `[η, y] ↦ (η^N, (η^{a_j} y_j)_j)`; it does not depend on the level `N` (`rmDomain_eq_of_level`).
   `Rm m` is the additive map with `Rm m (dcClass X) = dcClass (rmObject m X)` (`Rm_dcClass`),
   which determines it. Lemma 2.1 (a) is stated as linearity over the classes of objects with the
   trivial action. These classes additively generate the image of `K Var_ℂ`, since every complex
   variety is a finite disjoint union of constructible subsets of affine spaces; that generation
   statement is not formalized here.
2. **The étale chart.** The hypothesis `Milnor.EtaleChart F q` of diamond-integral states that `q`
   vanishes at the origin, maps `X(𝔪)` onto `𝔪^d`, and satisfies the valuative inequality that makes
   it injective: it is the conclusion of the multivariable Hensel lemma at a smooth point, which
   the paper cites (Forey–Yin, §8.2). `varietyTube_etale_bijection_apply` says that the bijection is
   `x ↦ q(x)`. Neither Hensel's lemma for an algebraically étale chart nor the existence of such a
   chart at a smooth point is formalized here.
3. **The integral.** `hkIntegral C` is the integral of the formalization of Forey–Yin over a
   `(VF, Γ)`-generated ground with a nontrivial value group, and `hkIntegral_bijective` says that it is
   a ring isomorphism. The paper's description "every object of `VF_*` is definably bijective to a
   lift `𝕃U`" (Forey–Yin, Theorem 3.22) is not restated; upstream it is
   `native_arbitrary_weak_rv_lift_exists` (fubini_theorems), in a form that allows zero coordinates.
4. **Decompositions.** `MonomialDecompositionData` allows any definable bijection `unitProj` from a
   piece to its unit part, so (2.1) and (2.4) are proved for more decompositions than the paper's;
   `DeletesZeros` singles out those that drop exactly the vanishing coordinates, and
   `exists_monomialDecomposition_deletesZeros` gives one for every object. `unitRESClass C V` is
   `𝔼_b([V])`; for `V` with a single value it is the class of `V` in `!K RES`.
5. **Kummer coordinates.** `eq_2_3` uses the canonical Kummer frame of the Puiseux field
   (`finiteFrame n a c`, the leading term of `c t^{a/n}`) transported to `𝕌`; independence of the
   choice of `τ` with `τ^n = t` is not restated (it is upstream, `FiniteFrameCompatibility`).
   `Theta_complexResidue` covers residue sets in `(𝕂^×)^r`; residue sets with zero coordinates
   follow by partitioning according to the vanishing coordinates.
6. **Denef–Loeser.** On `𝔸^d`, `milnorOp_affine_denefLoeser` gives both the identification of the
   coefficients of the zeta function with the jet classes `[𝒳_m] [𝔸]^{-md}` and its limit `−𝒮_f`.
   For a smooth affine `X` with an étale chart, `milnorOp_smooth_hasLimit` is stated for the zeta
   function `Σ η h_m ∫[𝒳_f] T^m` of Forey–Yin, §8; diamond-integral identifies its coefficients with
   jet classes only under the stronger hypothesis `Truncation.EtaleCoords`.
7. **Angular classes.** Fichou–Yin define `K RV^ac_ϑ[*]` as a ring (fiberwise products over the
   labels) and the paper takes its quotient by the ideal generated by `P − 1`. Since `P − 1` comes
   from `K RV[*]`, that ideal is the submodule `(P − 1) · K RV^ac_ϑ[*]`, and the paper only uses the
   module structure; the formalization defines the Grothendieck group of `RV^ac_ϑ[*]` (graded by the
   degree), its `K RV[*]`-module structure `[V] · [(U, p, ac)] = [(V × U, q × p, ac ∘ pr_U)]`, and
   the quotient module. The internal product is not formalized. `RVACObject ϑ` is meant for
   `ℓ ≥ 2`; for `ℓ = 1` the paper's category is `RVACObject1` (a single label in `1^♯`).
   `rvFibreAdd u₁ u₂` is the sum in `γ^♯ ∪ {0}` for `u₁, u₂ ∈ γ^♯` (`rvFibreAdd_rv`), which is the
   only case used.
