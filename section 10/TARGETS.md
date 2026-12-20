# Section 10 targets

Section 10 (Comparison with the formula of Fichou and Yin) of the paper `paper/all-exponent.tex`:
Proposition 10.1, Remark 10.2 and Theorem 10.3, which identify the formulas of Sections 8 and 9
above the walls with Theorem 5.37 of Fichou and Yin [FY], and the closed statements on the tube,
including the identification announced in the Main Theorem (d) of the introduction.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started); **not
formalized** (with the reason).

Every row is proved, except Remarks 10.4 and 10.5, which are not formalized (20 December 2026).

All declarations are in the namespace `AllExponent.Section10`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| [FY, Notation 5.29], the scalar case: `𝒳^♯_{h,γ} = h⁻¹(γ^♯♯)` for `h : D → VF` and `γ ∈ ℚ` | `xSharp`, `xSharp_subset` | `FYObjects` | proved |
| The fibers `h⁻¹(a)` of `h : S → ϑ₁^♯♯ × (1/λ)^♯♯` | `noLabelsS0`, `fyFibres` | `FYObjects` | proved |
| [FY, Definition 5.23], first condition | `FYSaturated` | `FYObjects` | proved |
| [FY, Definition 5.23], second condition, in a sufficient strengthening: the uniform form of [FY, Remark 5.27] (one presentation of all the fibers by objects that depend only on the leading terms), not the literal form | `FYFibrePresentation` | `FYObjects` | proved |
| [FY, Definition 5.23], with the second condition so strengthened: objects of `VF^ac_ϑ` | `FYConditions` | `FYObjects` | proved |
| [FY, Remark 5.27]: `⋃_r U_r × r` with the labels `r`, and `∫^ac_ϑ[h]`, built from a chosen uniform presentation | `FYFibrePresentation.objDomain`, `FYFibrePresentation.objLift`, `FYFibrePresentation.obj`, `FYFibrePresentation.fyClass`, `fyIntAc` | `FYObjects` | proved |
| Proof of Proposition 10.1 (b): the convolutions of `[⋃_r U_r × r]` are those of `∫^ac[S, rv ∘ h]`, for every presentation (so the convolutions of `∫^ac_ϑ[h]` do not depend on the choice; the class itself is not shown to) | `psi_fyClass`, `psi_fyIntAc` | `FYClass` | proved |
| Proposition 10.1 (a), (b) | `proposition_10_1_a`, `proposition_10_1_b` | `Admissible` | proved |
| Remark 10.2: the input `g_i^N ⊕ f_i` of [FY, Theorem 5.37], read as `g_i^N ⊕ f_i^{b'_i}` (at `i = 2`, `g_2^N ⊕ f_2^{m_2}`), and the domains `𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}` | `fyDomain`, `fyDomain_subset`, `fyInput`, `fyDomainTwo`, `fyDomainTwo_subset`, `fyInputTwo` | `Inputs` | proved |
| Remark 10.2, applying Proposition 10.1 (b): the angular class `∫^ac[S, rv ∘ h]` of Section 4 of `g_i^N ⊕ f_i^{b'_i}` is `B_i`; at `i = 2`, that of `g_2^N ⊕ f_2^{m_2}` is `B_{N,M}` | `remark_10_2_a`, `remark_10_2_b` | `Inputs` | proved |
| Remark 10.2: Proposition 10.1, applied with `b = b'_i`, `γ = 1/m_i` and `ϑ = ϑ^{(i)}`, identifies the convolutions of `B_i` with those of `∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}]` (at `i = 2`, of `B_{N,M}` with those of `∫^ac_{ϑ^{(2)}}[g_2^N ⊕ f_2^{m_2}]`) whenever `q ∉ W_ex`; the two conditions of [FY, Definition 5.23] hold | `remark_10_2_c`, `remark_10_2_d` | `Inputs` | proved |
| Remark 10.2: under the coprimality assumption of [FY, Notation 5.29], `b'_i = 1` and `λ_i = m_i` for `i > 2`, so the identification is literal | `remark_10_2_coprime` | `Inputs` | proved |
| `Ψ_{ϑ^{(i)}}(∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}])` as a function of `i` (the terms of Theorem 10.3) | `psiFY` | `Comparison` | proved |
| Theorem 10.3: the section-free form of [FY, Theorem 5.37], with the inputs corrected as in Remark 10.2, for `A`, `g`, `f` definable over `ℂ` | `theorem_10_3` | `Comparison` | proved |
| `𝒮_{H_ℓ}` on the tube is the motivic Milnor fiber of the polynomial `g^N + ∑_j f^{m_j}` | `hMap_polyMapC`, `milnorOpC_hMap_tubeC` | `Tube` | proved |
| Theorem 10.3 on the tube of the origin, for complex polynomials `g`, `f` with `g(0) = f(0) = 0` | `theorem_10_3_tube` | `Tube` | proved |
| Main Theorem (d): for the data `W_sl`, `E(g, f)` and `W = W_sl ∪ W_ex` of (5.6), as in Section 8's `main_theorem_d`, (1.1) above `W` is the formula of [FY, Theorem 5.37] for `ℓ = 2` | `main_theorem_d_fy` | `Tube` | proved |
| Remark 10.4 (the dictionary with the twistback) | — | — | not formalized: outside the formalization, which uses no cross-section and no twistback (decided with the author) |
| Remark 10.5 (the five contributions of [FY, (5.15)]) | — | — | not formalized: the paper does not use it |

## Notes

1. **Generality.** As in Sections 5–9, the tube `𝒳` is replaced by any `A ⊆ VF^n` definable over
   `ℂ`, and `g`, `f` by maps definable over `ℂ`; `v(g) > 0` and `v(f) > 0` (true on the tube) are
   assumed only where the proofs use them. Theorem 10.3 uses Theorem 9.4 (a), which needs both;
   Proposition 10.1 and Remark 10.2 need neither (on `S` the values of `g` and `f` are prescribed and
   positive). The closed statements on the tube are `theorem_10_3_tube` (with `g(0) = f(0) = 0`) and
   `main_theorem_d_fy` (with `g(0) = 0` only, as Section 8's Main Theorem).
2. **The definitions of [FY].** A definable map `h = h₁ ⊕ h* : S → ϑ₁^♯♯ × (1/λ)^♯♯` is a
   leading-term map `LeadingTermMap S (labelSpace ϑ)` of Section 4, with `S ⊆ VF^n` definable over
   `𝕊₀ = ℂ ∪ ℚ`. `xSharp` is the scalar case of [FY, Notation 5.29] (one function with values in
   `VF` and one rational value), which is the case Section 10 uses.

   The second condition of [FY, Definition 5.23] says that the integral of each fiber `h⁻¹(a)` is
   the class of an object `U_r` that only depends on `r = rv(a)`. It is not formalized in this
   literal form, but in a sufficient strengthening: the uniform form in which [FY, Remark 5.27] uses
   it (forming `⋃_r U_r × r`) and in which the proof of Proposition 10.1 establishes it. The fibers
   are presented, by one presentation uniform in `a` and definable over `𝕊₀`, by lifts of objects of
   `RV[*]` that only depend on `rv(a)` (compare Definition 5.2).

   `fyIntAc` is the class of `⋃_r U_r × r` for one chosen uniform presentation. Independence of the
   choice is proved for its convolutions `Ψ̇_ϑ`, `Ψ̈_ϑ` only (`psi_fyClass`, for every presentation);
   these are all that Theorem 10.3 uses.
3. **Remark 10.2.** The input of [FY, Theorem 5.37] at the vertex `i` is
   `∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i]`, with `g_i^N = 𝒳^♯_{g^N, m_2/m_i}` and `f_i = 𝒳^♯_{f, 1/m_i}`
   ([FY, §5.5]). Proposition 10.1, applied with `b = b'_i`, `γ = 1/m_i` and `ϑ = ϑ^{(i)}`, identifies
   the convolutions of `B_i` with those of `∫^ac_{ϑ^{(i)}}[g_i^N ⊕ f_i^{b'_i}]`, for the map
   `g_i^N ⊕ f_i^{b'_i}` on `𝒳^♯_{g^N, m_2/m_i} ∩ 𝒳^♯_{f, 1/m_i}` (`fyInput`), whenever `q ∉ W_ex`
   (`remark_10_2_c`).
   * Under the coprimality assumption of [FY, Notation 5.29], `b'_i = 1` for `i > 2`, and the
     identification is literal (`remark_10_2_coprime`).
   * At `i = 2` the input is read as `∫^ac_{ϑ^{(2)}}[g_2^N ⊕ f_2^{m_2}]` with `ϑ^{(2)} = (1, 1)`
     (`fyInputTwo`), whose convolutions are those of `B_{N,M}` (`remark_10_2_d`). Without the
     coprimality assumption the same reading, with `f_i^{b'_i}`, applies at the other vertices.
   * Only convolutions are identified. `B_i` and `B_{N,M}` are the angular classes `∫^ac[S, rv ∘ h]`
     of Section 4 of these maps (`remark_10_2_a`, `remark_10_2_b`, the right side of
     Proposition 10.1 (b)), not their angular integrals of [FY, Remark 5.27].
   * The remark's comment that the list of values of `λ` in [FY, Notation 5.29] omits the case
     `i = 2` is about the text of [FY] and is not a target.
4. **Theorem 10.3.** `theorem_10_3` is the section-free form of [FY, Theorem 5.37], with the
   inputs corrected as in Remark 10.2, for `A ⊆ VF^n` and `g`, `f` definable over `ℂ`.
5. **Walls.** As in Sections 8 and 9, `W_sl`, `E(g, f)`, `W_ex = pr₁ E` and `ρ(g, f)` are any
   choices of Proposition 5.1, Proposition 5.3 and (5.6). The closed statements on the tube export
   these data: `theorem_10_3_tube` gives `W_sl` and `E(g, f)`, and `main_theorem_d_fy` gives the
   same data and the same five properties as Section 8's `main_theorem_d` (including that
   `W = W_sl ∪ W_ex` is a set of walls and that the contact terms vanish off it), with every
   conclusion stated for `W`.
