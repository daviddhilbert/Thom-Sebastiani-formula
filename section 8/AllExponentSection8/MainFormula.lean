import AllExponentSection8.Decomposition
import AllExponentSection8.CancelRegion

/-! # Section 8: the formula for all exponents (Theorem 8.1)

For `A ⊆ VF^n` and `g, f : A → VF` definable over `ℂ` (in the paper, the tube `𝒳` and the
functions `g`, `f`), positive integers `N`, `M`, `q = N/M = p/r` and `d = gcd(N, M)`:

* **Theorem 8.1 (a)**, equation (8.1) (`theorem_8_1_a`):
  `𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M}) + ∑_{w > q} R_N J_g(w)
    − ∑_{w ≥ q} R_M J_f(w) + K_q(d)`;
* (b) the jumps are supported on `W_sl` (`theorem_8_1_b`);
* (c) the contact differences `C_q(c; m) + D_q(c)` are supported on `E(g, f)` (`theorem_8_1_c`);
* (d) the three corrections vanish if `q > ρ(g, f)` (`theorem_8_1_d`);
* `theorem_8_1`: the four together.

The proof of (a) is the paper's: the decomposition of the Milnor fiber
(`milnorSumPow_decomposition`), Proposition 6.2 for the tails, (7.1) for the slice
`N v(g) = M v(f) = 1`, the region `N v(g) = M v(f) < 1` (`cancelContribution_eq`), Lemma 7.3 (b)
and `Ψ = Ψ̈ − Ψ̇`.

As in Sections 5–7, the sums run over any set of walls `W` of Proposition 5.1 (`IsSliceWallSet`), and
`E(g, f)`, `W_sl`, `ρ(g, f)` are any choices of Proposition 5.1, Proposition 5.3 and (5.6) (the
paper's statements depend on the choices made in the proofs). On the tube, `g` vanishes at `o`, so
`v(g) > 0`; this is the hypothesis `hg`, used where the paper uses it (for `T_f` in (a), and for the
cancellation of Theorem 7.6 in (c), (d)). The vanishing of `f` at `o` is not used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section8

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section4 AllExponent.Section5
open AllExponent.Section6 AllExponent.Section7

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- **Theorem 8.1 (a), equation (8.1).** With `q = N/M` and `d = gcd(N, M)`,
`𝒮_{g^N + f^M} = 𝒮_{g^N}([Z_f]) + 𝒮_{f^M} − Ψ(B_{N,M}) + ∑_{w > q} R_N J_g(w)
  − ∑_{w ≥ q} R_M J_f(w) + K_q(d)`,
the sums running over a set of walls `W` of Proposition 5.1 (the jumps vanish off `W`). -/
theorem theorem_8_1_a (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) (N M : ℕ+)
    {W : Finset ℚ} (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    milnorSumPow A g f N M =
      milnorOpZero A (powMap g N) f + milnorOpC A (powMap f M) -
            psiConv WeightSeq.oneOne le_rfl (angularInputB A g f N M) +
          ∑ w ∈ W.filter (fun w => (N : ℚ) / M < w),
            Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) -
        ∑ w ∈ W.filter (fun w => (N : ℚ) / M ≤ w),
          Rm M (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) +
        contactTerm A g f ((N : ℚ) / M) (Nat.gcd N M) := by
  rw [milnorSumPow_decomposition A g f N M,
    proposition_6_2_a_g A g f N M hW,
    proposition_6_2_a_f A g f hg N M hW,
    ← eq_7_1_a A g f N M,
    cancelContribution_eq A g f N M]
  unfold contactTerm
  simp only [slope_num N M, Finset.sum_add_distrib]
  rw [← lemma_7_3_b A g f N M, psiConv, AddMonoidHom.sub_apply]
  abel

/-- **Theorem 8.1 (b).** The jumps `J_g(w)`, `J_f(w)`, `w ∈ ℚ⁺`, are supported on the finite set
`W_sl`. -/
theorem theorem_8_1_b {W : Finset ℚ}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) W) :
    {w : ℚ | 0 < w ∧ jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w ≠ 0} ⊆ ↑W ∧
      {w : ℚ | 0 < w ∧ jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w ≠ 0} ⊆ ↑W := by
  constructor
  · rintro w ⟨hw, hne⟩
    rw [Finset.mem_coe]
    by_contra hwW
    exact hne (jumpG_eq_zero_of_not_mem (setCToS0 A) (mapCToS0 g) (mapCToS0 f) hW hw hwW)
  · rintro w ⟨hw, hne⟩
    rw [Finset.mem_coe]
    by_contra hwW
    exact hne (jumpF_eq_zero_of_not_mem (setCToS0 A) (mapCToS0 g) (mapCToS0 f) hW hw hwW)

/-- **Theorem 8.1 (c).** The contact differences `C_q(c; m) + D_q(c)` are supported on the finite
set `E(g, f)`: if `C_q(c; m) + D_q(c) ≠ 0` for some `m ∈ ℤ⁺`, with `q ∈ ℚ⁺` and `c ∈ ℂ^×`, then
`(q, c) ∈ E(g, f)`. -/
theorem theorem_8_1_c {E : Finset (ℚ × ℂ)} (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0)
    (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0)) :
    {e : ℚ × ℂ | 0 < e.1 ∧ e.2 ≠ 0 ∧
        ∃ m : ℕ+, contactClass A g f e.1 e.2 m + dq A g f e.1 e.2 ≠ 0} ⊆ ↑E := by
  rintro ⟨q, c⟩ ⟨hq, hc, m, hne⟩
  rw [Finset.mem_coe]
  by_contra hqc
  exact hne (corollary_7_7_a A g f hE hEP hg q hq c hc hqc m)

/-- **Theorem 8.1 (d).** If `q = N/M > ρ(g, f)`, the three corrections of (8.1) vanish: every jump
`J_g(w)` with `w > q` and every jump `J_f(w)` with `w ≥ q` is `0`, and `K_q(d) = 0`. -/
theorem theorem_8_1_d (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    {Wsl : Finset ℚ} {E : Finset (ℚ × ℂ)}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) Wsl)
    (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N M : ℕ+) (hq : rhoGF Wsl E < (N : ℚ) / M) :
    (∀ w : ℚ, (N : ℚ) / M < w → jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w = 0) ∧
      (∀ w : ℚ, (N : ℚ) / M ≤ w → jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w = 0) ∧
      contactTerm A g f ((N : ℚ) / M) (Nat.gcd N M) = 0 := by
  have hrho0 : (0 : ℚ) ≤ rhoGF Wsl E :=
    Finset.le_max' (insert 0 (wallsAll Wsl E)) 0 (Finset.mem_insert_self _ _)
  have hq0 : (0 : ℚ) < (N : ℚ) / M := lt_of_le_of_lt hrho0 hq
  have hle_Wsl : ∀ w ∈ Wsl, w ≤ rhoGF Wsl E := fun w hw =>
    Finset.le_max' (insert 0 (wallsAll Wsl E)) w
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have hwW : w ∉ Wsl := fun hmem => not_le_of_gt (hq.trans hw) (hle_Wsl w hmem)
    exact jumpG_eq_zero_of_not_mem (setCToS0 A) (mapCToS0 g) (mapCToS0 f) hW (hq0.trans hw) hwW
  · have hwW : w ∉ Wsl := fun hmem => not_le_of_gt (lt_of_lt_of_le hq hw) (hle_Wsl w hmem)
    exact jumpF_eq_zero_of_not_mem (setCToS0 A) (mapCToS0 g) (mapCToS0 f) hW
      (lt_of_lt_of_le hq0 hw) hwW
  · have hqEx : (N : ℚ) / M ∉ wallsEx E := fun hmem =>
      not_le_of_gt hq
        (Finset.le_max' (insert 0 (wallsAll Wsl E)) ((N : ℚ) / M)
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)))
    let d : ℕ+ := ⟨Nat.gcd N M, Nat.gcd_pos_of_pos_left _ N.pos⟩
    exact corollary_7_7_c A g f hE hEP hg ((N : ℚ) / M) hq0 hqEx d

/-- **Theorem 8.1.** (a)–(d) together, for a set `W_sl` of Proposition 5.1, a set `E(g, f)` of
Proposition 5.3 and `ρ(g, f)` of (5.6). -/
theorem theorem_8_1 (hg : ∀ x : A, 1 < Values.vfValueHom ((g x).val 0))
    {Wsl : Finset ℚ} {E : Finset (ℚ × ℂ)}
    (hW : IsSliceWallSet (setCToS0 A) (mapCToS0 g) (mapCToS0 f) Wsl)
    (hE : ∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) (hEP : AdmitsUniformExactPresentation A g f (omegaOffEDef E))
    (N M : ℕ+) :
    milnorSumPow A g f N M =
        milnorOpZero A (powMap g N) f + milnorOpC A (powMap f M) -
              psiConv WeightSeq.oneOne le_rfl (angularInputB A g f N M) +
            ∑ w ∈ Wsl.filter (fun w => (N : ℚ) / M < w),
              Rm N (jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) -
          ∑ w ∈ Wsl.filter (fun w => (N : ℚ) / M ≤ w),
            Rm M (jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w) +
          contactTerm A g f ((N : ℚ) / M) (Nat.gcd N M) ∧
      ({w : ℚ | 0 < w ∧ jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w ≠ 0} ⊆ ↑Wsl ∧
        {w : ℚ | 0 < w ∧ jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w ≠ 0} ⊆ ↑Wsl) ∧
      {e : ℚ × ℂ | 0 < e.1 ∧ e.2 ≠ 0 ∧
          ∃ m : ℕ+, contactClass A g f e.1 e.2 m + dq A g f e.1 e.2 ≠ 0} ⊆ ↑E ∧
      (rhoGF Wsl E < (N : ℚ) / M →
        (∀ w : ℚ, (N : ℚ) / M < w → jumpG (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w = 0) ∧
          (∀ w : ℚ, (N : ℚ) / M ≤ w → jumpF (setCToS0 A) (mapCToS0 g) (mapCToS0 f) w = 0) ∧
          contactTerm A g f ((N : ℚ) / M) (Nat.gcd N M) = 0) := by
  exact ⟨theorem_8_1_a A g f hg N M hW, theorem_8_1_b A g f hW,
    theorem_8_1_c A g f hE hEP hg, theorem_8_1_d A g f hg hW hE hEP N M⟩

end AllExponent.Section8
