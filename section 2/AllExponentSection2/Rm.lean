import «section 8».TruncClasses
import FubiniTheorems.Decomposition.TupleGraphIsomorphisms
import HilbertMathlib.Foundation.Grothendieck.ObjectClassAdditiveGeneration

/-! # Section 2.4: the operators `R_m`

For `m ∈ ℤ⁺` and a variety `Y` with a good `μ̂`-action factoring through `μ_n`, the paper puts
`R_m(Y) = μ_{mn} ×^{μ_n} Y`. Here `K^μ̂ Var_ℂ` (modulo the linear-action relations) is
`EquivariantVariety.ModifiedRing`, whose elements are classes `dcClass X` of diagonal constructible
objects: constructible sets `X ⊆ ℂ^r` with the diagonal action `ζ · c = (ζ^{a_j} c_j)_j` of rational
weights `w_j = a_j / N`.

For such an `X`, the map `[η, y] ↦ (η^N, (η^{a_j} y_j)_j)` is an equivariant isomorphism from
`μ_{mN} ×^{μ_N} X` onto the diagonal constructible set

  `R_m(X) = {(ε, z) : ε^m = 1, ∃ η, η^{mN} = 1, η^N = ε, (η^{-a_j} z_j)_j ∈ X}`

with the weights `(1/m, w_1/m, …, w_r/m)`. This is the formula used in the proof of Lemma 6.1, and
it is taken as the definition (`rmObject`); `rmDomain_eq_of_level` shows that it does not depend on
the level `N` chosen.

* `rmObject m X`: the object `R_m(X)`.
* `Rm m`: the additive map `R_m` on `K^μ̂ Var_ℂ`, characterized by `Rm_dcClass`.
* `lemma_2_1_a`, `lemma_2_1_b`: **Lemma 2.1**.
* `P m`: the class of `μ_m` with the action by multiplication; `P_one : P 1 = 1`. -/

set_option autoImplicit false

noncomputable section

namespace AllExponent.Section2

open Classical FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Truncation (dcClass)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A diagonal constructible object: a constructible set with a diagonal `μ̂`-action. -/
abbrev DCObject := DiagonalConstructible.Object

/-! ### Elementary helpers for roots of unity and definability in `Language.ring` -/

private def ringTermPow {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => ringTermPow t n * t

private theorem ringTermPow_realize {α : Type*} (t : Language.ring.Term α) (n : ℕ)
    (v : α → ℂ) : (ringTermPow t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => simp [ringTermPow]
  | succ n ih => simp [ringTermPow, ih, pow_succ]

private theorem definableFun_proj {α : Type*} (i : α) :
    (Set.univ : Set ℂ).DefinableFun Language.ring (fun v : α → ℂ => v i) :=
  Set.DefinableFun.proj Language.ring

private theorem definableFun_pow_proj {α : Type*} (i : α) (n : ℕ) :
    (Set.univ : Set ℂ).DefinableFun Language.ring (fun v : α → ℂ => v i ^ n) := by
  have h := (ringTermPow (Term.var i : Language.ring.Term α) n).definableFun_realize.of_empty
    (A := (Set.univ : Set ℂ))
  convert h using 1
  ext v
  simp [ringTermPow_realize]

private theorem definableFun_pow_mul_proj {α : Type*} (i j : α) (n : ℕ) :
    (Set.univ : Set ℂ).DefinableFun Language.ring (fun v : α → ℂ => v i ^ n * v j) := by
  have h := (ringTermPow (Term.var i : Language.ring.Term α) n *
    Term.var j).definableFun_realize.of_empty (A := (Set.univ : Set ℂ))
  convert h using 1
  ext v
  simp [ringTermPow_realize]

private theorem pow_ne_zero_of_pow_eq_one {η : ℂ} {M : ℕ} (hM : M ≠ 0) (h : η ^ M = 1) :
    η ≠ 0 := by
  intro h0
  rw [h0, zero_pow hM] at h
  exact zero_ne_one h

private theorem zpow_eq_pow_emod_of_pow_eq_one {η : ℂ} {M : ℕ} (hM : 0 < M) (h : η ^ M = 1)
    (k : ℤ) : η ^ k = η ^ (k % (M : ℤ)).toNat := by
  have hη : η ≠ 0 := pow_ne_zero_of_pow_eq_one hM.ne' h
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hmod_nn : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k hM0
  have hdecomp : k = (M : ℤ) * (k / (M : ℤ)) + ((k % (M : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hmod_nn]
    exact (Int.mul_ediv_add_emod k (M : ℤ)).symm
  conv_lhs => rw [hdecomp]
  rw [zpow_add₀ hη, zpow_mul, zpow_natCast, h, one_zpow, one_mul, zpow_natCast]

private theorem div_zpow_mul_neg_zpow {η η' : ℂ} (hη' : η' ≠ 0) (k : ℤ) :
    (η' / η) ^ k * η' ^ (-k) = η ^ (-k) := by
  rw [div_zpow, div_eq_mul_inv, mul_right_comm, ← zpow_add₀ hη', add_neg_cancel, zpow_zero,
    one_mul, zpow_neg]

private theorem exists_pow_eq_of_root {N k : ℕ+} {η : ℂ} (hη : η ^ (N : ℕ) = 1) :
    ∃ η' : ℂ, η' ^ (k : ℕ) = η := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hη0 : η ≠ 0 := pow_ne_zero_of_pow_eq_one N.ne_zero hη
  let ζ : rootsOfUnity (N : ℕ) ℂ :=
    ⟨Units.mk0 η hη0, (mem_rootsOfUnity (N : ℕ) _).mpr (by
      apply Units.ext
      simpa using hη)⟩
  obtain ⟨θ, hθ⟩ := finiteRootProjection_surjective N ζ
  refine ⟨((θ.val (N * k) : ℂˣ) : ℂ), ?_⟩
  have hcompat : θ.val (N * k) ^ (k : ℕ) = θ.val N := θ.property.2 N k
  have hproj : θ.val N = ζ.val := congrArg Subtype.val hθ
  have hval : (((θ.val (N * k) ^ (k : ℕ) : ℂˣ) : ℂ)) = ((ζ.val : ℂˣ) : ℂ) := by
    rw [hcompat, hproj]
  simpa [ζ] using hval

private theorem finiteInvariant_of_closed {n : ℕ} {N : ℕ+} {a : Fin n → ℤ}
    {S : Set (Fin n → ℂ)}
    (h : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ), x ∈ S → weightedAction a ζ.val x ∈ S) :
    FiniteInvariant N a S := by
  intro ζ x
  refine ⟨fun hx => ?_, h ζ x⟩
  have hx' := h ζ⁻¹ (weightedAction a ζ.val x) hx
  have hi : weightedAction a (ζ⁻¹).val (weightedAction a ζ.val x) = x := by
    rw [← weightedAction_mul]
    change weightedAction a (ζ.val⁻¹ * ζ.val) x = x
    rw [inv_mul_cancel, weightedAction_one]
  exact hi ▸ hx'

private theorem compatibleRootCharacter_inv_mul (η : CompatibleRoots ℂ) (q : ℚ) :
    compatibleRootCharacter η⁻¹ (Multiplicative.ofAdd q) *
      compatibleRootCharacter η (Multiplicative.ofAdd q) = 1 := by
  have h := congrFun (rationalAction_mul (fun _ : Fin 1 => q) η⁻¹ η (fun _ => 1)) 0
  rw [inv_mul_cancel, rationalAction_one] at h
  apply Units.ext
  simpa [rationalAction, ← mul_assoc] using h.symm

/-! ### Level, `rmDomain`, `rmObject`, `muObject` -/

/-- The level of `X`: the product of the denominators of its weights, a common denominator. -/
def level (X : DCObject) : ℕ+ :=
  ⟨∏ i, (X.weights i).den, Finset.prod_pos fun i _ => (X.weights i).den_pos⟩

/-- The integer weights of `X` at its level: `X.weights i = levelWeight X i / level X`. -/
def levelWeight (X : DCObject) (i : Fin X.arity) : ℤ :=
  (X.weights i).num * (((level X : ℕ) / (X.weights i).den : ℕ) : ℤ)

theorem weights_eq_levelWeight (X : DCObject) (i : Fin X.arity) :
    X.weights i = (levelWeight X i : ℚ) / (level X : ℕ) := by
  have hdvd : (X.weights i).den ∣ (level X : ℕ) :=
    Finset.dvd_prod_of_mem (fun j => (X.weights j).den) (Finset.mem_univ i)
  have hmul : ((level X : ℕ) / (X.weights i).den) * (X.weights i).den = (level X : ℕ) :=
    Nat.div_mul_cancel hdvd
  have hqmul : ((((level X : ℕ) / (X.weights i).den : ℕ) : ℚ)) * ((X.weights i).den : ℚ) =
      ((level X : ℕ) : ℚ) := by
    exact_mod_cast hmul
  have hL : ((level X : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (level X).ne_zero
  have hq0 : ((((level X : ℕ) / (X.weights i).den : ℕ) : ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hqmul
    exact hL hqmul.symm
  rw [levelWeight, Int.cast_mul, Int.cast_natCast, ← hqmul,
    mul_comm ((((level X : ℕ) / (X.weights i).den : ℕ) : ℚ)) ((X.weights i).den : ℚ),
    mul_div_mul_right _ _ hq0, Rat.num_div_den]

/-- The underlying set of `R_m(X)`. -/
def rmDomain (m : ℕ+) (X : DCObject) : Set (Fin (X.arity + 1) → ℂ) :=
  {x | x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ, η ^ ((m : ℕ) * (level X : ℕ)) = 1 ∧
    η ^ (level X : ℕ) = x 0 ∧ (fun i => η ^ (-(levelWeight X i)) * x i.succ) ∈ X.domain}

private theorem rmDomain_inflate {n : ℕ} (m N k : ℕ+) (a : Fin n → ℤ) (D : Set (Fin n → ℂ)) :
    {x : Fin (n + 1) → ℂ | x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ, η ^ ((m : ℕ) * (N : ℕ)) = 1 ∧
      η ^ (N : ℕ) = x 0 ∧ (fun i => η ^ (-(a i)) * x i.succ) ∈ D} =
    {x : Fin (n + 1) → ℂ | x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ,
      η ^ ((m : ℕ) * ((k * N : ℕ+) : ℕ)) = 1 ∧
      η ^ ((k * N : ℕ+) : ℕ) = x 0 ∧ (fun i => η ^ (-((k : ℤ) * a i)) * x i.succ) ∈ D} := by
  ext x
  constructor
  · rintro ⟨hx0, η, hη1, hηN, hmem⟩
    obtain ⟨η', hη'⟩ := exists_pow_eq_of_root (N := m * N) (k := k)
      (by simpa [PNat.mul_coe] using hη1)
    refine ⟨hx0, η', ?_, ?_, ?_⟩
    · calc
        η' ^ ((m : ℕ) * ((k * N : ℕ+) : ℕ))
            = η' ^ ((k : ℕ) * ((m : ℕ) * (N : ℕ))) := by
              simp only [PNat.mul_coe]; ring_nf
        _ = (η' ^ (k : ℕ)) ^ ((m : ℕ) * (N : ℕ)) := pow_mul _ _ _
        _ = 1 := by rw [hη', hη1]
    · calc
        η' ^ ((k * N : ℕ+) : ℕ) = (η' ^ (k : ℕ)) ^ (N : ℕ) := by
          simp only [PNat.mul_coe, pow_mul]
        _ = x 0 := by rw [hη', hηN]
    · convert hmem using 1
      ext i
      congr 1
      calc
        η' ^ (-((k : ℤ) * a i)) = η' ^ ((k : ℤ) * (-(a i))) := by ring_nf
        _ = (η' ^ (k : ℤ)) ^ (-(a i)) := zpow_mul _ _ _
        _ = η ^ (-(a i)) := by rw [zpow_natCast, hη']
  · rintro ⟨hx0, η', hη'1, hη'N, hmem⟩
    refine ⟨hx0, η' ^ (k : ℕ), ?_, ?_, ?_⟩
    · calc
        (η' ^ (k : ℕ)) ^ ((m : ℕ) * (N : ℕ))
            = η' ^ ((k : ℕ) * ((m : ℕ) * (N : ℕ))) := (pow_mul _ _ _).symm
        _ = η' ^ ((m : ℕ) * ((k * N : ℕ+) : ℕ)) := by
              simp only [PNat.mul_coe]; ring_nf
        _ = 1 := hη'1
    · rw [← pow_mul]
      simpa only [PNat.mul_coe] using hη'N
    · convert hmem using 1
      ext i
      congr 1
      calc
        (η' ^ (k : ℕ)) ^ (-(a i)) = (η' ^ (k : ℤ)) ^ (-(a i)) := by rw [zpow_natCast]
        _ = η' ^ ((k : ℤ) * (-(a i))) := (zpow_mul _ _ _).symm
        _ = η' ^ (-((k : ℤ) * a i)) := by ring_nf

/-- The formula for `R_m(X)` at any level `N` with integer weights `a`. -/
theorem rmDomain_eq_of_level (m : ℕ+) (X : DCObject) (N : ℕ+) (a : Fin X.arity → ℤ)
    (ha : ∀ i, X.weights i = (a i : ℚ) / (N : ℕ)) :
    rmDomain m X = {x | x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ, η ^ ((m : ℕ) * (N : ℕ)) = 1 ∧
      η ^ (N : ℕ) = x 0 ∧ (fun i => η ^ (-(a i)) * x i.succ) ∈ X.domain} := by
  have h1 := rmDomain_inflate m (level X) N (levelWeight X) X.domain
  have h2 := rmDomain_inflate m N (level X) a X.domain
  have hwa : ∀ i : Fin X.arity, (N : ℤ) * levelWeight X i = (level X : ℤ) * a i := by
    intro i
    have hq : (levelWeight X i : ℚ) / (level X : ℕ) = (a i : ℚ) / (N : ℕ) :=
      (weights_eq_levelWeight X i).symm.trans (ha i)
    have hL : ((level X : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (level X).ne_zero
    have hN : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
    have hcross : (levelWeight X i : ℚ) * (N : ℕ) = (a i : ℚ) * (level X : ℕ) :=
      (div_eq_div_iff hL hN).mp hq
    have hcross' : ((N : ℤ) * levelWeight X i : ℚ) = ((level X : ℤ) * a i : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hcross'
  have hmid :
      {x : Fin (X.arity + 1) → ℂ | x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ,
        η ^ ((m : ℕ) * ((N * level X : ℕ+) : ℕ)) = 1 ∧
        η ^ ((N * level X : ℕ+) : ℕ) = x 0 ∧
        (fun i => η ^ (-((N : ℤ) * levelWeight X i)) * x i.succ) ∈ X.domain} =
      {x : Fin (X.arity + 1) → ℂ | x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ,
        η ^ ((m : ℕ) * ((level X * N : ℕ+) : ℕ)) = 1 ∧
        η ^ ((level X * N : ℕ+) : ℕ) = x 0 ∧
        (fun i => η ^ (-((level X : ℤ) * a i)) * x i.succ) ∈ X.domain} := by
    ext x
    simp only [Set.mem_ofPred_eq, mul_comm N (level X), hwa]
  exact h1.trans (hmid.trans h2.symm)

private theorem rmDomain_iff_of_root (m : ℕ+) (X : DCObject) (N : ℕ+) (a : Fin X.arity → ℤ)
    (ha : ∀ i, X.weights i = (a i : ℚ) / (N : ℕ))
    (x : Fin (X.arity + 1) → ℂ) (hx0 : x 0 ^ (m : ℕ) = 1)
    (η : ℂ) (hηN : η ^ (N : ℕ) = x 0) :
    x ∈ rmDomain m X ↔ (fun i => η ^ (-(a i)) * x i.succ) ∈ X.domain := by
  rw [rmDomain_eq_of_level m X N a ha]
  have hηmN : η ^ ((m : ℕ) * (N : ℕ)) = 1 := by
    rw [mul_comm, pow_mul, hηN, hx0]
  constructor
  · rintro ⟨_, η', hη'mN, hη'N, hmem⟩
    have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    have hmN : (m : ℕ) * (N : ℕ) ≠ 0 := Nat.mul_ne_zero m.ne_zero N.ne_zero
    have hη0 : η ≠ 0 := pow_ne_zero_of_pow_eq_one hmN hηmN
    have hη'0 : η' ≠ 0 := pow_ne_zero_of_pow_eq_one hmN hη'mN
    have hx00 : x 0 ≠ 0 := pow_ne_zero_of_pow_eq_one m.ne_zero hx0
    have hζ0 : η' / η ≠ 0 := div_ne_zero hη'0 hη0
    let ζ : rootsOfUnity (N : ℕ) ℂ :=
      ⟨Units.mk0 (η' / η) hζ0, (mem_rootsOfUnity (N : ℕ) _).mpr (by
        apply Units.ext
        simp [div_pow, hη'N, hηN, hx00])⟩
    have hfin : FiniteInvariant N a X.domain := by
      rw [← rationalInvariant_iff_finite N a X.domain]
      have hw : (fun i => (a i : ℚ) / (N : ℕ)) = X.weights := funext fun i => (ha i).symm
      rw [hw]
      exact X.invariant
    have hact : weightedAction a ζ.val (fun i => η' ^ (-(a i)) * x i.succ) =
        fun i => η ^ (-(a i)) * x i.succ := by
      ext i
      change ((Units.mk0 (η' / η) hζ0 ^ a i : ℂˣ) : ℂ) * (η' ^ (-(a i)) * x i.succ) = _
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← mul_assoc,
        div_zpow_mul_neg_zpow hη'0 (a i)]
    rw [← hact]
    exact (hfin ζ _).mpr hmem
  · intro hmem
    exact ⟨hx0, η, hηmN, hηN, hmem⟩

/-- The object `R_m(X) = μ_{mN} ×^{μ_N} X`, with the weights `(1/m, w/m)`. -/
def rmObject (m : ℕ+) (X : DCObject) : DCObject where
  arity := X.arity + 1
  weights := Fin.cons ((1 : ℚ) / (m : ℕ)) (fun i => X.weights i / (m : ℕ))
  domain := rmDomain m X
  definable := by
    let N : ℕ := (level X : ℕ)
    let M : ℕ := (m : ℕ) * N
    have hMpos : 0 < M := Nat.mul_pos m.pos (level X).pos
    let r : Fin X.arity → ℕ := fun i => (-(levelWeight X i) % (M : ℤ)).toNat
    let F : (Fin (X.arity + 1) ⊕ Unit → ℂ) → Fin X.arity → ℂ :=
      fun w i => w (Sum.inr ()) ^ r i * w (Sum.inl i.succ)
    have hF : (Set.univ : Set ℂ).DefinableMap Language.ring F := fun i =>
      definableFun_pow_mul_proj (Sum.inr ()) (Sum.inl i.succ) (r i)
    have h1 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin (X.arity + 1) ⊕ Unit → ℂ | w (Sum.inl 0) ^ (m : ℕ) = 1} :=
      (definableFun_pow_proj (Sum.inl 0) (m : ℕ)).ofPred_eq_const (Set.mem_univ 1)
    have h2 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin (X.arity + 1) ⊕ Unit → ℂ | w (Sum.inr ()) ^ M = 1} :=
      (definableFun_pow_proj (Sum.inr ()) M).ofPred_eq_const (Set.mem_univ 1)
    have h3 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin (X.arity + 1) ⊕ Unit → ℂ | w (Sum.inr ()) ^ N = w (Sum.inl 0)} :=
      (definableFun_pow_proj (Sum.inr ()) N).ofPred_eq (definableFun_proj (Sum.inl 0))
    have h4 : (Set.univ : Set ℂ).Definable Language.ring (F ⁻¹' X.domain) :=
      X.definable.preimage_map hF
    have hS := ((h1.inter h2).inter (h3.inter h4)).exists_of_finite
    convert hS using 1
    ext x
    constructor
    · rintro ⟨hx0, η, hη1, hηN, hmem⟩
      refine ⟨fun _ => η, ⟨⟨hx0, hη1⟩, ⟨hηN, ?_⟩⟩⟩
      change (fun i => η ^ r i * x i.succ) ∈ X.domain
      have heq : (fun i => η ^ r i * x i.succ) = fun i => η ^ (-(levelWeight X i)) * x i.succ := by
        ext i
        congr 1
        exact (zpow_eq_pow_emod_of_pow_eq_one hMpos hη1 (-(levelWeight X i))).symm
      rwa [heq]
    · rintro ⟨u, ⟨hx0, hη1⟩, ⟨hηN, hmem⟩⟩
      refine ⟨hx0, u (), hη1, hηN, ?_⟩
      change (fun i => u () ^ r i * x i.succ) ∈ X.domain at hmem
      have heq : (fun i => u () ^ (-(levelWeight X i)) * x i.succ) =
          fun i => u () ^ r i * x i.succ := by
        ext i
        congr 1
        exact zpow_eq_pow_emod_of_pow_eq_one hMpos hη1 (-(levelWeight X i))
      rwa [heq]
  invariant := by
    let N : ℕ+ := level X
    let b : Fin (X.arity + 1) → ℤ := Fin.cons (N : ℤ) (levelWeight X)
    have hw : Fin.cons ((1 : ℚ) / (m : ℕ)) (fun i => X.weights i / (m : ℕ)) =
        fun j => (b j : ℚ) / ((m * N : ℕ+) : ℕ) := by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, b, PNat.mul_coe, Nat.cast_mul, Int.cast_natCast]
        have hN : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
        field_simp
      · simp only [Fin.cons_succ, b, PNat.mul_coe, Nat.cast_mul]
        rw [weights_eq_levelWeight X i, div_div, mul_comm ((N : ℕ) : ℚ) ((m : ℕ) : ℚ)]
    rw [hw, rationalInvariant_iff_finite (m * N) b (rmDomain m X)]
    refine finiteInvariant_of_closed fun ζ x hx => ?_
    have : NeZero ((m * N : ℕ+) : ℕ) := ⟨(m * N).ne_zero⟩
    have hζ1 : ((ζ.val : ℂˣ) : ℂ) ^ ((m : ℕ) * (N : ℕ)) = 1 := by
      have h := (mem_rootsOfUnity ((m * N : ℕ+) : ℕ) ζ.val).mp ζ.property
      have h' : (((ζ.val ^ ((m * N : ℕ+) : ℕ) : ℂˣ) : ℂ)) = 1 := by rw [h]; rfl
      simpa only [Units.val_pow_eq_pow_val, PNat.mul_coe] using h'
    have hζ0 : ((ζ.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    obtain ⟨hx0, η, hη1, hηN, hmem⟩ := hx
    refine ⟨?_, ((ζ.val : ℂˣ) : ℂ) * η, ?_, ?_, ?_⟩
    · change (((ζ.val ^ (N : ℤ) : ℂˣ) : ℂ) * x 0) ^ (m : ℕ) = 1
      rw [Units.val_zpow_eq_zpow_val, zpow_natCast, mul_pow, ← pow_mul, mul_comm (N : ℕ) (m : ℕ),
        hζ1, hx0, mul_one]
    · rw [mul_pow, hζ1, hη1, mul_one]
    · change (((ζ.val : ℂˣ) : ℂ) * η) ^ (N : ℕ) = ((ζ.val ^ (N : ℤ) : ℂˣ) : ℂ) * x 0
      rw [mul_pow, hηN, Units.val_zpow_eq_zpow_val, zpow_natCast]
    · convert hmem using 1
      ext i
      change (((ζ.val : ℂˣ) : ℂ) * η) ^ (-(levelWeight X i)) *
          (((ζ.val ^ levelWeight X i : ℂˣ) : ℂ) * x i.succ) = _
      rw [mul_zpow, Units.val_zpow_eq_zpow_val, mul_assoc, mul_left_comm (η ^ (-(levelWeight X i))),
        ← mul_assoc (((ζ.val : ℂˣ) : ℂ) ^ (-(levelWeight X i))),
        ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero, one_mul]

/-- `μ_m` with the action by multiplication. -/
def muObject (m : ℕ+) : DCObject where
  arity := 1
  weights := fun _ => (1 : ℚ) / (m : ℕ)
  domain := {x | x 0 ^ (m : ℕ) = 1}
  definable := (definableFun_pow_proj (0 : Fin 1) (m : ℕ)).ofPred_eq_const (Set.mem_univ 1)
  invariant := by
    have hw : (fun _ : Fin 1 => (1 : ℚ) / (m : ℕ)) = fun _ => ((1 : ℤ) : ℚ) / (m : ℕ) := by
      ext; simp
    rw [hw, rationalInvariant_iff_finite m (fun _ => (1 : ℤ))]
    refine finiteInvariant_of_closed fun ζ x hx => ?_
    have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    have hζ1 : ((ζ.val : ℂˣ) : ℂ) ^ (m : ℕ) = 1 := by
      have h := (mem_rootsOfUnity (m : ℕ) ζ.val).mp ζ.property
      have h' : (((ζ.val ^ (m : ℕ) : ℂˣ) : ℂ)) = 1 := by rw [h]; rfl
      simpa only [Units.val_pow_eq_pow_val] using h'
    change (((ζ.val ^ (1 : ℤ) : ℂˣ) : ℂ) * x 0) ^ (m : ℕ) = 1
    rw [zpow_one, mul_pow, hζ1, hx, mul_one]

/-- `P_m`: the class of `μ_m` with the action by multiplication. -/
def P (m : ℕ+) : EquivariantVariety.ModifiedRing := dcClass (muObject m)

/-! ### Isomorphisms of diagonal constructible objects -/

private def isoOfCoordEquiv (X Y : DCObject) (σ : Fin Y.arity ≃ Fin X.arity)
    (hw : ∀ j, Y.weights j = X.weights (σ.toFun j))
    (hd : ∀ x, x ∘ σ ∈ Y.domain ↔ x ∈ X.domain) :
    DiagonalConstructible.Iso X Y := by
  let e : X.domain ≃ Y.domain :=
    { toFun := fun x => ⟨x.val ∘ σ, (hd x.val).mpr x.property⟩
      invFun := fun y => ⟨y.val ∘ σ.symm, (hd (y.val ∘ σ.symm)).mp (by
        have h : (y.val ∘ σ.symm) ∘ σ = y.val := by ext j; simp
        simp [h])⟩
      left_inv := fun x => Subtype.ext (by ext i; simp)
      right_inv := fun y => Subtype.ext (by ext j; simp) }
  have hgraph : framedEquivGraph X.domain Y.domain e =
      ((fun z : Fin (X.arity + Y.arity) → ℂ => z ∘ Fin.castAdd Y.arity) ⁻¹' X.domain) ∩
      ⋂ j : Fin Y.arity, {z : Fin (X.arity + Y.arity) → ℂ |
        z (Fin.natAdd X.arity j) = z (Fin.castAdd Y.arity (σ j))} := by
    ext z
    simp only [framedEquivGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter]
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨?_, fun j => ?_⟩
      · have hxc : z ∘ Fin.castAdd Y.arity = x.val := hx
        rw [hxc]
        exact x.property
      · have hyj := congrFun hy j
        have hxj := congrFun hx (σ j)
        exact hyj.trans hxj.symm
    · rintro ⟨hx, heq⟩
      refine ⟨⟨z ∘ Fin.castAdd Y.arity, hx⟩, rfl, ?_⟩
      ext j
      exact heq j
  refine
    { equiv := e
      graph_definable := by
        rw [hgraph]
        exact (X.definable.preimage_comp (Fin.castAdd Y.arity)).inter
          (Set.definable_iInter_of_finite fun j =>
            (definableFun_proj (Fin.natAdd X.arity j)).ofPred_eq
              (definableFun_proj (Fin.castAdd Y.arity (σ j))))
      graph_invariant := by
        rw [hgraph]
        intro η z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
        have hl : (rationalAction (Fin.append X.weights Y.weights) η z) ∘ Fin.castAdd Y.arity =
            rationalAction X.weights η (z ∘ Fin.castAdd Y.arity) := by
          ext i; simp [rationalAction]
        refine and_congr (by rw [hl]; exact X.invariant η _) (forall_congr' fun j => ?_)
        simp only [rationalAction, Fin.append_left, Fin.append_right, hw j]
        exact mul_right_inj' (Units.ne_zero _) }

private def isoRefl (X : DCObject) : DiagonalConstructible.Iso X X :=
  isoOfCoordEquiv X X (Equiv.refl _) (fun _ => rfl) (fun _ => Iff.rfl)

private def isoTrans {X Y Z : DCObject}
    (f : DiagonalConstructible.Iso X Y) (g : DiagonalConstructible.Iso Y Z) :
    DiagonalConstructible.Iso X Z := by
  let e : X.domain ≃ Z.domain := f.equiv.trans g.equiv
  let ι₁ : Fin (X.arity + Y.arity) → Fin (X.arity + Z.arity) ⊕ Fin Y.arity :=
    Fin.addCases (fun i => Sum.inl (Fin.castAdd Z.arity i)) Sum.inr
  let ι₂ : Fin (Y.arity + Z.arity) → Fin (X.arity + Z.arity) ⊕ Fin Y.arity :=
    Fin.addCases Sum.inr (fun k => Sum.inl (Fin.natAdd X.arity k))
  have hgraph : framedEquivGraph X.domain Z.domain e =
      {w : Fin (X.arity + Z.arity) → ℂ | ∃ y : Fin Y.arity → ℂ,
        Sum.elim w y ∘ ι₁ ∈ framedEquivGraph X.domain Y.domain f.equiv ∧
        Sum.elim w y ∘ ι₂ ∈ framedEquivGraph Y.domain Z.domain g.equiv} := by
    ext w
    constructor
    · rintro ⟨x, hx, hz⟩
      refine ⟨(f.equiv x).val, ?_, ?_⟩
      · refine ⟨x, ?_, ?_⟩
        · ext i; simpa [ι₁] using congrFun hx i
        · ext j; simp [ι₁]
      · refine ⟨f.equiv x, ?_, ?_⟩
        · ext j; simp [ι₂]
        · ext k; simpa [ι₂, e] using congrFun hz k
    · rintro ⟨y, ⟨x, hxf, hyf⟩, ⟨y', hyg, hzg⟩⟩
      have hyy' : f.equiv x = y' := by
        apply Subtype.ext
        ext j
        have h1 : y j = (f.equiv x).val j := by simpa [ι₁] using congrFun hyf j
        have h2 : y j = y'.val j := by simpa [ι₂] using congrFun hyg j
        exact h1.symm.trans h2
      refine ⟨x, ?_, ?_⟩
      · ext i; simpa [ι₁] using congrFun hxf i
      · ext k
        change w (Fin.natAdd X.arity k) = (g.equiv (f.equiv x)).val k
        rw [hyy']
        simpa [ι₂] using congrFun hzg k
  refine
    { equiv := e
      graph_definable := by
        rw [hgraph]
        exact ((f.graph_definable.preimage_comp ι₁).inter
          (g.graph_definable.preimage_comp ι₂)).exists_of_finite
      graph_invariant := by
        rw [hgraph]
        intro η w
        constructor
        · rintro ⟨y, hf, hg⟩
          refine ⟨rationalAction Y.weights η⁻¹ y, ?_, ?_⟩
          · have h1 : Sum.elim w (rationalAction Y.weights η⁻¹ y) ∘ ι₁ =
                rationalAction (Fin.append X.weights Y.weights) η⁻¹
                  (Sum.elim (rationalAction (Fin.append X.weights Z.weights) η w) y ∘ ι₁) := by
              ext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k
              · simp [ι₁, rationalAction, ← mul_assoc, ← Units.val_mul,
                  compatibleRootCharacter_inv_mul]
              · simp [ι₁, rationalAction]
            rw [h1]
            exact (f.graph_invariant η⁻¹ _).mpr hf
          · have h2 : Sum.elim w (rationalAction Y.weights η⁻¹ y) ∘ ι₂ =
                rationalAction (Fin.append Y.weights Z.weights) η⁻¹
                  (Sum.elim (rationalAction (Fin.append X.weights Z.weights) η w) y ∘ ι₂) := by
              ext k
              refine Fin.addCases (fun j => ?_) (fun i => ?_) k
              · simp [ι₂, rationalAction]
              · simp [ι₂, rationalAction, ← mul_assoc, ← Units.val_mul,
                  compatibleRootCharacter_inv_mul]
            rw [h2]
            exact (g.graph_invariant η⁻¹ _).mpr hg
        · rintro ⟨y, hf, hg⟩
          refine ⟨rationalAction Y.weights η y, ?_, ?_⟩
          · have h1 : Sum.elim (rationalAction (Fin.append X.weights Z.weights) η w)
                (rationalAction Y.weights η y) ∘ ι₁ =
                rationalAction (Fin.append X.weights Y.weights) η (Sum.elim w y ∘ ι₁) := by
              ext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [ι₁, rationalAction]
            rw [h1]
            exact (f.graph_invariant η _).mpr hf
          · have h2 : Sum.elim (rationalAction (Fin.append X.weights Z.weights) η w)
                (rationalAction Y.weights η y) ∘ ι₂ =
                rationalAction (Fin.append Y.weights Z.weights) η (Sum.elim w y ∘ ι₂) := by
              ext k
              refine Fin.addCases (fun j => ?_) (fun i => ?_) k <;> simp [ι₂, rationalAction]
            rw [h2]
            exact (g.graph_invariant η _).mpr hg }

private def productCommEquiv (p q : ℕ) : Fin (q + p) ≃ Fin (p + q) where
  toFun := Fin.addCases (Fin.natAdd p) (Fin.castAdd q)
  invFun := Fin.addCases (Fin.natAdd q) (Fin.castAdd p)
  left_inv k := Fin.addCases (by simp) (by simp) k
  right_inv k := Fin.addCases (by simp) (by simp) k

private def productCommIso (X Y : DCObject) :
    DiagonalConstructible.Iso (DiagonalConstructible.product X Y)
      (DiagonalConstructible.product Y X) :=
  isoOfCoordEquiv (DiagonalConstructible.product X Y) (DiagonalConstructible.product Y X)
    (productCommEquiv X.arity Y.arity)
    (fun j => by
      dsimp only [DiagonalConstructible.product] at j ⊢
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [productCommEquiv]
      · simp [productCommEquiv])
    (fun x => by
      dsimp only [DiagonalConstructible.product] at x ⊢
      change ((fun i => x (productCommEquiv X.arity Y.arity (Fin.castAdd X.arity i))) ∈ Y.domain ∧
          (fun j => x (productCommEquiv X.arity Y.arity (Fin.natAdd Y.arity j))) ∈ X.domain) ↔
        ((fun i => x (Fin.castAdd Y.arity i)) ∈ X.domain ∧
          (fun j => x (Fin.natAdd X.arity j)) ∈ Y.domain)
      have h1 : ∀ i, productCommEquiv X.arity Y.arity (Fin.castAdd X.arity i) = Fin.natAdd X.arity i :=
        fun i => by simp [productCommEquiv]
      have h2 : ∀ j, productCommEquiv X.arity Y.arity (Fin.natAdd Y.arity j) = Fin.castAdd Y.arity j :=
        fun j => by simp [productCommEquiv]
      simp only [h1, h2]
      exact and_comm)

private def productUnitLeftIso (X : DCObject) :
    DiagonalConstructible.Iso (DiagonalConstructible.product DiagonalConstructible.unit X) X :=
  isoOfCoordEquiv (DiagonalConstructible.product DiagonalConstructible.unit X) X
    (finCongr (Nat.zero_add X.arity).symm)
    (fun j => by
      have h : finCongr (Nat.zero_add X.arity).symm j = Fin.natAdd 0 j := by ext; simp
      change X.weights j = Fin.append Fin.elim0 X.weights (finCongr (Nat.zero_add X.arity).symm j)
      rw [h]
      simp)
    (fun x => by
      have h : ∀ j, finCongr (Nat.zero_add X.arity).symm j = Fin.natAdd 0 j := fun j => by ext; simp
      dsimp only [DiagonalConstructible.product, DiagonalConstructible.unit] at x ⊢
      change (fun j => x (finCongr (Nat.zero_add X.arity).symm j)) ∈ X.domain ↔
        (fun i : Fin 0 => x (Fin.castAdd X.arity i)) ∈ Set.univ ∧
        (fun j => x (Fin.natAdd 0 j)) ∈ X.domain
      simp [h])

private def productUnitRightIso (X : DCObject) :
    DiagonalConstructible.Iso (DiagonalConstructible.product X DiagonalConstructible.unit) X :=
  isoOfCoordEquiv (DiagonalConstructible.product X DiagonalConstructible.unit) X
    (finCongr (Nat.add_zero X.arity).symm)
    (fun j => by
      have h : finCongr (Nat.add_zero X.arity).symm j = Fin.castAdd 0 j := by ext; simp
      change X.weights j = Fin.append X.weights Fin.elim0 (finCongr (Nat.add_zero X.arity).symm j)
      rw [h]
      simp)
    (fun x => by
      have h : ∀ j, finCongr (Nat.add_zero X.arity).symm j = Fin.castAdd 0 j := fun j => by ext; simp
      dsimp only [DiagonalConstructible.product, DiagonalConstructible.unit] at x ⊢
      change (fun j => x (finCongr (Nat.add_zero X.arity).symm j)) ∈ X.domain ↔
        (fun j => x (Fin.castAdd 0 j)) ∈ X.domain ∧
        (fun i : Fin 0 => x (Fin.natAdd X.arity i)) ∈ Set.univ
      simp)

private def productAssocEquiv (p q r : ℕ) : Fin (p + (q + r)) ≃ Fin ((p + q) + r) where
  toFun := Fin.addCases
    (fun i => Fin.castAdd r (Fin.castAdd q i))
    (Fin.addCases (fun j => Fin.castAdd r (Fin.natAdd p j)) (Fin.natAdd (p + q)))
  invFun := Fin.addCases
    (Fin.addCases (Fin.castAdd (q + r)) (fun j => Fin.natAdd p (Fin.castAdd r j)))
    (fun l => Fin.natAdd p (Fin.natAdd q l))
  left_inv k := by
    refine Fin.addCases (fun i => ?_) (fun jk => ?_) k
    · simp
    · refine Fin.addCases (fun j => ?_) (fun l => ?_) jk <;> simp
  right_inv k := by
    refine Fin.addCases (fun ij => ?_) (fun l => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) ij <;> simp
    · simp

private def productAssocIso (X Y Z : DCObject) :
    DiagonalConstructible.Iso
      (DiagonalConstructible.product (DiagonalConstructible.product X Y) Z)
      (DiagonalConstructible.product X (DiagonalConstructible.product Y Z)) := by
  let σ := productAssocEquiv X.arity Y.arity Z.arity
  have h1 : ∀ i, σ (Fin.castAdd (Y.arity + Z.arity) i) =
      Fin.castAdd Z.arity (Fin.castAdd Y.arity i) := fun i => by simp [σ, productAssocEquiv]
  have h2 : ∀ j, σ (Fin.natAdd X.arity (Fin.castAdd Z.arity j)) =
      Fin.castAdd Z.arity (Fin.natAdd X.arity j) := fun j => by simp [σ, productAssocEquiv]
  have h3 : ∀ l, σ (Fin.natAdd X.arity (Fin.natAdd Y.arity l)) =
      Fin.natAdd (X.arity + Y.arity) l := fun l => by simp [σ, productAssocEquiv]
  refine isoOfCoordEquiv _ _ σ (fun k => ?_) (fun x => ?_)
  · dsimp only [DiagonalConstructible.product] at k ⊢
    refine Fin.addCases (fun i => ?_) (fun jk => ?_) k
    · simp [σ, productAssocEquiv]
    · refine Fin.addCases (fun j => ?_) (fun l => ?_) jk <;> simp [σ, productAssocEquiv]
  · dsimp only [DiagonalConstructible.product] at x ⊢
    change ((fun i => x (σ (Fin.castAdd (Y.arity + Z.arity) i))) ∈ X.domain ∧
        ((fun j => x (σ (Fin.natAdd X.arity (Fin.castAdd Z.arity j)))) ∈ Y.domain ∧
          (fun l => x (σ (Fin.natAdd X.arity (Fin.natAdd Y.arity l)))) ∈ Z.domain)) ↔
      (((fun i => x (Fin.castAdd Z.arity (Fin.castAdd Y.arity i))) ∈ X.domain ∧
          (fun j => x (Fin.castAdd Z.arity (Fin.natAdd X.arity j))) ∈ Y.domain) ∧
        (fun l => x (Fin.natAdd (X.arity + Y.arity) l)) ∈ Z.domain)
    simp only [h1, h2, h3]
    exact and_assoc.symm

private def productSwapLeftEquiv (p q r : ℕ) : Fin (p + (q + r)) ≃ Fin (q + (p + r)) where
  toFun := Fin.addCases
    (fun i => Fin.natAdd q (Fin.castAdd r i))
    (Fin.addCases (Fin.castAdd (p + r)) (fun l => Fin.natAdd q (Fin.natAdd p l)))
  invFun := Fin.addCases
    (fun j => Fin.natAdd p (Fin.castAdd r j))
    (Fin.addCases (Fin.castAdd (q + r)) (fun l => Fin.natAdd p (Fin.natAdd q l)))
  left_inv k := by
    refine Fin.addCases (fun i => ?_) (fun jk => ?_) k
    · simp
    · refine Fin.addCases (fun j => ?_) (fun l => ?_) jk <;> simp
  right_inv k := by
    refine Fin.addCases (fun j => ?_) (fun il => ?_) k
    · simp
    · refine Fin.addCases (fun i => ?_) (fun l => ?_) il <;> simp

private def productSwapLeftIso (X Y Z : DCObject) :
    DiagonalConstructible.Iso
      (DiagonalConstructible.product Y (DiagonalConstructible.product X Z))
      (DiagonalConstructible.product X (DiagonalConstructible.product Y Z)) := by
  let σ := productSwapLeftEquiv X.arity Y.arity Z.arity
  have h1 : ∀ i, σ (Fin.castAdd (Y.arity + Z.arity) i) =
      Fin.natAdd Y.arity (Fin.castAdd Z.arity i) := fun i => by simp [σ, productSwapLeftEquiv]
  have h2 : ∀ j, σ (Fin.natAdd X.arity (Fin.castAdd Z.arity j)) =
      Fin.castAdd (X.arity + Z.arity) j := fun j => by simp [σ, productSwapLeftEquiv]
  have h3 : ∀ l, σ (Fin.natAdd X.arity (Fin.natAdd Y.arity l)) =
      Fin.natAdd Y.arity (Fin.natAdd X.arity l) := fun l => by simp [σ, productSwapLeftEquiv]
  refine isoOfCoordEquiv _ _ σ (fun k => ?_) (fun x => ?_)
  · dsimp only [DiagonalConstructible.product] at k ⊢
    refine Fin.addCases (fun i => ?_) (fun jk => ?_) k
    · simp [σ, productSwapLeftEquiv]
    · refine Fin.addCases (fun j => ?_) (fun l => ?_) jk <;> simp [σ, productSwapLeftEquiv]
  · dsimp only [DiagonalConstructible.product] at x ⊢
    change ((fun i => x (σ (Fin.castAdd (Y.arity + Z.arity) i))) ∈ X.domain ∧
        ((fun j => x (σ (Fin.natAdd X.arity (Fin.castAdd Z.arity j)))) ∈ Y.domain ∧
          (fun l => x (σ (Fin.natAdd X.arity (Fin.natAdd Y.arity l)))) ∈ Z.domain)) ↔
      ((fun j => x (Fin.castAdd (X.arity + Z.arity) j)) ∈ Y.domain ∧
        ((fun i => x (Fin.natAdd Y.arity (Fin.castAdd Z.arity i))) ∈ X.domain ∧
          (fun l => x (Fin.natAdd Y.arity (Fin.natAdd X.arity l))) ∈ Z.domain))
    simp only [h1, h2, h3]
    exact and_left_comm

private def productCongrLeft {X₁ X₂ : DCObject}
    (f : DiagonalConstructible.Iso X₁ X₂) (Y : DCObject) :
    DiagonalConstructible.Iso (DiagonalConstructible.product X₁ Y)
      (DiagonalConstructible.product X₂ Y) := by
  let ι : Fin (X₁.arity + X₂.arity) → Fin ((X₁.arity + Y.arity) + (X₂.arity + Y.arity)) :=
    Fin.addCases (fun i => Fin.castAdd (X₂.arity + Y.arity) (Fin.castAdd Y.arity i))
      (fun i => Fin.natAdd (X₁.arity + Y.arity) (Fin.castAdd Y.arity i))
  let πY : Fin Y.arity → Fin ((X₁.arity + Y.arity) + (X₂.arity + Y.arity)) :=
    fun j => Fin.castAdd (X₂.arity + Y.arity) (Fin.natAdd X₁.arity j)
  let G : Set (Fin ((X₁.arity + Y.arity) + (X₂.arity + Y.arity)) → ℂ) :=
    ((fun w => w ∘ ι) ⁻¹' framedEquivGraph X₁.domain X₂.domain f.equiv) ∩
    ((fun w => w ∘ πY) ⁻¹' Y.domain) ∩
    ⋂ j : Fin Y.arity, {w : Fin ((X₁.arity + Y.arity) + (X₂.arity + Y.arity)) → ℂ |
      w (Fin.natAdd (X₁.arity + Y.arity) (Fin.natAdd X₂.arity j)) = w (πY j)}
  have hG_def : (Set.univ : Set ℂ).Definable Language.ring G :=
    ((f.graph_definable.preimage_comp ι).inter (Y.definable.preimage_comp πY)).inter
      (Set.definable_iInter_of_finite fun j =>
        (definableFun_proj (Fin.natAdd (X₁.arity + Y.arity) (Fin.natAdd X₂.arity j))).ofPred_eq
          (definableFun_proj (πY j)))
  have hG_inv : RationalInvariant
      (Fin.append (DiagonalConstructible.product X₁ Y).weights
        (DiagonalConstructible.product X₂ Y).weights) G := by
    dsimp only [DiagonalConstructible.product]
    intro η w
    simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    have hι : (rationalAction (Fin.append (Fin.append X₁.weights Y.weights)
          (Fin.append X₂.weights Y.weights)) η w) ∘ ι =
        rationalAction (Fin.append X₁.weights X₂.weights) η (w ∘ ι) := by
      ext k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [ι, rationalAction]
    have hπ : (rationalAction (Fin.append (Fin.append X₁.weights Y.weights)
          (Fin.append X₂.weights Y.weights)) η w) ∘ πY =
        rationalAction Y.weights η (w ∘ πY) := by
      ext j
      simp [πY, rationalAction]
    refine and_congr
      (and_congr (by rw [hι]; exact f.graph_invariant η _)
        (by rw [hπ]; exact Y.invariant η _))
      (forall_congr' fun j => ?_)
    simp only [πY, rationalAction, Fin.append_left, Fin.append_right]
    exact mul_right_inj' (Units.ne_zero _)
  have hContained : ∀ w ∈ G,
      (fun i => w (Fin.castAdd (X₂.arity + Y.arity) i)) ∈
        (DiagonalConstructible.product X₁ Y).domain ∧
      (fun j => w (Fin.natAdd (X₁.arity + Y.arity) j)) ∈
        (DiagonalConstructible.product X₂ Y).domain := by
    dsimp only [DiagonalConstructible.product]
    rintro w ⟨⟨⟨x, hx1, hx2⟩, hy⟩, heq⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at heq
    constructor
    · refine ⟨?_, hy⟩
      have h : (fun i => w (Fin.castAdd (X₂.arity + Y.arity) (Fin.castAdd Y.arity i))) = x.val := by
        ext i; simpa [ι] using congrFun hx1 i
      rw [h]; exact x.property
    · refine ⟨?_, ?_⟩
      · have h : (fun i => w (Fin.natAdd (X₁.arity + Y.arity) (Fin.castAdd Y.arity i))) =
            (f.equiv x).val := by
          ext i; simpa [ι] using congrFun hx2 i
        rw [h]; exact (f.equiv x).property
      · have h : (fun j => w (Fin.natAdd (X₁.arity + Y.arity) (Fin.natAdd X₂.arity j))) =
            w ∘ πY := funext heq
        rw [h]; exact hy
  refine diagonalIsoOfTupleGraph (DiagonalConstructible.product X₁ Y)
    (DiagonalConstructible.product X₂ Y) G hG_def hG_inv hContained (fun z => ?_) (fun z => ?_)
  · dsimp only [DiagonalConstructible.product] at z ⊢
    let zval : Fin (X₁.arity + Y.arity) → ℂ := z.val
    let x₁ : X₁.domain := ⟨fun i => zval (Fin.castAdd Y.arity i), z.property.1⟩
    let y : Fin Y.arity → ℂ := fun j => zval (Fin.natAdd X₁.arity j)
    let wval : Fin (X₂.arity + Y.arity) → ℂ := Fin.append (f.equiv x₁).val y
    have hwmem : wval ∈ tupleProductSet X₂.domain Y.domain := by
      refine ⟨?_, ?_⟩
      · simp [wval]
      · simpa [wval, y] using z.property.2
    refine ⟨⟨wval, hwmem⟩, ?_, ?_⟩
    · refine ⟨⟨⟨x₁, ?_, ?_⟩, ?_⟩, ?_⟩
      · ext i; simp [ι, x₁, zval]
      · ext i; simp [ι, wval]
      · have hy' : (Fin.append z.val wval ∘ πY) = fun j => zval (Fin.natAdd X₁.arity j) := by
          ext j; simp [πY, zval]
        change (Fin.append z.val wval ∘ πY) ∈ Y.domain
        rw [hy']
        exact z.property.2
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro j; simp [πY, wval, y, zval]
    · rintro w' ⟨⟨⟨x', hx1, hx2⟩, _⟩, heq⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at heq
      have hxx : x' = x₁ := by
        apply Subtype.ext
        ext i
        simpa [ι, x₁, zval] using (congrFun hx1 i).symm
      apply Subtype.ext
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · have hi : w'.val (Fin.castAdd Y.arity i) = (f.equiv x').val i := by
          simpa [ι] using congrFun hx2 i
        simpa [wval, hxx] using hi
      · have hj := heq j
        simpa [πY, wval, y, zval] using hj
  · dsimp only [DiagonalConstructible.product] at z ⊢
    let zval : Fin (X₂.arity + Y.arity) → ℂ := z.val
    let x₂ : X₂.domain := ⟨fun i => zval (Fin.castAdd Y.arity i), z.property.1⟩
    let y : Fin Y.arity → ℂ := fun j => zval (Fin.natAdd X₂.arity j)
    let wval : Fin (X₁.arity + Y.arity) → ℂ := Fin.append (f.equiv.symm x₂).val y
    have hwmem : wval ∈ tupleProductSet X₁.domain Y.domain := by
      refine ⟨?_, ?_⟩
      · simp [wval]
      · simpa [wval, y] using z.property.2
    refine ⟨⟨wval, hwmem⟩, ?_, ?_⟩
    · refine ⟨⟨⟨f.equiv.symm x₂, ?_, ?_⟩, ?_⟩, ?_⟩
      · ext i; simp [ι, wval]
      · ext i; simp [ι, x₂, zval]
      · have hy' : (Fin.append wval z.val ∘ πY) = fun j => zval (Fin.natAdd X₂.arity j) := by
          ext j; simp [πY, wval, y, zval]
        change (Fin.append wval z.val ∘ πY) ∈ Y.domain
        rw [hy']
        exact z.property.2
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro j; simp [πY, wval, y, zval]
    · rintro w' ⟨⟨⟨x', hx1, hx2⟩, _⟩, heq⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at heq
      have hfx : f.equiv x' = x₂ := by
        apply Subtype.ext
        ext i
        simpa [ι, x₂, zval] using (congrFun hx2 i).symm
      have hxx : x' = f.equiv.symm x₂ := by
        simpa using congrArg f.equiv.symm hfx
      apply Subtype.ext
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · have hi : w'.val (Fin.castAdd Y.arity i) = x'.val i := by
          simpa [ι] using congrFun hx1 i
        simpa [wval, hxx] using hi
      · have hj := (heq j).symm
        simpa [πY, wval, y, zval] using hj

private def productCongrRight (X : DCObject) {Y₁ Y₂ : DCObject}
    (f : DiagonalConstructible.Iso Y₁ Y₂) :
    DiagonalConstructible.Iso (DiagonalConstructible.product X Y₁)
      (DiagonalConstructible.product X Y₂) :=
  isoTrans (productCommIso X Y₁) (isoTrans (productCongrLeft f X) (productCommIso Y₂ X))

/-! ### Functoriality and structural properties of `rmObject` -/

private def rmIso (m : ℕ+) {X Y : DCObject} (f : DiagonalConstructible.Iso X Y) :
    DiagonalConstructible.Iso (rmObject m X) (rmObject m Y) := by
  let N : ℕ+ := level X * level Y
  let a : Fin X.arity → ℤ := fun i => levelWeight X i * (level Y : ℤ)
  let b : Fin Y.arity → ℤ := fun j => (level X : ℤ) * levelWeight Y j
  have ha : ∀ i, X.weights i = (a i : ℚ) / (N : ℕ) := fun i => by
    rw [weights_eq_levelWeight X i]
    have hY : ((level Y : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (level Y).ne_zero
    simp only [a, N, PNat.mul_coe, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_div_mul_right _ _ hY]
  have hb : ∀ j, Y.weights j = (b j : ℚ) / (N : ℕ) := fun j => by
    rw [weights_eq_levelWeight Y j]
    have hX : ((level X : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (level X).ne_zero
    simp only [b, N, PNat.mul_coe, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_div_mul_left _ _ hX]
  let G := framedEquivGraph X.domain Y.domain f.equiv
  have hGfin : FiniteInvariant N (Fin.append a b) G := by
    rw [← rationalInvariant_iff_finite N (Fin.append a b) G]
    have hab : (fun k => ((Fin.append a b k : ℤ) : ℚ) / (N : ℕ)) =
        Fin.append X.weights Y.weights := by
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [ha i]
      · simp [hb j]
    rw [hab]
    exact f.graph_invariant
  let Gm : Set (Fin ((X.arity + 1) + (Y.arity + 1)) → ℂ) :=
    {u | u (Fin.castAdd (Y.arity + 1) 0) = u (Fin.natAdd (X.arity + 1) 0) ∧
      u (Fin.castAdd (Y.arity + 1) 0) ^ (m : ℕ) = 1 ∧
      ∃ η : ℂ, η ^ ((m : ℕ) * (N : ℕ)) = 1 ∧
        η ^ (N : ℕ) = u (Fin.castAdd (Y.arity + 1) 0) ∧
        Fin.append (fun i => η ^ (-(a i)) * u (Fin.castAdd (Y.arity + 1) i.succ))
          (fun j => η ^ (-(b j)) * u (Fin.natAdd (X.arity + 1) j.succ)) ∈ G}
  have hGm_def : (Set.univ : Set ℂ).Definable Language.ring Gm := by
    let M : ℕ := (m : ℕ) * (N : ℕ)
    have hMpos : 0 < M := Nat.mul_pos m.pos N.pos
    let ra : Fin X.arity → ℕ := fun i => (-(a i) % (M : ℤ)).toNat
    let rb : Fin Y.arity → ℕ := fun j => (-(b j) % (M : ℤ)).toNat
    let F : (Fin ((X.arity + 1) + (Y.arity + 1)) ⊕ Unit → ℂ) → Fin (X.arity + Y.arity) → ℂ :=
      fun w => Fin.append
        (fun i => w (Sum.inr ()) ^ ra i * w (Sum.inl (Fin.castAdd (Y.arity + 1) i.succ)))
        (fun j => w (Sum.inr ()) ^ rb j * w (Sum.inl (Fin.natAdd (X.arity + 1) j.succ)))
    have hF : (Set.univ : Set ℂ).DefinableMap Language.ring F := fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [F] using definableFun_pow_mul_proj
          (Sum.inr ()) (Sum.inl (Fin.castAdd (Y.arity + 1) i.succ)) (ra i)
      · simpa [F] using definableFun_pow_mul_proj
          (Sum.inr ()) (Sum.inl (Fin.natAdd (X.arity + 1) j.succ)) (rb j)
    have h1 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin ((X.arity + 1) + (Y.arity + 1)) ⊕ Unit → ℂ |
          w (Sum.inl (Fin.castAdd (Y.arity + 1) 0)) = w (Sum.inl (Fin.natAdd (X.arity + 1) 0))} :=
      (definableFun_proj (Sum.inl (Fin.castAdd (Y.arity + 1) 0))).ofPred_eq
        (definableFun_proj (Sum.inl (Fin.natAdd (X.arity + 1) 0)))
    have h2 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin ((X.arity + 1) + (Y.arity + 1)) ⊕ Unit → ℂ |
          w (Sum.inl (Fin.castAdd (Y.arity + 1) 0)) ^ (m : ℕ) = 1} :=
      (definableFun_pow_proj (Sum.inl (Fin.castAdd (Y.arity + 1) 0)) (m : ℕ)).ofPred_eq_const
        (Set.mem_univ 1)
    have h3 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin ((X.arity + 1) + (Y.arity + 1)) ⊕ Unit → ℂ | w (Sum.inr ()) ^ M = 1} :=
      (definableFun_pow_proj (Sum.inr ()) M).ofPred_eq_const (Set.mem_univ 1)
    have h4 : (Set.univ : Set ℂ).Definable Language.ring
        {w : Fin ((X.arity + 1) + (Y.arity + 1)) ⊕ Unit → ℂ |
          w (Sum.inr ()) ^ (N : ℕ) = w (Sum.inl (Fin.castAdd (Y.arity + 1) 0))} :=
      (definableFun_pow_proj (Sum.inr ()) (N : ℕ)).ofPred_eq
        (definableFun_proj (Sum.inl (Fin.castAdd (Y.arity + 1) 0)))
    have h5 : (Set.univ : Set ℂ).Definable Language.ring (F ⁻¹' G) :=
      f.graph_definable.preimage_map hF
    have hS := (((h1.inter h2).inter h3).inter (h4.inter h5)).exists_of_finite
    convert hS using 1
    ext u
    constructor
    · rintro ⟨h0, hm0, η, hη1, hηN, hmem⟩
      refine ⟨fun _ => η, ⟨⟨h0, hm0⟩, hη1⟩, ⟨hηN, ?_⟩⟩
      change F (Sum.elim u fun _ => η) ∈ G
      have heq : F (Sum.elim u fun _ => η) =
          Fin.append (fun i => η ^ (-(a i)) * u (Fin.castAdd (Y.arity + 1) i.succ))
            (fun j => η ^ (-(b j)) * u (Fin.natAdd (X.arity + 1) j.succ)) := by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp only [F, Fin.append_left, Sum.elim_inr, Sum.elim_inl]
          congr 1
          exact (zpow_eq_pow_emod_of_pow_eq_one hMpos hη1 (-(a i))).symm
        · simp only [F, Fin.append_right, Sum.elim_inr, Sum.elim_inl]
          congr 1
          exact (zpow_eq_pow_emod_of_pow_eq_one hMpos hη1 (-(b j))).symm
      rwa [heq]
    · rintro ⟨v, ⟨⟨h0, hm0⟩, hη1⟩, ⟨hηN, hmem⟩⟩
      refine ⟨h0, hm0, v (), hη1, hηN, ?_⟩
      change F (Sum.elim u v) ∈ G at hmem
      have heq : Fin.append (fun i => v () ^ (-(a i)) * u (Fin.castAdd (Y.arity + 1) i.succ))
            (fun j => v () ^ (-(b j)) * u (Fin.natAdd (X.arity + 1) j.succ)) =
          F (Sum.elim u v) := by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp only [F, Fin.append_left, Sum.elim_inr, Sum.elim_inl]
          congr 1
          exact zpow_eq_pow_emod_of_pow_eq_one hMpos hη1 (-(a i))
        · simp only [F, Fin.append_right, Sum.elim_inr, Sum.elim_inl]
          congr 1
          exact zpow_eq_pow_emod_of_pow_eq_one hMpos hη1 (-(b j))
      rwa [heq]
  have hGm_inv : RationalInvariant (Fin.append (rmObject m X).weights (rmObject m Y).weights) Gm := by
    dsimp only [rmObject]
    let c : Fin ((X.arity + 1) + (Y.arity + 1)) → ℤ :=
      Fin.append (Fin.cons (N : ℤ) a) (Fin.cons (N : ℤ) b)
    have hwc : Fin.append (Fin.cons ((1 : ℚ) / (m : ℕ)) fun i => X.weights i / (m : ℕ))
          (Fin.cons ((1 : ℚ) / (m : ℕ)) fun j => Y.weights j / (m : ℕ)) =
        fun k => (c k : ℚ) / ((m * N : ℕ+) : ℕ) := by
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [c, Fin.append_left, Fin.cons_zero, PNat.mul_coe,
            Nat.cast_mul, Int.cast_natCast]
          have hN : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
          field_simp
        · simp only [c, Fin.append_left, Fin.cons_succ, PNat.mul_coe, Nat.cast_mul]
          rw [ha i', div_div, mul_comm ((N : ℕ) : ℚ) ((m : ℕ) : ℚ)]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [c, Fin.append_right, Fin.cons_zero, PNat.mul_coe,
            Nat.cast_mul, Int.cast_natCast]
          have hN : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
          field_simp
        · simp only [c, Fin.append_right, Fin.cons_succ, PNat.mul_coe, Nat.cast_mul]
          rw [hb j', div_div, mul_comm ((N : ℕ) : ℚ) ((m : ℕ) : ℚ)]
    rw [hwc, rationalInvariant_iff_finite (m * N) c Gm]
    refine finiteInvariant_of_closed fun ζ u hu => ?_
    have : NeZero ((m * N : ℕ+) : ℕ) := ⟨(m * N).ne_zero⟩
    have hζ1 : ((ζ.val : ℂˣ) : ℂ) ^ ((m : ℕ) * (N : ℕ)) = 1 := by
      have h := (mem_rootsOfUnity ((m * N : ℕ+) : ℕ) ζ.val).mp ζ.property
      have h' : (((ζ.val ^ ((m * N : ℕ+) : ℕ) : ℂˣ) : ℂ)) = 1 := by rw [h]; rfl
      simpa only [Units.val_pow_eq_pow_val, PNat.mul_coe] using h'
    have hζ0 : ((ζ.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    obtain ⟨h0, hm0, η, hη1, hηN, hmem⟩ := hu
    refine ⟨?_, ?_, ((ζ.val : ℂˣ) : ℂ) * η, ?_, ?_, ?_⟩
    · simp only [weightedAction, c, Fin.append_left, Fin.append_right, Fin.cons_zero]
      rw [h0]
    · simp only [weightedAction, c, Fin.append_left, Fin.cons_zero]
      rw [Units.val_zpow_eq_zpow_val, zpow_natCast, mul_pow, ← pow_mul, mul_comm (N : ℕ) (m : ℕ),
        hζ1, hm0, mul_one]
    · rw [mul_pow, hζ1, hη1, mul_one]
    · simp only [weightedAction, c, Fin.append_left, Fin.cons_zero]
      rw [mul_pow, hηN, Units.val_zpow_eq_zpow_val, zpow_natCast]
    · convert hmem using 1
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [weightedAction, c, Fin.append_left, Fin.cons_succ]
        rw [mul_zpow, Units.val_zpow_eq_zpow_val, mul_assoc,
          mul_left_comm (η ^ (-(a i))), ← mul_assoc (((ζ.val : ℂˣ) : ℂ) ^ (-(a i))),
          ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero, one_mul]
      · simp only [weightedAction, c, Fin.append_right, Fin.cons_succ]
        rw [mul_zpow, Units.val_zpow_eq_zpow_val, mul_assoc,
          mul_left_comm (η ^ (-(b j))), ← mul_assoc (((ζ.val : ℂˣ) : ℂ) ^ (-(b j))),
          ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero, one_mul]
  have hContained : ∀ u ∈ Gm,
      (fun i => u (Fin.castAdd (Y.arity + 1) i)) ∈ (rmObject m X).domain ∧
      (fun j => u (Fin.natAdd (X.arity + 1) j)) ∈ (rmObject m Y).domain := by
    rintro u ⟨h0, hm0, η, hη1, hηN, ⟨x₀, hx₀, hy₀⟩⟩
    have hxdom : (fun i => η ^ (-(a i)) * u (Fin.castAdd (Y.arity + 1) i.succ)) ∈ X.domain := by
      have heq : (fun i => η ^ (-(a i)) * u (Fin.castAdd (Y.arity + 1) i.succ)) = x₀.val := by
        simpa only [Fin.append_left] using hx₀
      rw [heq]; exact x₀.property
    have hydom : (fun j => η ^ (-(b j)) * u (Fin.natAdd (X.arity + 1) j.succ)) ∈ Y.domain := by
      have heq : (fun j => η ^ (-(b j)) * u (Fin.natAdd (X.arity + 1) j.succ)) = (f.equiv x₀).val := by
        simpa only [Fin.append_right] using hy₀
      rw [heq]; exact (f.equiv x₀).property
    constructor
    · change (fun i => u (Fin.castAdd (Y.arity + 1) i)) ∈ rmDomain m X
      rw [rmDomain_eq_of_level m X N a ha]
      exact ⟨hm0, η, hη1, hηN, hxdom⟩
    · change (fun j => u (Fin.natAdd (X.arity + 1) j)) ∈ rmDomain m Y
      rw [rmDomain_eq_of_level m Y N b hb]
      refine ⟨?_, η, hη1, ?_, hydom⟩
      · change u (Fin.natAdd (X.arity + 1) 0) ^ (m : ℕ) = 1
        rw [← h0]; exact hm0
      · change η ^ (N : ℕ) = u (Fin.natAdd (X.arity + 1) 0)
        rw [← h0]; exact hηN
  have hshift : ∀ (ε : ℂ) (hε : ε ^ (m : ℕ) = 1) (x : Fin X.arity → ℂ) (y : Fin Y.arity → ℂ)
      (η η' : ℂ), η ^ ((m : ℕ) * (N : ℕ)) = 1 → η ^ (N : ℕ) = ε →
      η' ^ ((m : ℕ) * (N : ℕ)) = 1 → η' ^ (N : ℕ) = ε →
      Fin.append (fun i => η' ^ (-(a i)) * x i) (fun j => η' ^ (-(b j)) * y j) ∈ G →
      Fin.append (fun i => η ^ (-(a i)) * x i) (fun j => η ^ (-(b j)) * y j) ∈ G := by
    intro ε hε x y η η' hη1 hηN hη'1 hη'N hmem
    have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    have hmN : (m : ℕ) * (N : ℕ) ≠ 0 := Nat.mul_ne_zero m.ne_zero N.ne_zero
    have hη0 : η ≠ 0 := pow_ne_zero_of_pow_eq_one hmN hη1
    have hη'0 : η' ≠ 0 := pow_ne_zero_of_pow_eq_one hmN hη'1
    have hε0 : ε ≠ 0 := pow_ne_zero_of_pow_eq_one m.ne_zero hε
    have hζ0 : η' / η ≠ 0 := div_ne_zero hη'0 hη0
    let ζ : rootsOfUnity (N : ℕ) ℂ :=
      ⟨Units.mk0 (η' / η) hζ0, (mem_rootsOfUnity (N : ℕ) _).mpr (by
        apply Units.ext
        simp [div_pow, hη'N, hηN, hε0])⟩
    have hact : weightedAction (Fin.append a b) ζ.val
        (Fin.append (fun i => η' ^ (-(a i)) * x i) (fun j => η' ^ (-(b j)) * y j)) =
        Fin.append (fun i => η ^ (-(a i)) * x i) (fun j => η ^ (-(b j)) * y j) := by
      rw [weightedAction_append]
      congr 1
      · ext i
        change ((Units.mk0 (η' / η) hζ0 ^ a i : ℂˣ) : ℂ) * (η' ^ (-(a i)) * x i) = _
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← mul_assoc,
          div_zpow_mul_neg_zpow hη'0 (a i)]
      · ext j
        change ((Units.mk0 (η' / η) hζ0 ^ b j : ℂˣ) : ℂ) * (η' ^ (-(b j)) * y j) = _
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← mul_assoc,
          div_zpow_mul_neg_zpow hη'0 (b j)]
    rw [← hact]
    exact (hGfin ζ _).mpr hmem
  refine diagonalIsoOfTupleGraph (rmObject m X) (rmObject m Y) Gm hGm_def hGm_inv hContained
    (fun x => ?_) (fun y => ?_)
  · dsimp only [rmObject] at x ⊢
    let xval : Fin (X.arity + 1) → ℂ := x.val
    have hx : xval ∈ rmDomain m X := x.property
    rw [rmDomain_eq_of_level m X N a ha] at hx
    obtain ⟨hx0, η, hη1, hηN, hxdom⟩ := hx
    have hη0 : η ≠ 0 := pow_ne_zero_of_pow_eq_one (Nat.mul_ne_zero m.ne_zero N.ne_zero) hη1
    let x₀ : X.domain := ⟨fun i => η ^ (-(a i)) * xval i.succ, hxdom⟩
    let y₀ : Y.domain := f.equiv x₀
    let yval : Fin (Y.arity + 1) → ℂ := Fin.cons (xval 0) (fun j => η ^ (b j) * y₀.val j)
    have hymem : yval ∈ rmDomain m Y := by
      rw [rmDomain_eq_of_level m Y N b hb]
      refine ⟨hx0, η, hη1, hηN, ?_⟩
      convert y₀.property using 1
      ext j
      simp only [yval, Fin.cons_succ, ← mul_assoc, ← zpow_add₀ hη0, neg_add_cancel, zpow_zero,
        one_mul]
    refine ⟨⟨yval, hymem⟩, ?_, ?_⟩
    · refine ⟨by simp [yval, xval], by simpa [xval] using hx0, η, hη1,
          by simpa [xval] using hηN, ?_⟩
      have heq : Fin.append (fun i => η ^ (-(a i)) * Fin.append xval yval
            (Fin.castAdd (Y.arity + 1) i.succ))
          (fun j => η ^ (-(b j)) * Fin.append xval yval (Fin.natAdd (X.arity + 1) j.succ)) =
          Fin.append x₀.val y₀.val := by
        congr 1
        · ext i; simp [x₀]
        · ext j
          simp only [Fin.append_right, yval, Fin.cons_succ, ← mul_assoc, ← zpow_add₀ hη0,
            neg_add_cancel, zpow_zero, one_mul]
      change Fin.append (fun i => η ^ (-(a i)) * Fin.append xval yval
            (Fin.castAdd (Y.arity + 1) i.succ))
          (fun j => η ^ (-(b j)) * Fin.append xval yval (Fin.natAdd (X.arity + 1) j.succ)) ∈ G
      rw [heq]
      exact (framedEquivGraph_append_mem X.domain Y.domain f.equiv x₀ y₀).mpr rfl
    · rintro y' ⟨h0, _, η', hη'1, hη'N, hmem'⟩
      let y'val : Fin (Y.arity + 1) → ℂ := y'.val
      have h0' : xval 0 = y'val 0 := by simpa [xval, y'val] using h0
      have hη'N' : η' ^ (N : ℕ) = xval 0 := by simpa [xval] using hη'N
      have hmem'' : Fin.append (fun i => η' ^ (-(a i)) * xval i.succ)
          (fun j => η' ^ (-(b j)) * y'val j.succ) ∈ G := by
        simpa [xval, y'val] using hmem'
      have hmem := hshift (xval 0) hx0 (fun i => xval i.succ) (fun j => y'val j.succ)
        η η' hη1 hηN hη'1 hη'N' hmem''
      obtain ⟨u, hu1, hu2⟩ := hmem
      have hux : u = x₀ := Subtype.ext (by simpa only [Fin.append_left] using hu1.symm)
      have huy : (fun j => η ^ (-(b j)) * y'val j.succ) = y₀.val := by
        have h : (fun j => η ^ (-(b j)) * y'val j.succ) = (f.equiv u).val := by
          simpa only [Fin.append_right] using hu2
        rw [h, hux]
      apply Subtype.ext
      ext k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact h0'.symm
      · have hj := congrFun huy j
        calc
          y'val j.succ = η ^ (b j) * (η ^ (-(b j)) * y'val j.succ) := by
            rw [← mul_assoc, ← zpow_add₀ hη0, add_neg_cancel, zpow_zero, one_mul]
          _ = yval j.succ := by rw [hj]; rfl
  · dsimp only [rmObject] at y ⊢
    let yval : Fin (Y.arity + 1) → ℂ := y.val
    have hy : yval ∈ rmDomain m Y := y.property
    rw [rmDomain_eq_of_level m Y N b hb] at hy
    obtain ⟨hy0, η, hη1, hηN, hydom⟩ := hy
    have hη0 : η ≠ 0 := pow_ne_zero_of_pow_eq_one (Nat.mul_ne_zero m.ne_zero N.ne_zero) hη1
    let y₀ : Y.domain := ⟨fun j => η ^ (-(b j)) * yval j.succ, hydom⟩
    let x₀ : X.domain := f.equiv.symm y₀
    let xval : Fin (X.arity + 1) → ℂ := Fin.cons (yval 0) (fun i => η ^ (a i) * x₀.val i)
    have hxmem : xval ∈ rmDomain m X := by
      rw [rmDomain_eq_of_level m X N a ha]
      refine ⟨hy0, η, hη1, hηN, ?_⟩
      convert x₀.property using 1
      ext i
      simp only [xval, Fin.cons_succ, ← mul_assoc, ← zpow_add₀ hη0, neg_add_cancel, zpow_zero,
        one_mul]
    refine ⟨⟨xval, hxmem⟩, ?_, ?_⟩
    · refine ⟨by simp [xval, yval], by simpa [xval] using hy0, η, hη1,
          by simpa [xval] using hηN, ?_⟩
      have heq : Fin.append (fun i => η ^ (-(a i)) * Fin.append xval yval
            (Fin.castAdd (Y.arity + 1) i.succ))
          (fun j => η ^ (-(b j)) * Fin.append xval yval (Fin.natAdd (X.arity + 1) j.succ)) =
          Fin.append x₀.val y₀.val := by
        congr 1
        · ext i
          simp only [Fin.append_left, xval, Fin.cons_succ, ← mul_assoc, ← zpow_add₀ hη0,
            neg_add_cancel, zpow_zero, one_mul]
        · ext j; simp [y₀]
      change Fin.append (fun i => η ^ (-(a i)) * Fin.append xval yval
            (Fin.castAdd (Y.arity + 1) i.succ))
          (fun j => η ^ (-(b j)) * Fin.append xval yval (Fin.natAdd (X.arity + 1) j.succ)) ∈ G
      rw [heq]
      exact (framedEquivGraph_append_mem X.domain Y.domain f.equiv x₀ y₀).mpr
        (f.equiv.apply_symm_apply y₀)
    · rintro x' ⟨h0, _, η', hη'1, hη'N, hmem'⟩
      let x'val : Fin (X.arity + 1) → ℂ := x'.val
      have h0' : x'val 0 = yval 0 := by simpa [x'val, yval] using h0
      have hη'N' : η' ^ (N : ℕ) = yval 0 := by
        have h : η' ^ (N : ℕ) = x'val 0 := by simpa [x'val] using hη'N
        exact h.trans h0'
      have hmem'' : Fin.append (fun i => η' ^ (-(a i)) * x'val i.succ)
          (fun j => η' ^ (-(b j)) * yval j.succ) ∈ G := by
        simpa [x'val, yval] using hmem'
      have hmem := hshift (yval 0) hy0 (fun i => x'val i.succ) (fun j => yval j.succ)
        η η' hη1 hηN hη'1 hη'N' hmem''
      obtain ⟨u, hu1, hu2⟩ := hmem
      have huy : f.equiv u = y₀ := Subtype.ext (by simpa only [Fin.append_right] using hu2.symm)
      have hux : u = x₀ := by
        have := congrArg f.equiv.symm huy
        simpa [x₀] using this
      have hxeq : (fun i => η ^ (-(a i)) * x'val i.succ) = x₀.val := by
        have h : (fun i => η ^ (-(a i)) * x'val i.succ) = u.val := by
          simpa only [Fin.append_left] using hu1
        rw [h, hux]
      apply Subtype.ext
      ext k
      refine Fin.cases ?_ (fun i => ?_) k
      · exact h0'
      · have hi := congrFun hxeq i
        calc
          x'val i.succ = η ^ (a i) * (η ^ (-(a i)) * x'val i.succ) := by
            rw [← mul_assoc, ← zpow_add₀ hη0, add_neg_cancel, zpow_zero, one_mul]
          _ = xval i.succ := by rw [hi]; rfl

private theorem rmDomain_empty (m : ℕ+) (X : DCObject) (hX : X.domain = ∅) :
    rmDomain m X = ∅ := by
  ext x
  simp only [rmDomain, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, _, hmem⟩
  rw [hX] at hmem
  exact hmem

private theorem objectClass_rmObject_scissor (m : ℕ+) (X : DCObject)
    (D : Set (Fin X.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.weights D) :
    DiagonalConstructible.objectClass (rmObject m X) =
      DiagonalConstructible.objectClass (rmObject m (DiagonalConstructible.cut X D hD hiD)) +
      DiagonalConstructible.objectClass (rmObject m (DiagonalConstructible.outside X D hD hiD)) := by
  let DObj : DCObject := DiagonalConstructible.ofSet X.weights D hD hiD
  have hsc := DiagonalConstructible.objectClass_scissor (rmObject m X) (rmDomain m DObj)
    (rmObject m DObj).definable (rmObject m DObj).invariant
  have hcut : (DiagonalConstructible.cut (rmObject m X) (rmDomain m DObj)
      (rmObject m DObj).definable (rmObject m DObj).invariant).domain =
      (rmObject m (DiagonalConstructible.cut X D hD hiD)).domain := by
    dsimp only [DiagonalConstructible.cut, rmObject]
    ext x
    change (x ∈ rmDomain m X ∧ x ∈ rmDomain m DObj) ↔
      x ∈ rmDomain m (DiagonalConstructible.cut X D hD hiD)
    by_cases hx0 : x 0 ^ (m : ℕ) = 1
    · obtain ⟨η, hη⟩ := exists_pow_eq_of_root (N := m) (k := level X) hx0
      have hx1 := rmDomain_iff_of_root m X (level X) (levelWeight X)
        (weights_eq_levelWeight X) x hx0 η hη
      have hx2 := rmDomain_iff_of_root m DObj (level X) (levelWeight X)
        (weights_eq_levelWeight X) x hx0 η hη
      have hx3 := rmDomain_iff_of_root m (DiagonalConstructible.cut X D hD hiD) (level X)
        (levelWeight X) (weights_eq_levelWeight X) x hx0 η hη
      exact (and_congr hx1 hx2).trans hx3.symm
    · constructor
      · rintro ⟨⟨h, _⟩, _⟩; exact (hx0 h).elim
      · rintro ⟨h, _⟩; exact (hx0 h).elim
  have hout : (DiagonalConstructible.outside (rmObject m X) (rmDomain m DObj)
      (rmObject m DObj).definable (rmObject m DObj).invariant).domain =
      (rmObject m (DiagonalConstructible.outside X D hD hiD)).domain := by
    dsimp only [DiagonalConstructible.outside, rmObject]
    ext x
    change (x ∈ rmDomain m X ∧ x ∉ rmDomain m DObj) ↔
      x ∈ rmDomain m (DiagonalConstructible.outside X D hD hiD)
    by_cases hx0 : x 0 ^ (m : ℕ) = 1
    · obtain ⟨η, hη⟩ := exists_pow_eq_of_root (N := m) (k := level X) hx0
      have hx1 := rmDomain_iff_of_root m X (level X) (levelWeight X)
        (weights_eq_levelWeight X) x hx0 η hη
      have hx2 := rmDomain_iff_of_root m DObj (level X) (levelWeight X)
        (weights_eq_levelWeight X) x hx0 η hη
      have hx3 := rmDomain_iff_of_root m (DiagonalConstructible.outside X D hD hiD) (level X)
        (levelWeight X) (weights_eq_levelWeight X) x hx0 η hη
      exact (and_congr hx1 (not_congr hx2)).trans hx3.symm
    · constructor
      · rintro ⟨⟨h, _⟩, _⟩; exact (hx0 h).elim
      · rintro ⟨h, _⟩; exact (hx0 h).elim
  have h1 : DiagonalConstructible.objectClass (DiagonalConstructible.cut (rmObject m X)
      (rmDomain m DObj) (rmObject m DObj).definable (rmObject m DObj).invariant) =
      DiagonalConstructible.objectClass (rmObject m (DiagonalConstructible.cut X D hD hiD)) :=
    DiagonalConstructible.setClass_congr (rmObject m X).weights _ _ _ _ _ _ hcut
  have h2 : DiagonalConstructible.objectClass (DiagonalConstructible.outside (rmObject m X)
      (rmDomain m DObj) (rmObject m DObj).definable (rmObject m DObj).invariant) =
      DiagonalConstructible.objectClass (rmObject m (DiagonalConstructible.outside X D hD hiD)) :=
    DiagonalConstructible.setClass_congr (rmObject m X).weights _ _ _ _ _ _ hout
  exact hsc.trans (congrArg₂ (· + ·) h1 h2)

private def rmProductCoordEquiv (p q : ℕ) : Fin ((p + 1) + q) ≃ Fin ((p + q) + 1) where
  toFun := Fin.addCases
    (Fin.cases 0 (fun i => (Fin.castAdd q i).succ))
    (fun j => (Fin.natAdd p j).succ)
  invFun := Fin.cases (Fin.castAdd q 0)
    (Fin.addCases (fun i => Fin.castAdd q i.succ) (fun j => Fin.natAdd (p + 1) j))
  left_inv k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · refine Fin.cases ?_ (fun i' => ?_) i <;> simp
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k' <;> simp

private theorem rmProductCoordEquiv_castAdd_zero (p q : ℕ) :
    rmProductCoordEquiv p q (Fin.castAdd q 0) = 0 := by
  simp [rmProductCoordEquiv]

private theorem rmProductCoordEquiv_castAdd_succ (p q : ℕ) (i : Fin p) :
    rmProductCoordEquiv p q (Fin.castAdd q i.succ) = (Fin.castAdd q i).succ := by
  simp [rmProductCoordEquiv]

private theorem rmProductCoordEquiv_natAdd (p q : ℕ) (j : Fin q) :
    rmProductCoordEquiv p q (Fin.natAdd (p + 1) j) = (Fin.natAdd p j).succ := by
  simp [rmProductCoordEquiv]

private def rmProductAffineIso (m : ℕ+) (X : DCObject) {n : ℕ} (q : Fin n → ℚ) :
    DiagonalConstructible.Iso
      (rmObject m (DiagonalConstructible.product X (DiagonalConstructible.affineSpace q)))
      (DiagonalConstructible.product (rmObject m X)
        (DiagonalConstructible.affineSpace (fun j => q j / (m : ℕ)))) := by
  let P := DiagonalConstructible.product X (DiagonalConstructible.affineSpace q)
  let σ := rmProductCoordEquiv X.arity n
  refine isoOfCoordEquiv (rmObject m P)
    (DiagonalConstructible.product (rmObject m X)
      (DiagonalConstructible.affineSpace (fun j => q j / (m : ℕ))))
    σ (fun k => ?_) (fun x => ?_)
  · dsimp only [DiagonalConstructible.product, DiagonalConstructible.affineSpace,
      DiagonalConstructible.ofSet, rmObject, P] at k ⊢
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · refine Fin.cases ?_ (fun i' => ?_) i <;> simp [σ, rmProductCoordEquiv]
    · simp [σ, rmProductCoordEquiv]
  · dsimp only [DiagonalConstructible.product, DiagonalConstructible.affineSpace,
      DiagonalConstructible.ofSet, rmObject] at x ⊢
    let N := level P
    let c := levelWeight P
    let a : Fin X.arity → ℤ := fun i => c (Fin.castAdd n i)
    have ha : ∀ i, X.weights i = (a i : ℚ) / (N : ℕ) := fun i => by
      have hc := weights_eq_levelWeight P (Fin.castAdd n i)
      simpa only [P, DiagonalConstructible.product, DiagonalConstructible.affineSpace,
        DiagonalConstructible.ofSet, Fin.append_left, a, N, c] using hc
    change (x ∘ σ) ∈ tupleProductSet (rmDomain m X) Set.univ ↔ x ∈ rmDomain m P
    simp only [tupleProductSet, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    rw [rmDomain_eq_of_level m X N a ha]
    change ((x (σ (Fin.castAdd n 0))) ^ (m : ℕ) = 1 ∧ ∃ η : ℂ, η ^ ((m : ℕ) * (N : ℕ)) = 1 ∧
        η ^ (N : ℕ) = x (σ (Fin.castAdd n 0)) ∧
        (fun i => η ^ (-(a i)) * x (σ (Fin.castAdd n i.succ))) ∈ X.domain) ↔
      (x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ, η ^ ((m : ℕ) * (N : ℕ)) = 1 ∧
        η ^ (N : ℕ) = x 0 ∧
        (fun k => η ^ (-(c k)) * x k.succ) ∈ tupleProductSet X.domain Set.univ)
    simp only [σ, rmProductCoordEquiv_castAdd_zero, rmProductCoordEquiv_castAdd_succ,
      tupleProductSet, Set.mem_univ, and_true, a]
    rfl

private def rmProductTrivialIso (m : ℕ+) (X Y : DCObject) (hY : ∀ i, Y.weights i = 0) :
    DiagonalConstructible.Iso
      (rmObject m (DiagonalConstructible.product X Y))
      (DiagonalConstructible.product (rmObject m X) Y) := by
  let P := DiagonalConstructible.product X Y
  let σ := rmProductCoordEquiv X.arity Y.arity
  refine isoOfCoordEquiv (rmObject m P)
    (DiagonalConstructible.product (rmObject m X) Y)
    σ (fun k => ?_) (fun x => ?_)
  · dsimp only [DiagonalConstructible.product, rmObject, P] at k ⊢
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · refine Fin.cases ?_ (fun i' => ?_) i <;> simp [σ, rmProductCoordEquiv]
    · simp [σ, rmProductCoordEquiv, hY j]
  · dsimp only [DiagonalConstructible.product, rmObject] at x ⊢
    let a : Fin (X.arity + Y.arity) → ℤ := Fin.append (levelWeight X) (fun _ => 0)
    have ha : ∀ k, P.weights k = (a k : ℚ) / (level X : ℕ) := fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [P, DiagonalConstructible.product, a, weights_eq_levelWeight X i]
      · simp [P, DiagonalConstructible.product, a, hY j]
    change (x ∘ σ) ∈ tupleProductSet (rmDomain m X) Y.domain ↔ x ∈ rmDomain m P
    rw [rmDomain_eq_of_level m P (level X) a ha]
    change ((x (σ (Fin.castAdd Y.arity 0)) ^ (m : ℕ) = 1 ∧
        ∃ η : ℂ, η ^ ((m : ℕ) * (level X : ℕ)) = 1 ∧
          η ^ (level X : ℕ) = x (σ (Fin.castAdd Y.arity 0)) ∧
          (fun i => η ^ (-(levelWeight X i)) * x (σ (Fin.castAdd Y.arity i.succ))) ∈ X.domain) ∧
        (fun j => x (σ (Fin.natAdd (X.arity + 1) j))) ∈ Y.domain) ↔
      (x 0 ^ (m : ℕ) = 1 ∧ ∃ η : ℂ, η ^ ((m : ℕ) * (level X : ℕ)) = 1 ∧
        η ^ (level X : ℕ) = x 0 ∧
        ((fun i => η ^ (-(a (Fin.castAdd Y.arity i))) * x (Fin.castAdd Y.arity i).succ) ∈ X.domain ∧
         (fun j => η ^ (-(a (Fin.natAdd X.arity j))) * x (Fin.natAdd X.arity j).succ) ∈ Y.domain))
    simp only [σ, rmProductCoordEquiv_castAdd_zero, rmProductCoordEquiv_castAdd_succ,
      rmProductCoordEquiv_natAdd, a, Fin.append_left, Fin.append_right, neg_zero, zpow_zero,
      one_mul]
    constructor
    · rintro ⟨⟨hx0, η, hη1, hηN, hxdom⟩, hydom⟩
      exact ⟨hx0, η, hη1, hηN, hxdom, hydom⟩
    · rintro ⟨hx0, η, hη1, hηN, hxdom, hydom⟩
      exact ⟨⟨hx0, η, hη1, hηN, hxdom⟩, hydom⟩

private def rmUnitIso (m : ℕ+) :
    DiagonalConstructible.Iso (rmObject m DiagonalConstructible.unit) (muObject m) :=
  isoOfCoordEquiv (rmObject m DiagonalConstructible.unit) (muObject m) (Equiv.refl _)
    (fun j => by fin_cases j; rfl)
    (fun x => by
      dsimp only [rmObject, muObject, DiagonalConstructible.unit] at x ⊢
      change x 0 ^ (m : ℕ) = 1 ↔ x ∈ rmDomain m DiagonalConstructible.unit
      constructor
      · intro hx0
        have hlev : (level DiagonalConstructible.unit : ℕ) = 1 := by
          simp [level, DiagonalConstructible.unit]
        refine ⟨hx0, x 0, ?_, ?_, trivial⟩
        · simpa [hlev] using hx0
        · rw [hlev, pow_one]
          rfl
      · exact fun h => h.1)

private def muObjectOneIso :
    DiagonalConstructible.Iso (muObject 1) DiagonalConstructible.unit := by
  let pt : (muObject 1).domain := ⟨fun _ => 1, show (1 : ℂ) ^ 1 = 1 by simp⟩
  let e : (muObject 1).domain ≃ DiagonalConstructible.unit.domain :=
    { toFun := fun _ => ⟨Fin.elim0, trivial⟩
      invFun := fun _ => pt
      left_inv := fun x => by
        apply Subtype.ext
        ext i
        fin_cases i
        simpa [pt, muObject] using x.property.symm
      right_inv := fun y => Subtype.ext (by ext i; exact i.elim0) }
  have hgraph : framedEquivGraph (muObject 1).domain DiagonalConstructible.unit.domain e =
      {z : Fin (1 + 0) → ℂ | z 0 = 1} := by
    dsimp only [muObject, DiagonalConstructible.unit]
    ext z
    simp only [framedEquivGraph, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, _⟩
      have h0 : z 0 = x.val 0 := congrFun hx 0
      simpa [muObject] using h0.trans (by simpa [muObject] using x.property)
    · intro hz
      refine ⟨pt, ?_, ?_⟩
      · ext i; fin_cases i; exact hz
      · ext i; exact i.elim0
  refine
    { equiv := e
      graph_definable := by
        rw [hgraph]
        exact (definableFun_proj (0 : Fin (1 + 0))).ofPred_eq_const (Set.mem_univ 1)
      graph_invariant := by
        rw [hgraph]
        dsimp only [muObject, DiagonalConstructible.unit]
        intro η z
        change (compatibleRootCharacter η (Multiplicative.ofAdd
            (Fin.append (fun _ : Fin 1 => (1 : ℚ) / (1 : ℕ)) Fin.elim0 0)) : ℂ) *
            z 0 = 1 ↔ z 0 = 1
        have hw0 : Fin.append (fun _ : Fin 1 => (1 : ℚ) / (1 : ℕ)) Fin.elim0 0 = ((1 : ℤ) : ℚ) := by
          change (1 : ℚ) / (1 : ℕ) = 1
          simp
        rw [hw0, compatibleRootCharacter_int η 1]
        simp }

/-! ### Additive generation and the operator `Rm` -/

private def dcPresentation :
    DiamondIntegral.Section4.ObjectClassAdditiveGeneration.Presentation
      DCObject DiagonalConstructible.Ring where
  objectClass := DiagonalConstructible.objectClass
  unit := DiagonalConstructible.unit
  class_unit := DiagonalConstructible.objectClass_unit
  product := DiagonalConstructible.product
  class_product := DiagonalConstructible.objectClass_product
  free := Ideal.Quotient.mk DiagonalConstructible.relationIdeal
  free_of _ := rfl
  surjective := Ideal.Quotient.mk_surjective

private theorem dcClass_unit : dcClass DiagonalConstructible.unit = 1 := by
  change Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing
    (DiagonalConstructible.objectClass DiagonalConstructible.unit)) = 1
  rw [DiagonalConstructible.objectClass_unit, map_one, map_one]

private theorem dcClass_product (X Y : DCObject) :
    dcClass (DiagonalConstructible.product X Y) = dcClass X * dcClass Y := by
  change Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing
    (DiagonalConstructible.objectClass (DiagonalConstructible.product X Y))) = _
  rw [DiagonalConstructible.objectClass_product, map_mul, map_mul]
  rfl

private def modPresentation :
    DiamondIntegral.Section4.ObjectClassAdditiveGeneration.Presentation
      DCObject EquivariantVariety.ModifiedRing where
  objectClass := dcClass
  unit := DiagonalConstructible.unit
  class_unit := dcClass_unit
  product := DiagonalConstructible.product
  class_product := dcClass_product
  free := DiagonalConstructible.geometricLinearActionComparison.toRingHom.comp
    ((Ideal.Quotient.mk DiagonalConstructible.linearActionIdeal).comp
      (Ideal.Quotient.mk DiagonalConstructible.relationIdeal))
  free_of _ := rfl
  surjective := DiagonalConstructible.geometricLinearActionComparison.surjective.comp
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)

/-- The classes of diagonal constructible objects generate `K^μ̂ Var_ℂ` additively. -/
theorem dcClass_closure :
    AddSubgroup.closure (Set.range dcClass) = (⊤ : AddSubgroup EquivariantVariety.ModifiedRing) :=
  eq_top_iff.mpr fun x _ =>
    DiamondIntegral.Section4.ObjectClassAdditiveGeneration.mem_span modPresentation x

private def listProduct : List DCObject → DCObject
  | [] => DiagonalConstructible.unit
  | X :: xs => DiagonalConstructible.product X (listProduct xs)

private theorem listProduct_perm_iso {l₁ l₂ : List DCObject} (h : l₁.Perm l₂) :
    Nonempty (DiagonalConstructible.Iso (listProduct l₁) (listProduct l₂)) := by
  induction h with
  | nil => exact ⟨isoRefl _⟩
  | cons X _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨productCongrRight X f⟩
  | swap X Y l =>
    exact ⟨productSwapLeftIso X Y (listProduct l)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨f₁⟩ := ih₁
    obtain ⟨f₂⟩ := ih₂
    exact ⟨isoTrans f₁ f₂⟩

private def rmMultiset (m : ℕ+) : Multiset DCObject → DiagonalConstructible.Ring :=
  Quot.lift (fun l => DiagonalConstructible.objectClass (rmObject m (listProduct l)))
    (fun _ _ h => by
      obtain ⟨f⟩ := listProduct_perm_iso h
      exact DiagonalConstructible.objectClass_iso (rmIso m f))

private def zsmulHom {A : Type*} [AddCommGroup A] (a : A) : ℤ →+ A where
  toFun c := c • a
  map_zero' := zero_zsmul a
  map_add' c d := add_zsmul a c d

private def monomial (s : Multiset DCObject) : FreeCommRing DCObject :=
  MonoidAlgebra.single (Multiplicative.ofAdd s) (1 : ℤ)

private theorem monomial_mul (s t : Multiset DCObject) :
    monomial s * monomial t = monomial (s + t) := by
  change MonoidAlgebra.single (Multiplicative.ofAdd s) (1 : ℤ) *
      MonoidAlgebra.single (Multiplicative.ofAdd t) (1 : ℤ) =
    MonoidAlgebra.single (Multiplicative.ofAdd (s + t)) (1 : ℤ)
  rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]

private def rmFree (m : ℕ+) : FreeCommRing DCObject →+ DiagonalConstructible.Ring :=
  (Finsupp.liftAddHom fun s : Multiplicative (Multiset DCObject) =>
    zsmulHom (rmMultiset m s.toAdd)).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem rmFree_single (m : ℕ+) (s : Multiset DCObject) (c : ℤ) :
    rmFree m (MonoidAlgebra.single (Multiplicative.ofAdd s) c) = c • rmMultiset m s := by
  change Finsupp.liftAddHom (fun t : Multiplicative (Multiset DCObject) =>
      zsmulHom (rmMultiset m t.toAdd)) (Finsupp.single (Multiplicative.ofAdd s) c) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

private theorem rmFree_monomial (m : ℕ+) (s : Multiset DCObject) :
    rmFree m (monomial s) = rmMultiset m s := by
  simpa [monomial] using rmFree_single m s 1

private theorem rmFree_of (m : ℕ+) (X : DCObject) :
    rmFree m (FreeCommRing.of X) = DiagonalConstructible.objectClass (rmObject m X) := by
  change rmFree m (monomial ({X} : Multiset DCObject)) = _
  rw [rmFree_monomial]
  change DiagonalConstructible.objectClass
      (rmObject m (DiagonalConstructible.product X DiagonalConstructible.unit)) = _
  exact DiagonalConstructible.objectClass_iso (rmIso m (productUnitRightIso X))

private theorem freeCommRing_induction_monomial
    {motive : FreeCommRing DCObject → Prop} (a : FreeCommRing DCObject)
    (h_zero : motive 0)
    (h_mon : ∀ s : Multiset DCObject, motive (monomial s))
    (h_add : ∀ f g, motive f → motive g → motive (f + g))
    (h_smul : ∀ (c : ℤ) (f : FreeCommRing DCObject), motive f → motive (c • f)) :
    motive a := by
  have h : motive (MonoidAlgebra.ofCoeff a.coeff) := by
    refine Finsupp.induction_linear (motive := fun x => motive (MonoidAlgebra.ofCoeff x)) a.coeff
      ?_ (fun x y hx hy => h_add _ _ hx hy) (fun g c => ?_)
    · exact h_zero
    · change motive (MonoidAlgebra.single g c)
      have heq : (MonoidAlgebra.single g c : FreeCommRing DCObject) = c • monomial g.toAdd := by
        change MonoidAlgebra.single g c =
          c • MonoidAlgebra.single (Multiplicative.ofAdd g.toAdd) (1 : ℤ)
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, ofAdd_toAdd]
      rw [heq]
      exact h_smul c (monomial g.toAdd) (h_mon g.toAdd)
  exact h

private theorem rmFree_mul_relation (m : ℕ+) (s : Multiset DCObject)
    {r : FreeCommRing DCObject} (hr : DiagonalConstructible.Relation r) :
    rmFree m (monomial s * r) = 0 := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  let s : Multiset DCObject := ⟦l⟧
  let P : DCObject := listProduct l
  have hmul_of (X : DCObject) :
      rmFree m (monomial s * DiagonalConstructible.symbol X) =
      DiagonalConstructible.objectClass (rmObject m (DiagonalConstructible.product X P)) := by
    change rmFree m (monomial s * monomial ({X} : Multiset DCObject)) = _
    rw [monomial_mul, rmFree_monomial, add_comm s {X}]
    rfl
  cases hr with
  | unit =>
    change rmFree m (monomial s * (DiagonalConstructible.symbol DiagonalConstructible.unit - 1)) = 0
    rw [mul_sub, map_sub, hmul_of DiagonalConstructible.unit, mul_one, rmFree_monomial]
    exact sub_eq_zero.mpr (DiagonalConstructible.objectClass_iso (rmIso m (productUnitLeftIso P)))
  | product X Y =>
    change rmFree m (monomial s * (DiagonalConstructible.symbol (DiagonalConstructible.product X Y) -
        DiagonalConstructible.symbol X * DiagonalConstructible.symbol Y)) = 0
    rw [mul_sub, map_sub, hmul_of (DiagonalConstructible.product X Y)]
    have hrhs : rmFree m (monomial s *
        (DiagonalConstructible.symbol X * DiagonalConstructible.symbol Y)) =
        DiagonalConstructible.objectClass
          (rmObject m (DiagonalConstructible.product X (DiagonalConstructible.product Y P))) := by
      change rmFree m (monomial s *
          (monomial ({X} : Multiset DCObject) * monomial ({Y} : Multiset DCObject))) = _
      rw [monomial_mul, monomial_mul, rmFree_monomial, add_comm s ({X} + {Y}), add_assoc]
      rfl
    rw [hrhs]
    exact sub_eq_zero.mpr (DiagonalConstructible.objectClass_iso (rmIso m (productAssocIso X Y P)))
  | iso X Y f =>
    change rmFree m (monomial s * (DiagonalConstructible.symbol X - DiagonalConstructible.symbol Y)) = 0
    rw [mul_sub, map_sub, hmul_of X, hmul_of Y]
    exact sub_eq_zero.mpr (DiagonalConstructible.objectClass_iso (rmIso m (productCongrLeft f P)))
  | empty X hX =>
    change rmFree m (monomial s * DiagonalConstructible.symbol X) = 0
    rw [hmul_of X]
    apply DiagonalConstructible.objectClass_empty
    apply rmDomain_empty
    dsimp only [DiagonalConstructible.product]
    ext z
    exact ⟨fun ⟨hz, _⟩ => by rw [hX] at hz; exact hz, False.elim⟩
  | scissor X D hD hiD =>
    change rmFree m (monomial s * (DiagonalConstructible.symbol X -
        DiagonalConstructible.symbol (DiagonalConstructible.cut X D hD hiD) -
        DiagonalConstructible.symbol (DiagonalConstructible.outside X D hD hiD))) = 0
    rw [mul_sub, mul_sub, map_sub, map_sub, hmul_of X,
      hmul_of (DiagonalConstructible.cut X D hD hiD),
      hmul_of (DiagonalConstructible.outside X D hD hiD)]
    let DP : Set (Fin (X.arity + P.arity) → ℂ) :=
      {z | (fun i => z (Fin.castAdd P.arity i)) ∈ D}
    have hDP : (Set.univ : Set ℂ).Definable Language.ring DP :=
      hD.preimage_comp (Fin.castAdd P.arity)
    have hiDP : RationalInvariant (DiagonalConstructible.product X P).weights DP := by
      intro η z
      have hl : (fun i => rationalAction (Fin.append X.weights P.weights) η z
            (Fin.castAdd P.arity i)) =
          rationalAction X.weights η (fun i => z (Fin.castAdd P.arity i)) := by
        ext i; simp [rationalAction]
      change (fun i => rationalAction (Fin.append X.weights P.weights) η z
          (Fin.castAdd P.arity i)) ∈ D ↔ _
      rw [hl]
      exact hiD η _
    have hcut_eq : DiagonalConstructible.product (DiagonalConstructible.cut X D hD hiD) P =
        DiagonalConstructible.cut (DiagonalConstructible.product X P) DP hDP hiDP := by
      have hdom : (DiagonalConstructible.product (DiagonalConstructible.cut X D hD hiD) P).domain =
          (DiagonalConstructible.cut (DiagonalConstructible.product X P) DP hDP hiDP).domain := by
        dsimp only [DiagonalConstructible.product, DiagonalConstructible.cut]
        ext z
        simp only [tupleProductSet, DP, Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      change DiagonalConstructible.Object.mk (X.arity + P.arity) _ _ _ _ =
        DiagonalConstructible.Object.mk (X.arity + P.arity) _ _ _ _
      congr 1
    have hout_eq : DiagonalConstructible.product (DiagonalConstructible.outside X D hD hiD) P =
        DiagonalConstructible.outside (DiagonalConstructible.product X P) DP hDP hiDP := by
      have hdom : (DiagonalConstructible.product (DiagonalConstructible.outside X D hD hiD) P).domain =
          (DiagonalConstructible.outside (DiagonalConstructible.product X P) DP hDP hiDP).domain := by
        dsimp only [DiagonalConstructible.product, DiagonalConstructible.outside]
        ext z
        simp only [tupleProductSet, DP, Set.mem_ofPred_eq, Set.mem_sdiff]
        tauto
      change DiagonalConstructible.Object.mk (X.arity + P.arity) _ _ _ _ =
        DiagonalConstructible.Object.mk (X.arity + P.arity) _ _ _ _
      congr 1
    rw [hcut_eq, hout_eq, objectClass_rmObject_scissor m (DiagonalConstructible.product X P)
      DP hDP hiDP]
    abel

private theorem rmFree_relationIdeal (m : ℕ+) {x : FreeCommRing DCObject}
    (hx : x ∈ DiagonalConstructible.relationIdeal) : rmFree m x = 0 := by
  have hall : ∀ a : FreeCommRing DCObject, rmFree m (a * x) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro r hr a
      refine freeCommRing_induction_monomial (motive := fun b => rmFree m (b * r) = 0) a
        (by simp) (fun s => rmFree_mul_relation m s hr)
        (fun f g hf hg => by rw [add_mul, map_add, hf, hg, add_zero])
        (fun c f hf => by rw [smul_mul_assoc, map_zsmul, hf, smul_zero])
    · intro a; simp
    · intro u v _ _ hu hv a
      rw [mul_add, map_add, hu a, hv a, add_zero]
    · intro b u _ hu a
      simpa only [smul_eq_mul, mul_assoc] using hu (a * b)
  simpa only [one_mul] using hall 1

private def rmRing (m : ℕ+) : DiagonalConstructible.Ring →+ DiagonalConstructible.Ring :=
  QuotientAddGroup.lift DiagonalConstructible.relationIdeal.toAddSubgroup (rmFree m)
    (fun _ hx => rmFree_relationIdeal m hx)

private theorem rmRing_objectClass (m : ℕ+) (X : DCObject) :
    rmRing m (DiagonalConstructible.objectClass X) =
      DiagonalConstructible.objectClass (rmObject m X) :=
  rmFree_of m X

private theorem rmRing_linearActionIdeal (m : ℕ+) {x : DiagonalConstructible.Ring}
    (hx : x ∈ DiagonalConstructible.linearActionIdeal) :
    rmRing m x ∈ DiagonalConstructible.linearActionIdeal := by
  rw [DiagonalConstructible.linearActionIdeal_eq_lineIdeal] at hx ⊢
  have hall : ∀ y : DiagonalConstructible.Ring,
      rmRing m (y * x) ∈ DiagonalConstructible.lineIdeal := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩ y
      have hy := DiamondIntegral.Section4.ObjectClassAdditiveGeneration.mem_span dcPresentation y
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨Z, rfl⟩ := hz
        dsimp only [dcPresentation]
        rw [mul_sub, ← DiagonalConstructible.objectClass_product,
          ← DiagonalConstructible.objectClass_product, map_sub,
          rmRing_objectClass, rmRing_objectClass]
        have h1 : DiagonalConstructible.objectClass
            (rmObject m (DiagonalConstructible.product Z (DiagonalConstructible.affineLine q))) =
            DiagonalConstructible.objectClass
              (DiagonalConstructible.product (rmObject m Z)
                (DiagonalConstructible.affineLine (q / (m : ℕ)))) :=
          DiagonalConstructible.objectClass_iso (rmProductAffineIso m Z (fun _ : Fin 1 => q))
        have h0 : DiagonalConstructible.objectClass
            (rmObject m (DiagonalConstructible.product Z (DiagonalConstructible.affineLine 0))) =
            DiagonalConstructible.objectClass
              (DiagonalConstructible.product (rmObject m Z)
                (DiagonalConstructible.affineLine 0)) := by
          have hi := rmProductAffineIso m Z (fun _ : Fin 1 => (0 : ℚ))
          have hzero : (fun _ : Fin 1 => (0 : ℚ) / (m : ℕ)) = fun _ : Fin 1 => (0 : ℚ) := by
            ext; simp
          rw [hzero] at hi
          exact DiagonalConstructible.objectClass_iso hi
        rw [h1, h0, DiagonalConstructible.objectClass_product,
          DiagonalConstructible.objectClass_product, ← mul_sub]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q / (m : ℕ), rfl⟩)
      | zero => simp
      | add u v _ _ hu hv =>
        rw [add_mul, map_add]
        exact Ideal.add_mem _ hu hv
      | neg u _ hu =>
        rw [neg_mul, map_neg]
        exact Submodule.neg_mem _ hu
    · intro y; simp
    · intro u v _ _ hu hv y
      rw [mul_add, map_add]
      exact Ideal.add_mem _ (hu y) (hv y)
    · intro b u _ hu y
      simpa only [smul_eq_mul, mul_assoc] using hu (y * b)
  simpa only [one_mul] using hall 1

private def rmReduced (m : ℕ+) : reducedLinearActionRing →+ reducedLinearActionRing :=
  QuotientAddGroup.lift DiagonalConstructible.linearActionIdeal.toAddSubgroup
    ((Ideal.Quotient.mk DiagonalConstructible.linearActionIdeal).toAddMonoidHom.comp (rmRing m))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (rmRing_linearActionIdeal m hx))

/-- The operator `R_m` on `K^μ̂ Var_ℂ`. -/
def Rm (m : ℕ+) : EquivariantVariety.ModifiedRing →+ EquivariantVariety.ModifiedRing :=
  (DiagonalConstructible.geometricLinearActionComparison.toAddEquiv.toAddMonoidHom.comp
    (rmReduced m)).comp
    DiagonalConstructible.geometricLinearActionComparison.symm.toAddEquiv.toAddMonoidHom

/-- `R_m [X] = [R_m(X)]`. With `dcClass_closure`, this determines `Rm m`. -/
theorem Rm_dcClass (m : ℕ+) (X : DCObject) : Rm m (dcClass X) = dcClass (rmObject m X) := by
  let q : reducedLinearActionRing :=
    Ideal.Quotient.mk DiagonalConstructible.linearActionIdeal (DiagonalConstructible.objectClass X)
  have hX : dcClass X = DiagonalConstructible.geometricLinearActionComparison q := rfl
  rw [hX]
  change DiagonalConstructible.geometricLinearActionComparison
      (rmReduced m (DiagonalConstructible.geometricLinearActionComparison.symm
        (DiagonalConstructible.geometricLinearActionComparison q))) = _
  rw [RingEquiv.symm_apply_apply]
  change DiagonalConstructible.geometricLinearActionComparison
      (Ideal.Quotient.mk DiagonalConstructible.linearActionIdeal
        (rmRing m (DiagonalConstructible.objectClass X))) = _
  rw [rmRing_objectClass]
  rfl

/-- **Lemma 2.1 (a)**: `R_m` is linear over `K Var_ℂ`, that is, over the classes of
constructible sets with the trivial action. -/
theorem lemma_2_1_a (m : ℕ+) (x : EquivariantVariety.ModifiedRing) (Y : DCObject)
    (hY : ∀ i, Y.weights i = 0) :
    Rm m (x * dcClass Y) = Rm m x * dcClass Y := by
  have hx := DiamondIntegral.Section4.ObjectClassAdditiveGeneration.mem_span modPresentation x
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨X, rfl⟩ := hz
    dsimp only [modPresentation]
    rw [← dcClass_product X Y, Rm_dcClass, Rm_dcClass]
    have hiso : dcClass (rmObject m (DiagonalConstructible.product X Y)) =
        dcClass (DiagonalConstructible.product (rmObject m X) Y) := by
      change Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing _) =
        Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing _)
      rw [DiagonalConstructible.objectClass_iso (rmProductTrivialIso m X Y hY)]
    rw [hiso, dcClass_product (rmObject m X) Y]
  | zero => simp
  | add u v _ _ hu hv =>
    rw [add_mul, map_add, map_add, hu, hv, add_mul]
  | neg u _ hu =>
    rw [neg_mul, map_neg, map_neg, hu, neg_mul]

/-- **Lemma 2.1 (b)**: `R_m(1) = P_m`. -/
theorem lemma_2_1_b (m : ℕ+) : Rm m 1 = P m := by
  rw [← dcClass_unit, Rm_dcClass, P]
  change Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing _) =
    Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing _)
  rw [DiagonalConstructible.objectClass_iso (rmUnitIso m)]

/-- `P_1 = 1`. -/
theorem P_one : P 1 = 1 := by
  rw [P, ← dcClass_unit]
  change Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing _) =
    Ideal.Quotient.mk _ (DiagonalConstructible.toVarietyRing _)
  rw [DiagonalConstructible.objectClass_iso muObjectOneIso]

end AllExponent.Section2
