/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Liouville

/-!
# Liouville's lower bound for a linear form in two logarithms

`Laurent.linearForm_lower_bound_liouville`: if `Λ = b₂ λ₂ - b₁ λ₁ ≠ 0`, `log H(αᵢ) ≤ aᵢ` and
`|λ₁| ≤ a₁`, then `|Λ| ≥ exp (-(2 b₁ a₁ + b₂ a₂ + D + 1))`. This is the trivial bound, linear in
`b`, used when `b₁, b₂` are small.
-/

@[expose] public section

open NumberField Height Finset Complex

namespace BakerLean.Laurent

variable {K : Type*} [Field K] [NumberField K]

/-- Liouville's inequality for `β = α₂^{b₂} - α₁^{b₁}`. -/
theorem one_le_liouville_sub {α₁ α₂ : K} (b₁ b₂ : ℕ) (hβ : α₂ ^ b₂ - α₁ ^ b₁ ≠ 0)
    (w₀ : InfinitePlace K) :
    1 ≤ w₀ (α₂ ^ b₂ - α₁ ^ b₁) ^ w₀.mult * 2 ^ (Module.finrank ℚ K - w₀.mult) *
      (mulHeight₁ α₁ ^ b₁ * mulHeight₁ α₂ ^ b₂) := by
  refine one_le_of_place_bounds hβ w₀ (by norm_num) α₁ α₂ b₁ b₂ (fun v ↦ ?_) (fun w _ ↦ ?_)
  · have h1 : v (α₂ ^ b₂) ≤ gauge v α₁ α₂ b₁ b₂ := by
      rw [map_pow]
      calc v α₂ ^ b₂ ≤ 1 * max (v α₂) 1 ^ b₂ := by
            rw [one_mul]; exact pow_le_max_pow v (fun x ↦ v.val.nonneg x) α₂ le_rfl
        _ ≤ gauge v α₁ α₂ b₁ b₂ := by
            unfold gauge
            gcongr
            exact one_le_pow₀ (le_max_right _ _)
    have h2 : v (α₁ ^ b₁) ≤ gauge v α₁ α₂ b₁ b₂ := by
      rw [map_pow]
      calc v α₁ ^ b₁ ≤ max (v α₁) 1 ^ b₁ * 1 := by
            rw [mul_one]; exact pow_le_max_pow v (fun x ↦ v.val.nonneg x) α₁ le_rfl
        _ ≤ gauge v α₁ α₂ b₁ b₂ := by
            unfold gauge
            gcongr
            exact one_le_pow₀ (le_max_right _ _)
    rw [sub_eq_add_neg]
    refine (FinitePlace.add_le v _ _).trans (max_le h1 ?_)
    rwa [map_neg_eq_map]
  · have hle : ∀ x : K, ∀ e : ℕ, w x ^ e ≤ max (w x) 1 ^ e := fun x e ↦
      pow_le_max_pow w (fun y ↦ w.val.nonneg y) x le_rfl
    have g1 : 1 ≤ max (w α₁) 1 ^ b₁ := one_le_pow₀ (le_max_right _ _)
    have g2 : 1 ≤ max (w α₂) 1 ^ b₂ := one_le_pow₀ (le_max_right _ _)
    have h1 : w (α₂ ^ b₂) ≤ gauge w α₁ α₂ b₁ b₂ := by
      rw [map_pow, gauge]
      have := hle α₂ b₂
      nlinarith
    have h2 : w (α₁ ^ b₁) ≤ gauge w α₁ α₂ b₁ b₂ := by
      rw [map_pow, gauge]
      have := hle α₁ b₁
      nlinarith
    calc w (α₂ ^ b₂ - α₁ ^ b₁) ≤ w (α₂ ^ b₂) + w (α₁ ^ b₁) := by
          have h := AbsoluteValue.add_le w.val (α₂ ^ b₂) (-(α₁ ^ b₁))
          rw [AbsoluteValue.map_neg, ← sub_eq_add_neg] at h
          exact h
      _ ≤ 2 * gauge w α₁ α₂ b₁ b₂ := by linarith

/-- **Liouville's bound for a linear form in two logarithms.** -/
theorem linearForm_lower_bound_liouville (b₁ b₂ : ℕ) (α₁ α₂ : K)
    (w₀ : InfinitePlace K) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {a₁ a₂ : ℝ}
    (hH₁ : Real.log (mulHeight₁ α₁) ≤ a₁) (hH₂ : Real.log (mulHeight₁ α₂) ≤ a₂)
    (hlam₁ : ‖lam₁‖ ≤ a₁) (hΛ : (b₂ : ℂ) * lam₂ - b₁ * lam₁ ≠ 0) :
    Real.exp (-(2 * b₁ * a₁ + b₂ * a₂ + (Module.finrank ℚ K + 1))) ≤
      ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖ := by
  set Λ := (b₂ : ℂ) * lam₂ - b₁ * lam₁ with hΛdef
  set D := Module.finrank ℚ K with hD
  have ha₁ : 0 ≤ a₁ := (norm_nonneg _).trans hlam₁
  have ha₂ : 0 ≤ a₂ := (Real.log_nonneg (one_le_mulHeight₁ α₂)).trans hH₂
  have hb₁ : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
  have hb₂ : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  set T := 2 * b₁ * a₁ + b₂ * a₂ + (D + 1) with hT
  have hT1 : 1 ≤ T := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb₁) ha₁
    have := mul_nonneg hb₂ ha₂
    linarith
  -- it suffices to show `1 ≤ |Λ| e^T`
  suffices hsuff : 1 ≤ ‖Λ‖ * Real.exp T by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    exact hsuff
  by_cases hbig : 1 ≤ ‖Λ‖
  · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ ‖Λ‖ * Real.exp T := mul_le_mul hbig (Real.one_le_exp (by linarith)) zero_le_one
          (norm_nonneg _)
  push Not at hbig
  have he : exp Λ ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hn0 : n ≠ 0 := by rintro rfl; exact hΛ (by simpa using hn)
    have : ‖Λ‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, Complex.norm_two,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have := Real.two_le_pi
    nlinarith
  -- the embedding of `β = α₂^{b₂} - α₁^{b₁}`
  have hemb : w₀.embedding (α₂ ^ b₂ - α₁ ^ b₁) = exp (b₁ * lam₁) * (exp Λ - 1) := by
    rw [map_sub, map_pow, map_pow, ← hl₁, ← hl₂, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      mul_sub, mul_one, ← Complex.exp_add, hΛdef]
    ring_nf
  have hβ : α₂ ^ b₂ - α₁ ^ b₁ ≠ 0 := by
    intro h
    have := hemb
    rw [h, map_zero] at this
    exact (mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr he)) this.symm
  have hw₀ : w₀ (α₂ ^ b₂ - α₁ ^ b₁) ≤ Real.exp (b₁ * a₁) * (2 * ‖Λ‖) := by
    rw [← InfinitePlace.norm_embedding_eq, hemb, norm_mul]
    gcongr
    · rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_natCast]
      gcongr
    · exact Complex.norm_exp_sub_one_le hbig.le
  have hlio := one_le_liouville_sub b₁ b₂ hβ w₀
  have hm₁ : 1 ≤ w₀.mult := by exact_mod_cast (InfinitePlace.one_le_mult (w := w₀))
  have hmD : w₀.mult ≤ D := by
    rw [hD, ← InfinitePlace.sum_mult_eq]
    exact Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ w₀)
  set u := Real.exp (b₁ * a₁) * (2 * ‖Λ‖) with hu
  have hu0 : 0 ≤ u := by positivity
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases hu1 : 1 ≤ u
  · -- then `|Λ| ≥ e^{-b₁a₁}/2`
    have : 1 ≤ ‖Λ‖ * (2 * Real.exp (b₁ * a₁)) := by rw [hu] at hu1; linarith
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc 2 * Real.exp (b₁ * a₁) ≤ Real.exp 1 * Real.exp (b₁ * a₁) := by gcongr
      _ = Real.exp (b₁ * a₁ + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp T := by
          apply Real.exp_le_exp.mpr
          have := mul_nonneg hb₁ ha₁
          have := mul_nonneg hb₂ ha₂
          linarith
  push Not at hu1
  have hpow : w₀ (α₂ ^ b₂ - α₁ ^ b₁) ^ w₀.mult ≤ u :=
    (pow_le_pow_left₀ (w₀.val.nonneg _) hw₀ _).trans (pow_le_of_le_one hu0 hu1.le (by omega))
  have h2D : (2 : ℝ) ^ (D - w₀.mult) ≤ Real.exp D := by
    calc (2 : ℝ) ^ (D - w₀.mult) ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      _ ≤ Real.exp 1 ^ D := pow_le_pow_left₀ (by norm_num) he2 _
      _ = Real.exp D := by rw [← Real.exp_nat_mul, mul_one]
  have hH : mulHeight₁ α₁ ^ b₁ * mulHeight₁ α₂ ^ b₂ ≤ Real.exp (b₁ * a₁ + b₂ * a₂) := by
    have h1 : mulHeight₁ α₁ ≤ Real.exp a₁ :=
      (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_mulHeight₁ _))).mp hH₁
    have h2 : mulHeight₁ α₂ ≤ Real.exp a₂ :=
      (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_mulHeight₁ _))).mp hH₂
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one_le_mulHeight₁ _)) h1 _)
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_mulHeight₁ _)) h2 _)
      (pow_nonneg (zero_le_one.trans (one_le_mulHeight₁ _)) _) (by positivity)
  -- combine
  have hHn : 0 ≤ mulHeight₁ α₁ ^ b₁ * mulHeight₁ α₂ ^ b₂ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_mulHeight₁ _)) _)
      (pow_nonneg (zero_le_one.trans (one_le_mulHeight₁ _)) _)
  have hchain : 1 ≤ u * Real.exp D * Real.exp (b₁ * a₁ + b₂ * a₂) :=
    hlio.trans (mul_le_mul (mul_le_mul hpow h2D (by positivity) hu0) hH hHn (by positivity))
  calc (1 : ℝ) ≤ u * Real.exp D * Real.exp (b₁ * a₁ + b₂ * a₂) := hchain
    _ = ‖Λ‖ * (2 * Real.exp (2 * b₁ * a₁ + b₂ * a₂ + D)) := by
        have : Real.exp (2 * b₁ * a₁ + b₂ * a₂ + D) =
            Real.exp (b₁ * a₁) * Real.exp D * Real.exp (b₁ * a₁ + b₂ * a₂) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [hu, this]; ring
    _ ≤ ‖Λ‖ * Real.exp T := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc 2 * Real.exp (2 * b₁ * a₁ + b₂ * a₂ + D) ≤
              Real.exp 1 * Real.exp (2 * b₁ * a₁ + b₂ * a₂ + D) := by gcongr
          _ = Real.exp T := by rw [← Real.exp_add, hT]; ring_nf

end BakerLean.Laurent
