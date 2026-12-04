/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Explicit
public import LeanPool.BakerLean.LiouvilleBound

/-!
# An effective lower bound for linear forms in two logarithms, all cases

`Laurent.linearForm_lower_bound_effective`: let `α₁, α₂` be nonzero, not roots of unity, in a number
field of
degree `D`; `λᵢ` logarithms of their images at an infinite place; `b₁, b₂ ∈ ℕ` with
`Λ = b₂ λ₂ - b₁ λ₁ ≠ 0`; `aᵢ ≥ 1` with `log H(αᵢ) ≤ aᵢ`, `|λᵢ| + 1 ≤ aᵢ`; `E ≥ 0` with
`M bᵢ ≤ e^E`, where `M = 65 e⁴ (7 + 2DE) a₁ a₂`. Then
`|Λ| ≥ exp (-(3 M (7 + 2DE + a₁ + a₂) + D + 1))`.

No coprimality or size condition on `b₁, b₂` is needed: divide by `gcd(b₁, b₂)`, then use
`Laurent.linearForm_lower_bound_closed` (in one of its two orientations) when `max(b₁, b₂) ≥ M`, and
Liouville's bound `Laurent.linearForm_lower_bound_liouville` otherwise.
-/

@[expose] public section

open NumberField Height Complex

namespace BakerLean.Laurent

theorem linearForm_lower_bound_effective {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]
    (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hroot₁ : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1) (hroot₂ : ∀ n : ℕ, 0 < n → α₂ ^ n ≠ 1)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {a₁ a₂ E : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hH₁ : Real.log (mulHeight₁ α₁) ≤ a₁) (hH₂ : Real.log (mulHeight₁ α₂) ≤ a₂)
    (hlam₁ : ‖lam₁‖ + 1 ≤ a₁) (hlam₂ : ‖lam₂‖ + 1 ≤ a₂) (hE0 : 0 ≤ E)
    (hE₁ : 65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂ * b₁ ≤ Real.exp E)
    (hE₂ : 65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂ * b₂ ≤ Real.exp E)
    (hΛ : (b₂ : ℂ) * lam₂ - b₁ * lam₁ ≠ 0) :
    Real.exp (-(3 * (65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂) *
        (7 + 2 * Module.finrank ℚ 𝕂 * E + a₁ + a₂) + Module.finrank ℚ 𝕂 + 1)) ≤
      ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖ := by
  classical
  set D := Module.finrank ℚ 𝕂 with hD
  set M := 65 * Real.exp 4 * (7 + 2 * (D : ℝ) * E) * a₁ * a₂ with hMdef
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDE : 0 ≤ (D : ℝ) * E := mul_nonneg hD0 hE0
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hM2 : 2 ≤ M := by
    have h1 : (1 : ℝ) ≤ a₁ * a₂ := by nlinarith
    have h2 : (65 : ℝ) * 7 ≤ 65 * Real.exp 4 * (7 + 2 * D * E) := by nlinarith
    calc (2 : ℝ) ≤ 65 * 7 * 1 := by norm_num
      _ ≤ 65 * Real.exp 4 * (7 + 2 * D * E) * (a₁ * a₂) :=
          mul_le_mul h2 h1 zero_le_one (by positivity)
      _ = M := by rw [hMdef]; ring
  have hM0 : 0 ≤ M := by linarith
  -- reduce to coprime `b₁, b₂`
  set g := Nat.gcd b₁ b₂ with hg
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso
      rw [hg, Nat.gcd_eq_zero_iff] at h
      apply hΛ
      simp [h.1, h.2]
    · exact h
  set c₁ := b₁ / g with hc₁
  set c₂ := b₂ / g with hc₂
  have hb₁ : b₁ = g * c₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)).symm
  have hb₂ : b₂ = g * c₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)).symm
  have hcop : Nat.gcd c₁ c₂ = 1 := Nat.coprime_div_gcd_div_gcd hg0
  have hΛg : (b₂ : ℂ) * lam₂ - b₁ * lam₁ = g * ((c₂ : ℂ) * lam₂ - c₁ * lam₁) := by
    rw [hb₁, hb₂]; push_cast; ring
  have hΛ' : (c₂ : ℂ) * lam₂ - c₁ * lam₁ ≠ 0 := by
    intro h; apply hΛ; rw [hΛg, h, mul_zero]
  have hnorm : ‖(c₂ : ℂ) * lam₂ - c₁ * lam₁‖ ≤ ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖ := by
    rw [hΛg, norm_mul, Complex.norm_natCast]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    exact le_mul_of_one_le_left (norm_nonneg _) this
  refine le_trans ?_ hnorm
  have hc₁b : (c₁ : ℝ) ≤ b₁ := by exact_mod_cast Nat.div_le_self _ _
  have hc₂b : (c₂ : ℝ) ≤ b₂ := by exact_mod_cast Nat.div_le_self _ _
  have hE₁' : M * c₁ ≤ Real.exp E := (mul_le_mul_of_nonneg_left hc₁b hM0).trans hE₁
  have hE₂' : M * c₂ ≤ Real.exp E := (mul_le_mul_of_nonneg_left hc₂b hM0).trans hE₂
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  -- the exponent of the closed form is at most ours
  have hexp_closed : 195 * Real.exp 4 * (7 + 2 * D * E) ^ 2 * a₁ * a₂ ≤
      3 * M * (7 + 2 * D * E + a₁ + a₂) + D + 1 := by
    have : 195 * Real.exp 4 * (7 + 2 * D * E) ^ 2 * a₁ * a₂ = 3 * M * (7 + 2 * D * E) := by
      rw [hMdef]; ring
    rw [this]
    have : 0 ≤ 3 * M * (a₁ + a₂) := by positivity
    nlinarith
  by_cases hbig₁ : M ≤ c₁
  · -- orientation 1
    have hc₂0 : 0 < c₂ := by
      rcases Nat.eq_zero_or_pos c₂ with h | h
      · rw [h, Nat.gcd_zero_right] at hcop
        rw [hcop] at hbig₁; push_cast at hbig₁; linarith
      · exact h
    have := linearForm_lower_bound_closed c₁ c₂ hc₂0 hcop α₁ α₂ hα₁ hα₂ hroot₁ w₀ lam₁ lam₂ hl₁ hl₂
      ha₁ ha₂ hH₁ hH₂ (by linarith) hlam₂ hE0 hE₁' hE₂' hbig₁
    refine le_trans (Real.exp_le_exp.mpr ?_) this.le
    linarith
  by_cases hbig₂ : M ≤ c₂
  · -- orientation 2: swap the roles of the two logarithms
    have hc₁0 : 0 < c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h | h
      · rw [h, Nat.gcd_zero_left] at hcop
        rw [hcop] at hbig₂; push_cast at hbig₂; linarith
      · exact h
    have hM' : 65 * Real.exp 4 * (7 + 2 * (D : ℝ) * E) * a₂ * a₁ = M := by rw [hMdef]; ring
    have := linearForm_lower_bound_closed c₂ c₁ hc₁0 (Nat.Coprime.symm hcop) α₂ α₁ hα₂ hα₁ hroot₂ w₀
      lam₂ lam₁ hl₂ hl₁ ha₂ ha₁ hH₂ hH₁ (by linarith) hlam₁ hE0 (by rw [hM']; exact hE₂')
      (by rw [hM']; exact hE₁') (by rw [hM']; exact hbig₂)
    rw [norm_sub_rev] at this
    refine le_trans (Real.exp_le_exp.mpr ?_) this.le
    have : 195 * Real.exp 4 * (7 + 2 * (D : ℝ) * E) ^ 2 * a₂ * a₁ =
        195 * Real.exp 4 * (7 + 2 * D * E) ^ 2 * a₁ * a₂ := by ring
    linarith
  -- both small: Liouville
  push Not at hbig₁ hbig₂
  have hlio := linearForm_lower_bound_liouville c₁ c₂ α₁ α₂ w₀ lam₁ lam₂ hl₁ hl₂ hH₁ hH₂
    (by linarith) hΛ'
  refine le_trans (Real.exp_le_exp.mpr ?_) hlio
  have h1 : (c₁ : ℝ) * a₁ ≤ M * a₁ := mul_le_mul_of_nonneg_right hbig₁.le ha₁0
  have h2 : (c₂ : ℝ) * a₂ ≤ M * a₂ := mul_le_mul_of_nonneg_right hbig₂.le ha₂0
  have h3 : 0 ≤ M * (7 + 2 * D * E) := by positivity
  have h4 : 0 ≤ M * a₁ := mul_nonneg hM0 ha₁0
  have h5 : 0 ≤ M * a₂ := mul_nonneg hM0 ha₂0
  have : 3 * M * (7 + 2 * D * E + a₁ + a₂) =
      3 * (M * (7 + 2 * D * E)) + 3 * (M * a₁) + 3 * (M * a₂) := by ring
  linarith

/-- `x ≤ e^{x/2}` for every real `x`. -/
lemma le_exp_half (x : ℝ) : x ≤ Real.exp (x / 2) := by
  have := Real.add_one_le_exp (x / 2 - Real.log 2)
  rw [Real.exp_sub, Real.exp_log (by norm_num)] at this
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  -- `x/2 - log 2 + 1 ≤ e^{x/2}/2` and `x/2 ≤ x/2 - log 2 + 1`
  linarith

/-- **Effective lower bound with `E` given explicitly.** Same hypotheses as
`Laurent.linearForm_lower_bound_effective`, with `E = 2 log (585 e⁴ D a₁ a₂ (max(b₁,b₂) + 1))`. -/
theorem linearForm_lower_bound_effective' {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]
    (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hroot₁ : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1) (hroot₂ : ∀ n : ℕ, 0 < n → α₂ ^ n ≠ 1)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {a₁ a₂ E : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hH₁ : Real.log (mulHeight₁ α₁) ≤ a₁) (hH₂ : Real.log (mulHeight₁ α₂) ≤ a₂)
    (hlam₁ : ‖lam₁‖ + 1 ≤ a₁) (hlam₂ : ‖lam₂‖ + 1 ≤ a₂)
    (hE : E = 2 * Real.log (585 * Real.exp 4 * Module.finrank ℚ 𝕂 * a₁ * a₂ * (max b₁ b₂ + 1)))
    (hΛ : (b₂ : ℂ) * lam₂ - b₁ * lam₁ ≠ 0) :
    Real.exp (-(3 * (65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂) *
        (7 + 2 * Module.finrank ℚ 𝕂 * E + a₁ + a₂) + Module.finrank ℚ 𝕂 + 1)) ≤
      ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖ := by
  classical
  set D := Module.finrank ℚ 𝕂 with hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := 𝕂)
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  set B : ℝ := max (b₁ : ℝ) b₂ + 1 with hB
  have hB1 : 1 ≤ B := by
    have : (0 : ℝ) ≤ max (b₁ : ℝ) b₂ := le_max_of_le_left (Nat.cast_nonneg _)
    linarith
  set Q := 585 * Real.exp 4 * D * a₁ * a₂ * B with hQ
  have hQ1 : 585 ≤ Q := by
    have h1 : (1 : ℝ) ≤ a₁ * a₂ := by nlinarith
    have h2 : (1 : ℝ) ≤ Real.exp 4 * D := by nlinarith
    have h3 : (1 : ℝ) ≤ Real.exp 4 * D * (a₁ * a₂) := by nlinarith
    have h4 : (1 : ℝ) ≤ Real.exp 4 * D * (a₁ * a₂) * B := by nlinarith
    have : Q = 585 * (Real.exp 4 * D * (a₁ * a₂) * B) := by rw [hQ]; ring
    rw [this]; linarith
  have hQpos : 0 < Q := by linarith
  have hEQ : E = 2 * Real.log Q := by
    rw [hE, hQ, hB]; push_cast; ring_nf
  have hQe : Q = Real.exp (E / 2) := by
    rw [hEQ, mul_div_cancel_left₀ _ (two_ne_zero), Real.exp_log hQpos]
  have hE1 : 1 ≤ E := by
    have : Real.log 585 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ1
    have h2 : 1 ≤ Real.log 585 := by
      have h4 : Real.log 4 ≤ Real.log 585 := Real.log_le_log (by norm_num) (by norm_num)
      have h22 : Real.log 4 = Real.log 2 + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
      norm_num at this
      linarith
    linarith
  have hE0 : 0 ≤ E := by linarith
  have hDE : (1 : ℝ) ≤ D * E := by nlinarith
  -- `M b ≤ M B ≤ 585 e⁴ D a₁ a₂ B · E = Q E ≤ e^{E/2} e^{E/2} = e^E`
  have hMB : ∀ b : ℕ, (b : ℝ) ≤ max (b₁ : ℝ) b₂ →
      65 * Real.exp 4 * (7 + 2 * D * E) * a₁ * a₂ * b ≤ Real.exp E := by
    intro b hb
    have hbB : (b : ℝ) ≤ B := by linarith
    have h7 : 7 + 2 * (D : ℝ) * E ≤ 9 * (D * E) := by linarith
    have hc : 0 ≤ 65 * Real.exp 4 * a₁ * a₂ := by positivity
    calc 65 * Real.exp 4 * (7 + 2 * D * E) * a₁ * a₂ * b
        = (65 * Real.exp 4 * a₁ * a₂) * (7 + 2 * D * E) * b := by ring
      _ ≤ (65 * Real.exp 4 * a₁ * a₂) * (9 * (D * E)) * B := by
          gcongr
      _ = Q * E := by rw [hQ]; ring
      _ ≤ Real.exp (E / 2) * Real.exp (E / 2) := by
          rw [hQe]; exact mul_le_mul_of_nonneg_left (le_exp_half E) (Real.exp_pos _).le
      _ = Real.exp E := by rw [← Real.exp_add]; ring_nf
  exact linearForm_lower_bound_effective b₁ b₂ α₁ α₂ hα₁ hα₂ hroot₁ hroot₂ w₀ lam₁ lam₂ hl₁ hl₂
    ha₁ ha₂ hH₁ hH₂ hlam₁ hlam₂ hE0 (hMB b₁ (le_max_left _ _)) (hMB b₂ (le_max_right _ _)) hΛ

end BakerLean.Laurent
