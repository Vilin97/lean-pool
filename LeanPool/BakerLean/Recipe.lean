/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Simple

/-!
# A parameter recipe for Laurent's bound

Take `ρ = e² X`, so `log (ρ/X) = 2`. Then the logarithmic hypothesis `hlog` of
`Laurent.linearForm_lower_bound_log` follows from four simple conditions on `K, L` (with `ν = KL`):

* (i)   `2 (3 + D log X) ≤ L`;
* (ii)  `R_a h₁ + S_a h₂ ≤ K/4` (heights);
* (iii) `e² |λ₁| X / b₂ ≤ K/2`;
* (iv)  `2 + D log ν < ν/4`.

Each of them uses a quarter of the main term `ν²`. The conclusion is
`|Λ| > b₂ e^{-2KL} / (2 (L-1) S_a)` (`Laurent.linearForm_lower_bound_recipe`).
-/

@[expose] public section

open Finset Real

namespace BakerLean.Laurent

/-- The real inequality behind the recipe. -/
theorem hlog_of_conditions (K L D m₀ Ra Sa : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hm₁ : 1 ≤ m₀)
    (hmD : m₀ ≤ D) {t b X h₁ h₂ : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hX1 : 1 ≤ X) (hXK : (K : ℝ) ≤ X)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hi : 3 + D * Real.log X ≤ L)
    (hii : Ra * h₁ + Sa * h₂ ≤ K / 10)
    (hiii : Real.exp 2 * t * X / b ≤ 19 * K / 25)
    (hiv : 2 + D * Real.log (K * L) < K * L / 50) :
    (m₀ : ℝ) * ((K * L : ℝ) * Real.log 2 + (K * L : ℝ) * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log (Real.exp 2 * X + K) +
          K * (L * (L - 1) / 2) * (t * (Real.exp 2 * X) / b) -
          (K * L : ℝ) * (K * L - 1) / 2 * Real.log (Real.exp 2 * X / X)) +
        ((D - m₀ : ℕ) : ℝ) * ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log
            X) +
        ((L - 1 : ℕ) : ℝ) * Ra * (K * L) * h₁ +
        ((L - 1 : ℕ) : ℝ) * Sa * (K * L) * h₂ < 0 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm' : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₁
  have hD' : (m₀ : ℝ) ≤ D := by exact_mod_cast hmD
  rw [Nat.cast_sub hmD, Nat.cast_sub hL, Nat.cast_one]
  have hXpos : 0 < X := by linarith
  set ℓ := Real.log X with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hX1
  set ν : ℝ := K * L with hν
  have hν1 : 1 ≤ ν := by nlinarith
  have hlν : 0 ≤ Real.log ν := Real.log_nonneg hν1
  -- the analytic quantities
  have hρX : Real.log (Real.exp 2 * X / X) = 2 := by
    rw [mul_div_assoc, div_self hXpos.ne', mul_one, Real.log_exp]
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hρK0 : 0 ≤ Real.log (Real.exp 2 * X + K) := Real.log_nonneg (by nlinarith)
  have hρK : Real.log (Real.exp 2 * X + K) ≤ 3 + ℓ := by
    have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have : Real.exp 2 * X + K ≤ Real.exp 3 * X := by
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ Real.exp 2 * X)]
    calc Real.log (Real.exp 2 * X + K) ≤ Real.log (Real.exp 3 * X) :=
          Real.log_le_log (by positivity) this
      _ = 3 + ℓ := by rw [Real.log_mul (by positivity) hXpos.ne', Real.log_exp]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hlam : t * (Real.exp 2 * X) / b ≤ 19 * K / 25 := by
    rw [show t * (Real.exp 2 * X) / b = Real.exp 2 * t * X / b by ring]; exact hiii
  have hlam0 : 0 ≤ t * (Real.exp 2 * X) / b := by positivity
  rw [hρX]
  have hKK : (K : ℝ) * (K - 1) / 2 ≤ K * K / 2 := by
    have : (K : ℝ) * (K - 1) ≤ K * K := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hLL : (L : ℝ) * (L - 1) / 2 ≤ L * L / 2 := by
    have : (L : ℝ) * (L - 1) ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hK0 : (0 : ℝ) ≤ K * (K - 1) / 2 := by
    have : (0 : ℝ) ≤ K * (K - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  -- abbreviations
  set A := ν / 2 * Real.log ν + L * (K * (K - 1) / 2) * ℓ with hA
  set Hts := (L - 1) * Ra * ν * h₁ + (L - 1) * Sa * ν * h₂ with hHts
  have hA0 : 0 ≤ A := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) hK0) hℓ0
    have := mul_nonneg (by linarith : 0 ≤ ν / 2) hlν
    linarith
  have hHts0 : 0 ≤ Hts := by
    have : (0 : ℝ) ≤ L - 1 := by linarith
    positivity
  have hHtsle : Hts ≤ L * ν * (K / 10) := by
    have : Hts = (L - 1) * ν * (Ra * h₁ + Sa * h₂) := by rw [hHts]; ring
    rw [this]
    have h0 : 0 ≤ (Ra : ℝ) * h₁ + Sa * h₂ := by positivity
    have : (L - 1) * ν ≤ L * ν := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc (L - 1) * ν * (Ra * h₁ + Sa * h₂) ≤ L * ν * (Ra * h₁ + Sa * h₂) :=
          mul_le_mul_of_nonneg_right this h0
      _ ≤ L * ν * (K / 10) := mul_le_mul_of_nonneg_left hii (by positivity)
  -- the bound for `T + (D-1) A + Hts`
  set T := ν * Real.log 2 + ν * Real.log ν + L * (K * (K - 1) / 2) * Real.log (Real.exp 2 * X + K) +
    K * (L * (L - 1) / 2) * (t * (Real.exp 2 * X) / b) - ν * (ν - 1) / 2 * 2 with hT
  have hP3 : L * (K * (K - 1) / 2) * Real.log (Real.exp 2 * X + K) ≤ L * (K * K / 2) * (3 + ℓ) := by
    have : (L : ℝ) * (K * (K - 1) / 2) ≤ L * (K * K / 2) := mul_le_mul_of_nonneg_left hKK (by
        linarith)
    exact mul_le_mul this hρK hρK0 (by positivity)
  have hP4 : K * (L * (L - 1) / 2) * (t * (Real.exp 2 * X) / b) ≤
      K * (L * L / 2) * (19 * K / 25) := by
    have : (K : ℝ) * (L * (L - 1) / 2) ≤ K * (L * L / 2) := mul_le_mul_of_nonneg_left hLL (by
        linarith)
    exact mul_le_mul this hlam hlam0 (by positivity)
  have hA2 : L * (K * (K - 1) / 2) * ℓ ≤ L * (K * K / 2) * ℓ := by
    have : (L : ℝ) * (K * (K - 1) / 2) ≤ L * (K * K / 2) := mul_le_mul_of_nonneg_left hKK (by
        linarith)
    exact mul_le_mul_of_nonneg_right this hℓ0
  have hi' : L * (K * K / 2) * (3 + D * ℓ) ≤ ν * ν / 2 := by
    have : L * (K * K / 2) * (3 + D * ℓ) = ν * K / 2 * (3 + D * ℓ) := by rw [hν]; ring
    rw [this]
    calc ν * K / 2 * (3 + D * ℓ) ≤ ν * K / 2 * L :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = ν * ν / 2 := by rw [hν]; ring
  have hiv' : ν * (2 + D * Real.log ν) < ν * (ν / 50) := mul_lt_mul_of_pos_left hiv (by linarith)
  have hF : T + (D - 1) * A + Hts < 0 := by
    have hD1 : (0 : ℝ) ≤ D - 1 := by linarith
    have e1 : (D - 1) * A ≤ (D - 1) * (ν / 2 * Real.log ν + L * (K * K / 2) * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) hD1
    have e2 : ν * Real.log 2 ≤ ν := mul_le_of_le_one_right (by linarith) hl2
    have e3 : (D - 1) * (ν / 2 * Real.log ν) ≤ (D - 1) * (ν * Real.log ν) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ ν) hlν]) hD1
    have e4 : L * ν * (K / 10) = ν * ν / 10 := by rw [hν]; ring
    have e5 : K * (L * L / 2) * (19 * K / 25) = 19 * (ν * ν) / 50 := by rw [hν]; ring
    have e6 : L * (K * K / 2) * (3 + ℓ) + (D - 1) * (L * (K * K / 2) * ℓ) =
        L * (K * K / 2) * (3 + D * ℓ) := by ring
    have e7 : (D - 1) * (ν / 2 * Real.log ν + L * (K * K / 2) * ℓ) =
        (D - 1) * (ν / 2 * Real.log ν) + (D - 1) * (L * (K * K / 2) * ℓ) := by ring
    have e8 : ν * (2 + D * Real.log ν) = 2 * ν + ν * Real.log ν + (D - 1) * (ν * Real.log ν) := by
        ring
    have e9 : ν * (ν - 1) / 2 * 2 = ν * ν - ν := by ring
    rw [hT]
    linarith
  have hE : (m₀ : ℝ) * T + (D - m₀) * A + Hts ≤ m₀ * (T + (D - 1) * A + Hts) := by
    have : 0 ≤ (D : ℝ) * (m₀ - 1) * A := by
      have : (0 : ℝ) ≤ m₀ - 1 := by linarith
      positivity
    have h2 : 0 ≤ ((m₀ : ℝ) - 1) * Hts := mul_nonneg (by linarith) hHts0
    have e : m₀ * (T + (D - 1) * A + Hts) - (m₀ * T + (D - m₀) * A + Hts) =
        D * (m₀ - 1) * A + (m₀ - 1) * Hts := by ring
    linarith
  have hneg : (m₀ : ℝ) * (T + (D - 1) * A + Hts) < 0 := mul_neg_of_pos_of_neg (by linarith) hF
  have : (m₀ : ℝ) * T + (D - m₀) * A + Hts < 0 := hE.trans_lt hneg
  rw [hT, hA, hHts] at this
  linarith

open NumberField Height Complex in
/-- **Laurent's lower bound with an explicit parameter recipe** (`ρ = e² X`). Under conditions
(i)–(iv) of `Laurent.hlog_of_conditions` (with `D = [𝕂:ℚ]`, `h_i = log H(α_i)`, `R_a = R₁+R₂-2`,
`S_a = S₁+S₂-2`, `t = |λ₁|`), `e^{-2KL}/2 < (L-1) S_a |b₂λ₂ - b₁λ₁| / b₂`. -/
theorem linearForm_lower_bound_recipe {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂] [DecidableEq 𝕂]
    (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hb₂ : 0 < b₂)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X : ℝ} (hX1 : 1 ≤ X) (hXK : (K : ℝ) ≤ X)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hi : 3 + Module.finrank ℚ 𝕂 * Real.log X ≤ L)
    (hii : (R₁ + R₂ - 2 : ℕ) * Real.log (mulHeight₁ α₁) +
      (S₁ + S₂ - 2 : ℕ) * Real.log (mulHeight₁ α₂) ≤ K / 10)
    (hiii : Real.exp 2 * ‖lam₁‖ * X / b₂ ≤ 19 * K / 25)
    (hiv : 2 + Module.finrank ℚ 𝕂 * Real.log (K * L) < K * L / 50) :
    Real.exp (-(2 * (K * L : ℕ))) / 2 <
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hm₁ : 1 ≤ w₀.mult := by exact_mod_cast (InfinitePlace.one_le_mult (w := w₀))
  have hmD : w₀.mult ≤ Module.finrank ℚ 𝕂 := by
    rw [← InfinitePlace.sum_mult_eq]
    exact Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ w₀)
  have hlog := hlog_of_conditions K L (Module.finrank ℚ 𝕂) w₀.mult (R₁ + R₂ - 2) (S₁ + S₂ - 2)
    hK hL hm₁ hmD (norm_nonneg lam₁) (by exact_mod_cast hb₂ : (0 : ℝ) < b₂) hX1 hXK
    (Real.log_nonneg (one_le_mulHeight₁ α₁)) (Real.log_nonneg (one_le_mulHeight₁ α₂)) hi hii hiii
        hiv
  have hρ : X ≤ Real.exp 2 * X := le_mul_of_one_le_left hXpos.le (Real.one_le_exp (by norm_num))
  have key := linearForm_lower_bound_log K L R₁ R₂ S₁ S₂ b₁ b₂ hK hL hb₂ α₁ α₂ hα₁ hα₂ h1 h2 w₀
    lam₁ lam₂ hl₁ hl₂ hXpos hρ hXmax hlog
  have hXρ : X / (Real.exp 2 * X) = Real.exp (-2) := by
    rw [div_mul_eq_div_div_swap, div_self hXpos.ne', Real.exp_neg, one_div]
  rw [hXρ, ← Real.exp_nat_mul] at key
  have hle : Real.exp ((K * L : ℕ) * -2) / 2 ≤ 1 := by
    have : Real.exp ((K * L : ℕ) * -2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ (K * L : ℕ) := Nat.cast_nonneg _
      linarith)
    linarith
  rw [min_eq_left hle] at key
  convert key using 3
  ring

end BakerLean.Laurent
