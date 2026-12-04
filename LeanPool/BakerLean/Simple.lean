/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Refined

/-!
# A simple logarithmic sufficient condition for `hparam`

The hypothesis `hparam` of `Laurent.linearForm_lower_bound_refined` is a product of factorials,
products over `Fin K × Fin L` and powers. Here it is reduced to one explicit inequality between
real numbers (`Laurent.hparam_of_log`), at the cost of dropping the factorials
`(ρ+k)^k/k! ≤ (ρ+K)^k`, `X^k/k! ≤ X^k` and bounding `ν! ≤ ν^ν`.
Numerically (`scripts/feas3.py`) this costs a factor of about 1.5 in the final constant.
-/

@[expose] public section

open Finset Real

namespace BakerLean.Laurent

lemma sum_fin_val_cast (n : ℕ) : ∑ k : Fin n, (k.val : ℝ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Finset.sum_range_id_mul_two n
  have h' : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = n * (n - 1) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, h, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  push_cast at h'
  linarith

lemma pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp (n * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- The `Fin K × Fin L` product in `hparam` is at most
`exp (L K(K-1)/2 · log(ρ+K) + K L(L-1)/2 · tρ/b)`. -/
lemma prod_binom_exp_le (K L : ℕ) {ρ t b : ℝ} (hρ : 0 < ρ) :
    ∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
        Real.exp (i.2.val * t * ρ / b) ≤
      Real.exp (L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (t * ρ / b)) :=
          by
  have hρK : 0 < ρ + K := by positivity
  calc ∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
        Real.exp (i.2.val * t * ρ / b)
      ≤ ∏ i : Fin K × Fin L, Real.exp (i.1.val * Real.log (ρ + K) + i.2.val * (t * ρ / b)) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [Real.exp_add, ← pow_eq_exp_mul_log hρK, mul_div_assoc', ← mul_assoc]
        gcongr
        calc (ρ + i.1.val) ^ i.1.val / i.1.val.factorial ≤ (ρ + i.1.val) ^ i.1.val :=
              div_le_self (by positivity) (by exact_mod_cast i.1.val.factorial_pos)
          _ ≤ (ρ + K) ^ i.1.val := by gcongr; exact_mod_cast i.1.isLt.le
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_val_cast]
        ring

/-- The archimedean-free product in `hparam` is at most `exp (ν/2 · log ν + L K(K-1)/2 · log X)`. -/
lemma prod_sqrt_pow_le (K L : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) {X : ℝ} (hX : 0 < X) :
    ∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial) ≤
      Real.exp ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log X) := by
  have hν : (0 : ℝ) < K * L := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  calc ∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)
      ≤ ∏ i : Fin K × Fin L, Real.exp (Real.log (K * L) / 2 + i.1.val * Real.log X) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [Real.exp_add, ← pow_eq_exp_mul_log hX]
        gcongr
        · rw [← Real.log_sqrt hν.le, Real.exp_log (Real.sqrt_pos.mpr hν)]
        · exact div_le_self (by positivity) (by exact_mod_cast i.1.val.factorial_pos)
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_val_cast]
        ring

/-- **Logarithmic form of `hparam`.** With `ν = KL`, the hypothesis `hparam` of
`Laurent.linearForm_lower_bound_refined` follows from
`m₀ T + (D - m₀) A + (L-1) R_a ν log H₁ + (L-1) S_a ν log H₂ < 0`, where
`T = ν log 2 + ν log ν + L K(K-1)/2 · log(ρ+K) + K L(L-1)/2 · tρ/b - ν(ν-1)/2 · log(ρ/X)` and
`A = ν/2 · log ν + L K(K-1)/2 · log X`. -/
theorem hparam_of_log (K L D m₀ Ra Sa : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {t b X ρ H₁ H₂ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hlog : (m₀ : ℝ) * ((K * L : ℝ) * Real.log 2 + (K * L : ℝ) * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (t * ρ / b) -
          (K * L : ℝ) * (K * L - 1) / 2 * Real.log (ρ / X)) +
        ((D - m₀ : ℕ) : ℝ) * ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log
            X) +
        ((L - 1 : ℕ) : ℝ) * Ra * (K * L) * Real.log H₁ +
        ((L - 1 : ℕ) : ℝ) * Sa * (K * L) * Real.log H₂ < 0) :
    (2 ^ (K * L) * ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * t * ρ / b)) *
          (X / ρ) ^ ((K * L) * (K * L - 1) / 2))) ^ m₀ *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^ (D - m₀) *
      (H₁ ^ ((L - 1) * Ra * (K * L)) * H₂ ^ ((L - 1) * Sa * (K * L))) < 1 := by
  have hρ : 0 < ρ := hX.trans_le hXρ
  set ν := K * L with hνdef
  have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hνpos : (0 : ℝ) < ν := by exact_mod_cast hν1
  have hνcast : (ν : ℝ) = K * L := by simp [hνdef]
  -- the exponent `ν(ν-1)/2`
  have hN : ((ν * (ν - 1) / 2 : ℕ) : ℝ) = ν * (ν - 1) / 2 := by
    rw [← Nat.choose_two_right, Nat.cast_choose_two]
  -- the archimedean factor
  set T : ℝ := (ν : ℝ) * Real.log 2 + ν * Real.log ν +
      (L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (t * ρ / b)) +
      (ν * (ν - 1) / 2) * Real.log (X / ρ) with hT
  have h1 : 2 ^ ν * (ν.factorial *
      (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
        Real.exp (i.2.val * t * ρ / b)) * (X / ρ) ^ (ν * (ν - 1) / 2)) ≤ Real.exp T := by
    calc _ ≤ (2 : ℝ) ^ ν * ((ν : ℝ) ^ ν * Real.exp (L * (K * (K - 1) / 2) * Real.log (ρ + K) +
            K * (L * (L - 1) / 2) * (t * ρ / b)) * (X / ρ) ^ (ν * (ν - 1) / 2)) := by
          gcongr
          · exact_mod_cast ν.factorial_le_pow
          · exact prod_binom_exp_le K L hρ
      _ = Real.exp T := by
          rw [pow_eq_exp_mul_log two_pos, pow_eq_exp_mul_log hνpos,
            pow_eq_exp_mul_log (div_pos hX hρ), hN, hT]
          simp only [Real.exp_add]
          ring
  have h2 := prod_sqrt_pow_le K L hK hL hX
  have hH : H₁ ^ ((L - 1) * Ra * ν) * H₂ ^ ((L - 1) * Sa * ν) =
      Real.exp (((L - 1 : ℕ) : ℝ) * Ra * (K * L) * Real.log H₁ +
        ((L - 1 : ℕ) : ℝ) * Sa * (K * L) * Real.log H₂) := by
    rw [Real.exp_add, pow_eq_exp_mul_log hH₁, pow_eq_exp_mul_log hH₂]
    push_cast
    rw [hνcast]
  calc _ ≤ Real.exp T ^ m₀ * Real.exp ((K * L : ℝ) / 2 * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log X) ^ (D - m₀) *
        (H₁ ^ ((L - 1) * Ra * ν) * H₂ ^ ((L - 1) * Sa * ν)) := by
        gcongr
    _ < Real.exp 0 := by
        rw [hH, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_lt_exp.mpr
        have hlogXρ : Real.log (X / ρ) = - Real.log (ρ / X) := by
          rw [← Real.log_inv, inv_div]
        rw [hT, hlogXρ, hνcast]
        linarith
    _ = 1 := Real.exp_zero

open NumberField Height Complex in
/-- **Lower bound for the linear form, logarithmic hypothesis.**
  `Laurent.linearForm_lower_bound_refined`
with `hparam` replaced by the explicit real inequality of `Laurent.hparam_of_log`. -/
theorem linearForm_lower_bound_log {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂] [DecidableEq 𝕂]
    (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hb₂ : 0 < b₂)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hlog : (w₀.mult : ℝ) * ((K * L : ℝ) * Real.log 2 + (K * L : ℝ) * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (‖lam₁‖ * ρ / b₂) -
          (K * L : ℝ) * (K * L - 1) / 2 * Real.log (ρ / X)) +
        ((Module.finrank ℚ 𝕂 - w₀.mult : ℕ) : ℝ) *
          ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log X) +
        ((L - 1 : ℕ) : ℝ) * (R₁ + R₂ - 2 : ℕ) * (K * L) * Real.log (mulHeight₁ α₁) +
        ((L - 1 : ℕ) : ℝ) * (S₁ + S₂ - 2 : ℕ) * (K * L) * Real.log (mulHeight₁ α₂) < 0) :
    min ((X / ρ) ^ (K * L) / 2) 1 <
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) :=
  linearForm_lower_bound_refined K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2 w₀ lam₁ lam₂ hl₁ hl₂
    hX hXρ hXmax (hparam_of_log K L _ _ _ _ hK hL hX hXρ
      (zero_lt_one.trans_le (one_le_mulHeight₁ _)) (zero_lt_one.trans_le (one_le_mulHeight₁ _))
          hlog)

end BakerLean.Laurent
