/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.StartupSpectral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Prop. 5(2): the value `Nu_* = 1.434` at `μ = 5/2`, `ε = D = 1`

Prop. 5(2) notes that for `μ > 2` the selected solution changes sign "although `Nu_*` may be
    positive
(e.g. `Nu_* = 1.434` at `μ = 2.5`, `ε = D = 1`)". This file proves `1.4338 < Nu_* < 1.4342`.

* `NuStar_five_halves_eq`: `Nu_* = √2 Γ(-1/4)/Γ(-3/4) = 6π/Γ(1/4)²`, by the recurrence and the
  reflection formula.
* `Gamma_quarter_bounds`: `3.62533 < Γ(1/4) < 3.62576`, from the log-convexity bounds of the
  Bohr–Mollerup theory: `Γ(n)(n-1)^x ≤ Γ(n + x) ≤ Γ(n) n^x` for `0 < x ≤ 1`, with
  `n = 2401 = 7⁴`, `x = 1/4`. The remaining inequalities between integers of about 7000 digits are
  checked by kernel evaluation (`decide +kernel`; the compiled evaluator is not used).
* `prop5_example`: at `ε = D = 1`, `μ = 5/2`, the selected solution exists, takes negative values,
  and has Nusselt number `-H_sel'(0) ∈ (1.4338, 1.4342)`.
-/

@[expose] public section

open Real Finset

namespace Nanofluid.NuNumeric

/-- `qprod n = 1 · 5 · 9 ⋯ (4n - 3)`. -/
def qprod : ℕ → ℕ
  | 0 => 1
  | k + 1 => qprod k * (4 * k + 1)

lemma qprod_pos (n : ℕ) : 0 < qprod n := by
  induction n with
  | zero => simp [qprod]
  | succ k ih => rw [qprod]; positivity

lemma prod_quarter (n : ℕ) : ∏ m ∈ range n, ((1 : ℝ) / 4 + m) = (qprod n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp [qprod]
  | succ k ih =>
    rw [prod_range_succ, ih, qprod]
    push_cast
    field_simp
    ring

lemma Gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Gamma (x + n) = Gamma x * ∏ m ∈ range n, (x + m) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity : x + k ≠ 0)]
    ring

lemma log_Gamma_feq : ∀ {y : ℝ}, 0 < y → (log ∘ Gamma) (y + 1) = (log ∘ Gamma) y + log y :=
  fun {y} hy => by
    simp only [Function.comp_apply]
    rw [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm]

/-- **Bounds for `Γ(1/4)`.** With `N = 2400!` and `Q = 1 · 5 ⋯ 9601`,
`0.69992 · N 4^{2401}/Q ≤ Γ(1/4) ≤ 7 N 4^{2401}/Q`. -/
theorem Gamma_quarter_bounds :
    (69992 / 10000 : ℝ) * (Nat.factorial 2400 : ℝ) * 4 ^ 2401 ≤ Gamma (1 / 4) * qprod 2401 ∧
    Gamma (1 / 4) * qprod 2401 ≤ 7 * (Nat.factorial 2400 : ℝ) * 4 ^ 2401 := by
  have hx : (0 : ℝ) < 1 / 4 := by norm_num
  have hup := BohrMollerup.f_add_nat_le convexOn_log_Gamma log_Gamma_feq (n := 2401)
    (by norm_num) hx (by norm_num)
  have hlo := BohrMollerup.f_add_nat_ge convexOn_log_Gamma log_Gamma_feq (n := 2401)
    (by norm_num) hx
  simp only [Function.comp_apply] at hup hlo
  have hn : ((2401 : ℕ):ℝ) = ((2400 : ℕ):ℝ) + 1 := by push_cast; norm_num
  have hG : Gamma ((2401 : ℕ):ℝ) = (Nat.factorial 2400 : ℝ) := by
    rw [hn]; exact Gamma_nat_eq_factorial 2400
  have hGp : 0 < Gamma ((2401 : ℕ):ℝ) := Gamma_pos_of_pos (by norm_num)
  have hpos : 0 < Gamma (((2401 : ℕ):ℝ) + 1 / 4) := Gamma_pos_of_pos (by positivity)
  have h7 : exp (1 / 4 * log ((2401 : ℕ):ℝ)) = 7 := by
    rw [show ((2401 : ℕ):ℝ) = 7 ^ 4 by norm_num, log_pow]
    rw [show (1 : ℝ) / 4 * ((4 : ℕ) * log 7) = log 7 by push_cast; ring, exp_log (by norm_num)]
  have hup' : Gamma (((2401 : ℕ):ℝ) + 1 / 4) ≤ Gamma ((2401 : ℕ):ℝ) * 7 := by
    calc Gamma (((2401 : ℕ):ℝ) + 1 / 4) = exp (log (Gamma (((2401 : ℕ):ℝ) + 1 / 4))) :=
          (exp_log hpos).symm
      _ ≤ exp (log (Gamma ((2401 : ℕ):ℝ)) + 1 / 4 * log ((2401 : ℕ):ℝ)) := exp_le_exp.mpr hup
      _ = Gamma ((2401 : ℕ):ℝ) * 7 := by rw [exp_add, exp_log hGp, h7]
  have hr : (69992 / 10000 : ℝ) ≤ exp (1 / 4 * log (((2401 : ℕ):ℝ) - 1)) := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 69992 / 10000)]
    refine exp_le_exp.mpr ?_
    have h4 : (69992 / 10000 : ℝ) ^ 4 ≤ ((2401 : ℕ):ℝ) - 1 := by norm_num
    have := log_le_log (by positivity) h4
    rw [log_pow] at this
    push_cast at this
    linarith
  have hlo' : Gamma ((2401 : ℕ):ℝ) * (69992 / 10000) ≤ Gamma (((2401 : ℕ):ℝ) + 1 / 4) := by
    calc Gamma ((2401 : ℕ):ℝ) * (69992 / 10000)
        ≤ Gamma ((2401 : ℕ):ℝ) * exp (1 / 4 * log (((2401 : ℕ):ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hr hGp.le
      _ = exp (log (Gamma ((2401 : ℕ):ℝ)) + 1 / 4 * log (((2401 : ℕ):ℝ) - 1)) := by
          rw [exp_add, exp_log hGp]
      _ ≤ exp (log (Gamma (((2401 : ℕ):ℝ) + 1 / 4))) := exp_le_exp.mpr hlo
      _ = Gamma (((2401 : ℕ):ℝ) + 1 / 4) := exp_log hpos
  have hprod := Gamma_add_nat hx 2401
  rw [prod_quarter, add_comm] at hprod
  rw [hprod, hG] at hup' hlo'
  have hP : (0 : ℝ) < 4 ^ 2401 := by positivity
  generalize (4 : ℝ) ^ 2401 = P at *
  generalize (Nat.factorial 2400 : ℝ) = N at *
  generalize (qprod 2401 : ℝ) = Q at *
  rw [mul_div_assoc', div_le_iff₀ hP] at hup'
  have hlo'' := mul_le_mul_of_nonneg_right hlo' hP.le
  rw [mul_assoc (Gamma (1 / 4)), div_mul_cancel₀ Q hP.ne'] at hlo''
  constructor <;> linarith

/-- The integer inequalities behind the numerical value, checked by kernel evaluation. -/
lemma key_upper : 14338 * (Nat.factorial 2400 * 7 * 4 ^ 2401) ^ 2 * 10 ^ 6 <
    6 * 3141592 * qprod 2401 ^ 2 * 10 ^ 4 := by decide +kernel

lemma key_lower : 6 * 3141593 * qprod 2401 ^ 2 * 10 ^ 12 <
    14342 * (Nat.factorial 2400 * 69992 * 4 ^ 2401) ^ 2 * 10 ^ 6 := by decide +kernel

/-- `Nu_* = √2 Γ(-1/4)/Γ(-3/4) = 6π/Γ(1/4)²` at `c = D = 1`, `μ = 5/2`. -/
theorem NuStar_five_halves_eq :
    Nanofluid.Exact.NuStar 1 1 (5 / 2) = 6 * π / Gamma (1 / 4) ^ 2 := by
  have h1 : Gamma (3 / 4) = (-1 / 4) * Gamma (-1 / 4) := by
    rw [show (3 / 4 : ℝ) = -1 / 4 + 1 by norm_num]; exact Gamma_add_one (by norm_num)
  have h2 : Gamma (1 / 4) = (-3 / 4) * Gamma (-3 / 4) := by
    rw [show (1 / 4 : ℝ) = -3 / 4 + 1 by norm_num]; exact Gamma_add_one (by norm_num)
  have hrefl := Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    sin_pi_div_four] at hrefl
  have hg : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hm1 : Gamma (-1 / 4) = -4 * Gamma (3 / 4) := by linarith
  have hm3 : Gamma (-3 / 4) = -(4 / 3) * Gamma (1 / 4) := by linarith
  rw [Nanofluid.Exact.NuStar, show (2 : ℝ) * 1 * 1 = 2 by norm_num,
    show (1 : ℝ) - 5 / 2 / 2 = -1 / 4 by norm_num, show ((1 : ℝ) - 5 / 2) / 2 = -3 / 4 by norm_num,
    hm1, hm3]
  have h34 : Gamma (3 / 4) = √2 * π / Gamma (1 / 4) := by
    rw [eq_div_iff hg.ne']
    field_simp at hrefl
    have e : Gamma (1 / 4) * Gamma (3 / 4) * √2 * √2 = π * 2 * √2 := by rw [hrefl]
    rw [mul_assoc _ √2 √2, ← sq, hs] at e
    linarith [e]
  rw [h34]
  field_simp
  rw [hs]
  ring

/-- **`Nu_* = 1.434` at `μ = 5/2`, `ε = D = 1`.** -/
theorem NuStar_five_halves : 1.4338 < Nanofluid.Exact.NuStar 1 1 (5 / 2) ∧
    Nanofluid.Exact.NuStar 1 1 (5 / 2) < 1.4342 := by
  rw [NuStar_five_halves_eq]
  obtain ⟨hlo, hup⟩ := Gamma_quarter_bounds
  have hg : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  have hQ : (0 : ℝ) < qprod 2401 := by exact_mod_cast qprod_pos 2401
  have kU : (14338 : ℝ) * ((Nat.factorial 2400 : ℝ) * 7 * 4 ^ 2401) ^ 2 * 10 ^ 6 <
      6 * 3141592 * (qprod 2401 : ℝ) ^ 2 * 10 ^ 4 := by exact_mod_cast key_upper
  have kL : 6 * 3141593 * (qprod 2401 : ℝ) ^ 2 * 10 ^ 12 <
      14342 * ((Nat.factorial 2400 : ℝ) * 69992 * 4 ^ 2401) ^ 2 * 10 ^ 6 := by
    exact_mod_cast key_lower
  have hπ1 := pi_gt_d6
  have hπ2 := pi_lt_d6
  have hP : (0 : ℝ) < 4 ^ 2401 := by positivity
  have hN : (0 : ℝ) < Nat.factorial 2400 := by exact_mod_cast Nat.factorial_pos 2400
  generalize (4 : ℝ) ^ 2401 = P at *
  generalize (Nat.factorial 2400 : ℝ) = N at *
  generalize (qprod 2401 : ℝ) = Q at *
  generalize Gamma (1 / 4) = γ at *
  have hγQ : 0 < γ * Q := mul_pos hg hQ
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    -- `γ Q ≤ 7 N P`, so `1.4338 γ² < 6 · 3.141592 < 6π`
    have hsq : (γ * Q) ^ 2 ≤ (7 * N * P) ^ 2 := pow_le_pow_left₀ hγQ.le hup 2
    have : (14338 : ℝ) * (γ * Q) ^ 2 * 10 ^ 6 < 6 * 3141592 * Q ^ 2 * 10 ^ 4 := by
      nlinarith [hsq]
    have hQ2 : 0 < Q ^ 2 := by positivity
    have : 14338 * γ ^ 2 * 10 ^ 2 < 6 * 3141592 := by
      have e : (14338 : ℝ) * (γ * Q) ^ 2 * 10 ^ 6 = (14338 * γ ^ 2 * 10 ^ 2) * (Q ^ 2 * 10 ^ 4) :=
          by
        ring
      have e2 : (6 * 3141592 : ℝ) * Q ^ 2 * 10 ^ 4 = (6 * 3141592) * (Q ^ 2 * 10 ^ 4) := by ring
      rw [e, e2] at this
      exact lt_of_mul_lt_mul_right this (by positivity)
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    have hsq : (69992 / 10000 * N * P) ^ 2 ≤ (γ * Q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    have : 6 * 3141593 * Q ^ 2 * 10 ^ 12 < 14342 * (γ * Q * 10000) ^ 2 * 10 ^ 6 := by
      have e : (69992 / 10000 * N * P) ^ 2 * 10000 ^ 2 = (N * 69992 * P) ^ 2 := by ring
      nlinarith [hsq]
    have hQ2 : 0 < Q ^ 2 := by positivity
    have : 6 * 3141593 < 14342 * γ ^ 2 * 10 ^ 2 := by
      have e : (14342 : ℝ) * (γ * Q * 10000) ^ 2 * 10 ^ 6 =
          (14342 * γ ^ 2 * 10 ^ 2) * (Q ^ 2 * 10 ^ 12) := by ring
      have e2 : (6 * 3141593 : ℝ) * Q ^ 2 * 10 ^ 12 = (6 * 3141593) * (Q ^ 2 * 10 ^ 12) := by
        ring
      rw [e, e2] at this
      exact lt_of_mul_lt_mul_right this (by positivity)
    nlinarith

/-- **Prop. 5(2), the example.** At `ε = D = 1`, `μ = 5/2 > 2`, the selected solution exists and
takes negative values, yet its Nusselt number `Nu_* = -H_sel'(0)` is positive:
`1.4338 < Nu_* < 1.4342`. -/
theorem prop5_example :
    ∃ H H' : ℝ → ℝ, Nanofluid.SelectedGeneral.IsSol (fun ξ => ξ + 0) 1 (5 / 2) H H' ∧
      H 0 = 1 ∧ (H =o[Filter.atTop] fun ξ => (ξ + 0) ^ (-(5 / 2 : ℝ))) ∧
      (∃ ξ, 0 < ξ ∧ H ξ < 0) ∧ 1.4338 < -H' 0 ∧ -H' 0 < 1.4342 := by
  have hres : ∀ k : ℕ, (5 / 2 : ℝ) ≠ 2 * (k + 1) := by
    intro k h
    have h2 : (5 : ℝ) = 4 * ((k : ℝ) + 1) := by linarith
    have h3 : (5 : ℕ) = 4 * (k + 1) := by exact_mod_cast h2
    omega
  obtain ⟨H, H', hH, h0, ho, hNu, -⟩ :=
    (Nanofluid.HermiteAll.prop5_S0_all (c := 1) (D := 1) one_pos one_pos (by norm_num)).2 hres
  simp only [div_one] at hH hNu
  have hsign := (Nanofluid.Spectral.prop4_S0 (μ := 5 / 2) one_pos (by norm_num)).2.2
    (by norm_num) H H' hH h0 ho
  obtain ⟨h1, h2⟩ := NuStar_five_halves
  rw [← hNu] at h1 h2
  simp only [neg_mul, one_mul] at h1 h2
  exact ⟨H, H', hH, h0, ho, hsign, h1, h2⟩

end Nanofluid.NuNumeric
