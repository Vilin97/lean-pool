/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.HeatKernel

/-!
# Remark (constant drift): the cold start-up converges to the fast mode for `q < b²/4`

For a constant drift the start-up problem is `H_t = H'' + bH' + qH`, `H(t, 0) = 1`, `H(0, ξ) = 0`,
with `b > 0`. The substitution `H = e^{-bξ/2} e^{-(b²/4 - q)t} v` turns the equation into the heat
equation `v_t = v_ξξ` on the half-line, with the Dirichlet condition at `ξ = 0` unchanged. With
`s = √(b²/4 - q)` the fast mode is `H_f = e^{-(b/2 + s)ξ}`, and the deviation `H - H_f` is
`e^{-bξ/2} e^{-s²t} heatDir g t ξ` with `g = -e^{-sy}`.

* `constant_exists`: `H` is a classical solution of the start-up problem for `t > 0`, with
  `H(t, 0) = 1` and `H(t, ξ) → 0` as `t → 0⁺` for `ξ > 0`.
* `constant_rate` (**Remark, constant drift**): for `q < b²/4`,
  `|H(t, ξ) - H_f(ξ)| ≤ C ξ e^{-bξ/2} e^{-(b²/4 - q)t}` for `t ≥ 1` and `ξ ≥ 0`. So the cold
      start-up
  converges exponentially to the fast mode, which is the solution selected by suppressing the slow
  mode.
-/

@[expose] public section

open Filter Topology Set Real MeasureTheory

namespace Nanofluid.ConstantDrift

open Nanofluid.Heat

variable {b q : ℝ}

/-- `s = √(b²/4 - q)`. -/
noncomputable def sr (b q : ℝ) : ℝ := √(b ^ 2 / 4 - q)

/-- The initial value of the transformed deviation, `g(y) = -e^{-s y}` for `y ≥ 0`. -/
noncomputable def gc (b q : ℝ) (y : ℝ) : ℝ := -exp (-(sr b q * max y 0))

/-- The fast mode `H_f(ξ) = e^{-(b/2 + s)ξ}`. -/
noncomputable def Hf (b q : ℝ) (ξ : ℝ) : ℝ := exp (-((b / 2 + sr b q) * ξ))

/-- The weight `P(t, ξ) = e^{-bξ/2} e^{-(b²/4 - q)t}`. -/
noncomputable def P (b q : ℝ) (t ξ : ℝ) : ℝ := exp (-(b / 2 * ξ)) * exp (-((b ^ 2 / 4 - q) * t))

/-- The explicit start-up solution `H = H_f + P · heatDir g`. -/
noncomputable def Hc (b q : ℝ) (t ξ : ℝ) : ℝ := Hf b q ξ + P b q t ξ * heatDir (gc b q) t ξ

lemma continuous_gc : Continuous (gc b q) := by unfold gc; fun_prop

lemma abs_gc_le (y : ℝ) : |gc b q y| ≤ 1 := by
  have hs : 0 ≤ sr b q := sqrt_nonneg _
  rw [gc, abs_neg, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (le_max_right _ _)))

lemma sr_sq (hq : q ≤ b ^ 2 / 4) : sr b q ^ 2 = b ^ 2 / 4 - q := sq_sqrt (by linarith)

lemma integrableOn_gc (hq : q < b ^ 2 / 4) :
    IntegrableOn (fun y => y * gc b q y) (Ioi 0) := by
  have hs : 0 < sr b q := sqrt_pos.mpr (by linarith)
  have hi := (exp_neg_integrableOn_Ioi 0 (half_pos hs)).const_mul (2 / sr b q)
  refine hi.mono' ((continuous_id.mul continuous_gc).aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  rw [Real.norm_eq_abs, gc, max_eq_left hy'.le, mul_neg, abs_neg, abs_mul, abs_of_pos hy',
    abs_of_pos (exp_pos _)]
  -- `y e^{-sy} = (y e^{-sy/2}) e^{-sy/2} ≤ (2/s) e^{-sy/2}`
  have hu := add_one_le_exp (sr b q / 2 * y)
  have hsplit : exp (-(sr b q * y)) = exp (-(sr b q / 2) * y) * exp (-(sr b q / 2 * y)) := by
    rw [← exp_add]; ring_nf
  have hyb : y * exp (-(sr b q / 2 * y)) ≤ 2 / sr b q := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hs]
    nlinarith
  calc y * exp (-(sr b q * y)) = (y * exp (-(sr b q / 2 * y))) * exp (-(sr b q / 2) * y) := by
        rw [hsplit]; ring
    _ ≤ 2 / sr b q * exp (-(sr b q / 2) * y) :=
        mul_le_mul_of_nonneg_right hyb (exp_pos _).le

/-- **Existence for the constant-drift start-up problem.** For `q ≤ b²/4`, `H = Hc` solves
`H_t = H'' + bH' + qH` for `t > 0`, with `H(t, 0) = 1` and `H(t, ξ) → 0` as `t → 0⁺` for `ξ > 0`. -/
theorem constant_exists (hq : q ≤ b ^ 2 / 4) :
    (∀ t, 0 < t → ∀ ξ : ℝ,
      HasDerivAt (Hc b q t)
        (-(b / 2 + sr b q) * Hf b q ξ + P b q t ξ * ((∫ y in Ioi 0, Dx t ξ y * gc b q y) -
          b / 2 * heatDir (gc b q) t ξ)) ξ ∧
      HasDerivAt (fun ξ => -(b / 2 + sr b q) * Hf b q ξ + P b q t ξ *
          ((∫ y in Ioi 0, Dx t ξ y * gc b q y) - b / 2 * heatDir (gc b q) t ξ))
        ((b / 2 + sr b q) ^ 2 * Hf b q ξ + P b q t ξ * ((∫ y in Ioi 0, Dxx t ξ y * gc b q y) -
          b * (∫ y in Ioi 0, Dx t ξ y * gc b q y) + b ^ 2 / 4 * heatDir (gc b q) t ξ)) ξ ∧
      HasDerivAt (fun s => Hc b q s ξ)
        (P b q t ξ * ((∫ y in Ioi 0, Dxx t ξ y * gc b q y) -
          (b ^ 2 / 4 - q) * heatDir (gc b q) t ξ)) t ∧
      P b q t ξ * ((∫ y in Ioi 0, Dxx t ξ y * gc b q y) - (b ^ 2 / 4 - q) * heatDir (gc b q) t ξ) =
        ((b / 2 + sr b q) ^ 2 * Hf b q ξ + P b q t ξ * ((∫ y in Ioi 0, Dxx t ξ y * gc b q y) -
          b * (∫ y in Ioi 0, Dx t ξ y * gc b q y) + b ^ 2 / 4 * heatDir (gc b q) t ξ)) +
        b * (-(b / 2 + sr b q) * Hf b q ξ + P b q t ξ * ((∫ y in Ioi 0, Dx t ξ y * gc b q y) -
          b / 2 * heatDir (gc b q) t ξ)) + q * Hc b q t ξ) ∧
    (∀ t, 0 < t → Hc b q t 0 = 1) ∧
    (∀ ξ, 0 < ξ → Tendsto (fun t => Hc b q t ξ) (𝓝[>] 0) (𝓝 0)) := by
  have hM : ∀ y, 0 ≤ y → |gc b q y| ≤ 1 := fun y _ => abs_gc_le y
  have hgc := continuous_gc (b := b) (q := q)
  have hHf : ∀ ξ, HasDerivAt (Hf b q) (-(b / 2 + sr b q) * Hf b q ξ) ξ := fun ξ => by
    have := ((hasDerivAt_id ξ).const_mul (b / 2 + sr b q)).neg.exp
    exact this.congr_deriv (by simp [Hf]; ring)
  have hPx : ∀ t ξ, HasDerivAt (fun ξ => P b q t ξ) (-(b / 2) * P b q t ξ) ξ := fun t ξ => by
    have := (((hasDerivAt_id ξ).const_mul (b / 2)).neg.exp).mul_const
      (exp (-((b ^ 2 / 4 - q) * t)))
    exact this.congr_deriv (by simp [P]; ring)
  have hPt : ∀ t ξ, HasDerivAt (fun t => P b q t ξ) (-(b ^ 2 / 4 - q) * P b q t ξ) t := fun t ξ =>
      by
    have := (((hasDerivAt_id t).const_mul (b ^ 2 / 4 - q)).neg.exp).const_mul
      (exp (-(b / 2 * ξ)))
    exact this.congr_deriv (by simp [P]; ring)
  refine ⟨fun t ht ξ => ⟨?_, ?_, ?_, ?_⟩, fun t ht => ?_, fun ξ hξ => ?_⟩
  · exact ((hHf ξ).add ((hPx t ξ).mul (hasDerivAt_heatDir_x hgc hM ht ξ))).congr_deriv
      (by ring)
  · have h1 := (hHf ξ).const_mul (-(b / 2 + sr b q))
    have h2 := (hPx t ξ).mul ((hasDerivAt_heatDir_xx hgc hM ht ξ).sub
      ((hasDerivAt_heatDir_x hgc hM ht ξ).const_mul (b / 2)))
    exact (h1.add h2).congr_deriv (by simp only [Pi.sub_apply]; ring)
  · have h := (hPt t ξ).mul (hasDerivAt_heatDir_t hgc hM ht ξ)
    exact (h.const_add (Hf b q ξ)).congr_deriv (by ring)
  · have hr : (b / 2 + sr b q) ^ 2 - b * (b / 2 + sr b q) + q = 0 := by
      have := sr_sq hq; nlinarith
    simp only [Hc]
    linear_combination (Hf b q ξ) * hr + (-2 * Hf b q ξ) * sr_sq hq
  · simp [Hc, Hf, heatDir_zero]
  · have hv := tendsto_heatDir_trace hgc hM hξ (tendsto_id (x := 𝓝[>] (0 : ℝ)))
      (tendsto_const_nhds (x := ξ))
    have hP : Tendsto (fun t => P b q t ξ) (𝓝[>] (0 : ℝ)) (𝓝 (exp (-(b / 2 * ξ)))) := by
      have hc : Continuous fun t => P b q t ξ := by unfold P; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [P] using this
    have h := tendsto_const_nhds (x := Hf b q ξ) |>.add (hP.mul hv)
    have hval : Hf b q ξ + exp (-(b / 2 * ξ)) * gc b q ξ = 0 := by
      rw [Hf, gc, max_eq_left hξ.le, mul_neg, ← exp_add]; ring_nf
    rw [hval] at h
    exact h

/-- **Remark (constant drift), convergence.** For `0 < b` and `q < b²/4`, the cold start-up
converges exponentially to the fast mode: `|H(t, ξ) - H_f(ξ)| ≤ C ξ e^{-bξ/2} e^{-(b²/4 - q)t}` for
`t ≥ 1` and `ξ ≥ 0`. -/
theorem constant_rate (hq : q < b ^ 2 / 4) :
    ∃ C, ∀ t, 1 ≤ t → ∀ ξ, 0 ≤ ξ →
      |Hc b q t ξ - Hf b q ξ| ≤ C * ξ * exp (-(b / 2 * ξ)) * exp (-((b ^ 2 / 4 - q) * t)) := by
  have hg1 := integrableOn_gc hq
  set M₁ := ∫ y in Ioi 0, |y * gc b q y| with hM₁
  have hM₁0 : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun y _ => abs_nonneg _
  refine ⟨A 1 * M₁, fun t ht ξ hξ => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hU := abs_heatDir_le hg1 ht0 hξ
  have hA : A t * (ξ / t) ≤ A 1 * ξ := by
    have h1 := A_anti one_pos ht
    have h2 : ξ / t ≤ ξ := div_le_self hξ ht
    exact mul_le_mul h1 h2 (by positivity) (A_pos one_pos).le
  rw [Hc, add_sub_cancel_left, abs_mul, P, abs_mul, abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _)]
  calc exp (-(b / 2 * ξ)) * exp (-((b ^ 2 / 4 - q) * t)) * |heatDir (gc b q) t ξ|
      ≤ exp (-(b / 2 * ξ)) * exp (-((b ^ 2 / 4 - q) * t)) * (A 1 * ξ * M₁) := by
        refine mul_le_mul_of_nonneg_left (hU.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hA hM₁0
    _ = A 1 * M₁ * ξ * exp (-(b / 2 * ξ)) * exp (-((b ^ 2 / 4 - q) * t)) := by ring

end Nanofluid.ConstantDrift
