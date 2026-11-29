/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.SelectedUniqueness

/-!
Proposition 3(2) for `F = ξ`, `S = 0`, `0 ≤ μ < 1`: finite-domain truncations converge to the
selected solution.

With `I(ξ) = ∫₀^ξ e^{-εt²/2}/H(t)² dt` (reduction of order, `H` the selected solution), the
truncated problem `H_L(0) = 1`, `H_L(L) = 0` has the solution `H_L = H (1 - I(ξ)/I(L))`,
and since `H ≤ e^{-εξ²/2}` gives `I(L) ≥ L → ∞`:
* `Nu_L = -D H_L'(0) = Nu_sel + D/I(L) → Nu_sel`;
* `H_L → H` and `H_L' → H'` uniformly on every `[0, X]`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real Asymptotics

namespace Nanofluid.Exact

/-- The reduction-of-order integral `I(ξ) = ∫₀^ξ e^{-σ²t²}/H(t)² dt`. -/
noncomputable def redI (H : ℝ → ℝ) (σ ξ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ξ, exp (-(σ ^ 2 * t ^ 2)) / H t ^ 2

/-- The truncated solution `H_L = H (1 - I(ξ)/I(L))`. -/
noncomputable def truncSol (H : ℝ → ℝ) (σ L ξ : ℝ) : ℝ := H ξ * (1 - redI H σ ξ / redI H σ L)

/-- Its derivative. -/
noncomputable def truncSol' (H H' : ℝ → ℝ) (σ L ξ : ℝ) : ℝ :=
  H' ξ * (1 - redI H σ ξ / redI H σ L) - exp (-(σ ^ 2 * ξ ^ 2)) / H ξ / redI H σ L

section
variable {H H' H'' : ℝ → ℝ} {σ μ : ℝ}

lemma hasDerivAt_redI (hH : ∀ ξ, HasDerivAt H (H' ξ) ξ) (hpos : ∀ ξ, 0 < H ξ) (ξ : ℝ) :
    HasDerivAt (redI H σ) (exp (-(σ ^ 2 * ξ ^ 2)) / H ξ ^ 2) ξ := by
  have hc : Continuous H := continuous_iff_continuousAt.2 fun x => (hH x).continuousAt
  have hcont : Continuous fun t => exp (-(σ ^ 2 * t ^ 2)) / H t ^ 2 :=
    (by fun_prop : Continuous fun t : ℝ => exp (-(σ ^ 2 * t ^ 2))).div (hc.pow 2)
      fun t => (pow_pos (hpos t) 2).ne'
  exact (hcont.integral_hasStrictDerivAt 0 ξ).hasDerivAt

lemma redI_ge (hH : ∀ ξ, HasDerivAt H (H' ξ) ξ) (hpos : ∀ ξ, 0 < H ξ)
    (hle : ∀ ξ, 0 ≤ ξ → H ξ ≤ exp (-(σ ^ 2 * ξ ^ 2))) {L : ℝ} (hL : 0 ≤ L) : L ≤ redI H σ L := by
  have hc : Continuous H := continuous_iff_continuousAt.2 fun x => (hH x).continuousAt
  have hcont : Continuous fun t => exp (-(σ ^ 2 * t ^ 2)) / H t ^ 2 :=
    (by fun_prop : Continuous fun t : ℝ => exp (-(σ ^ 2 * t ^ 2))).div (hc.pow 2)
      fun t => (pow_pos (hpos t) 2).ne'
  have h := intervalIntegral.integral_mono_on hL (continuous_const.intervalIntegrable (μ := volume)
      0 L)
    (hcont.intervalIntegrable 0 L) (fun t ht => by
      have hH := hpos t
      have hb := hle t ht.1
      have hE := exp_pos (-(σ ^ 2 * t ^ 2))
      rw [le_div_iff₀ (by positivity)]
      have h1 : H t ^ 2 ≤ exp (-(σ ^ 2 * t ^ 2)) ^ 2 := pow_le_pow_left₀ hH.le hb 2
      have h2 : exp (-(σ ^ 2 * t ^ 2)) ^ 2 ≤ exp (-(σ ^ 2 * t ^ 2)) := by
        have : exp (-(σ ^ 2 * t ^ 2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ])
        nlinarith
      linarith : ∀ t ∈ Icc 0 L, (1 : ℝ) ≤ exp (-(σ ^ 2 * t ^ 2)) / H t ^ 2)
  simpa [redI] using h

/-- The truncated function solves the equation and has the right boundary values. -/
theorem truncSol_spec (hH : ∀ ξ, HasDerivAt H (H' ξ) ξ) (hH' : ∀ ξ, HasDerivAt H' (H'' ξ) ξ)
    (hode : ∀ ξ, H'' ξ + 2 * σ ^ 2 * ξ * H' ξ + μ * (2 * σ ^ 2) * H ξ = 0) (hpos : ∀ ξ, 0 < H ξ)
    (hH0 : H 0 = 1) {L : ℝ} (hIL : redI H σ L ≠ 0) :
    truncSol H σ L 0 = 1 ∧ truncSol H σ L L = 0 ∧
    ∀ ξ, HasDerivAt (truncSol H σ L) (truncSol' H H' σ L ξ) ξ ∧
      ∃ T'' : ℝ, HasDerivAt (truncSol' H H' σ L) T'' ξ ∧
        T'' + 2 * σ ^ 2 * ξ * truncSol' H H' σ L ξ + μ * (2 * σ ^ 2) * truncSol H σ L ξ = 0 := by
  refine ⟨by simp [truncSol, redI, hH0], by simp [truncSol, div_self hIL], fun ξ => ⟨?_, ?_⟩⟩
  · have hHξ := (hpos ξ).ne'
    have h := (hH ξ).fun_mul (((hasDerivAt_redI (σ := σ) hH hpos ξ).div_const (redI H σ
        L)).const_sub 1)
    refine h.congr_deriv ?_
    simp only [truncSol']; field_simp; ring
  · have hHξ := (hpos ξ).ne'
    have hE : HasDerivAt (fun ξ : ℝ => exp (-(σ ^ 2 * ξ ^ 2)))
        (exp (-(σ ^ 2 * ξ ^ 2)) * -(σ ^ 2 * (2 * ξ))) ξ := by
      have := ((hasDerivAt_pow 2 ξ).const_mul (σ ^ 2)).fun_neg.exp
      refine this.congr_deriv ?_; push_cast; ring
    have h := ((hH' ξ).fun_mul (((hasDerivAt_redI (σ := σ) hH hpos ξ).div_const
      (redI H σ L)).const_sub 1)).fun_sub ((hE.div (hH ξ) hHξ).div_const (redI H σ L))
    refine ⟨_, h, ?_⟩
    have e : H'' ξ = -(2 * σ ^ 2 * ξ * H' ξ) - μ * (2 * σ ^ 2) * H ξ := by linarith [hode ξ]
    simp only [truncSol', truncSol]
    rw [e]
    field_simp
    ring
end

/-- **Proposition 3(2), `F = ξ`, `S = 0`, `0 ≤ μ < 1`.** For every `L > 0` the truncated problem
`H_L(0) = 1`, `H_L(L) = 0` has the explicit solution `H_L = H(1 - I(ξ)/I(L))`, its Nusselt number
    converges
to the selected one, `-D H_L'(0) → -D H'(0) = NuStar c D μ`, and `H_L → H`, `H_L' → H'`
uniformly on every `[0, X]`. -/
theorem truncation_converges {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ H H' : ℝ → ℝ, -D * H' 0 = NuStar c D μ ∧ ∃ HL HL' : ℝ → ℝ → ℝ,
      (∀ L, 0 < L → HL L 0 = 1 ∧ HL L L = 0 ∧
        ∀ ξ, HasDerivAt (HL L) (HL' L ξ) ξ ∧ ∃ T'' : ℝ, HasDerivAt (HL' L) T'' ξ ∧
          T'' + c / D * ξ * HL' L ξ + μ * (c / D) * HL L ξ = 0) ∧
      Tendsto (fun L => -D * HL' L 0) atTop (𝓝 (NuStar c D μ)) ∧
      (∀ X δ, 0 < δ → ∀ᶠ L in atTop, ∀ ξ ∈ Icc 0 X,
        |HL L ξ - H ξ| ≤ δ ∧ |HL' L ξ - H' ξ| ≤ δ) := by
  obtain ⟨H, H', H'', h0, hsol, hpos, hle, -, hnu, -⟩ := selected_solution hc hD hμ0 hμ1
  set σ := √(c / D / 2) with hσdef
  have hσ2 : σ ^ 2 = c / D / 2 := sq_sqrt (by positivity)
  have hcD : c / D = 2 * σ ^ 2 := by rw [hσ2]; ring
  have hH : ∀ ξ, HasDerivAt H (H' ξ) ξ := fun ξ => (hsol ξ).1
  have hH' : ∀ ξ, HasDerivAt H' (H'' ξ) ξ := fun ξ => (hsol ξ).2.1
  have hode : ∀ ξ, H'' ξ + 2 * σ ^ 2 * ξ * H' ξ + μ * (2 * σ ^ 2) * H ξ = 0 := fun ξ => by
    have := (hsol ξ).2.2; rw [hcD] at this; linarith
  have hle' : ∀ ξ, 0 ≤ ξ → H ξ ≤ exp (-(σ ^ 2 * ξ ^ 2)) := fun ξ hξ => by
    have := hle ξ hξ
    rwa [show -(c / D) * ξ ^ 2 / 2 = -(σ ^ 2 * ξ ^ 2) by rw [hσ2]; ring] at this
  have hIge : ∀ L, 0 ≤ L → L ≤ redI H σ L := fun L hL => redI_ge hH hpos hle' hL
  have hIpos : ∀ L, 0 < L → redI H σ L ≠ 0 := fun L hL => (lt_of_lt_of_le hL (hIge L hL.le)).ne'
  have hItop : Tendsto (redI H σ) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun L hL => hIge L hL⟩) tendsto_id
  have hinv : Tendsto (fun L => (redI H σ L)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hItop
  refine ⟨H, H', hnu, truncSol H σ, truncSol' H H' σ, fun L hL => ?_, ?_, fun X δ hδ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := truncSol_spec hH hH' hode hpos h0 (hIpos L hL)
    refine ⟨h1, h2, fun ξ => ⟨(h3 ξ).1, ?_⟩⟩
    obtain ⟨T, hT, hTode⟩ := (h3 ξ).2
    exact ⟨T, hT, by rw [hcD]; linarith⟩
  · -- `-D H_L'(0) = -D H'(0) + D/I(L)`
    have e : ∀ L, -D * truncSol' H H' σ L 0 = -D * H' 0 + D * (redI H σ L)⁻¹ := fun L => by
      simp [truncSol', redI, h0]; ring
    have := (tendsto_const_nhds (x := -D * H' 0)).add (hinv.const_mul D)
    rw [mul_zero, add_zero] at this
    have h2 := this.congr fun L => (e L).symm
    rwa [hnu] at h2
  · -- uniform convergence on `[0, X]`
    have hc1 : ContinuousOn (fun ξ => H ξ * redI H σ ξ) (Icc 0 X) := fun ξ _ =>
      ((hH ξ).continuousAt.mul (hasDerivAt_redI (σ := σ) hH hpos ξ).continuousAt).continuousWithinAt
    have hc2 : ContinuousOn (fun ξ => H' ξ * redI H σ ξ + exp (-(σ ^ 2 * ξ ^ 2)) / H ξ) (Icc 0 X) :=
      fun ξ _ => (((hH' ξ).continuousAt.mul (hasDerivAt_redI (σ := σ) hH hpos ξ).continuousAt).add
        ((by fun_prop : Continuous fun ξ : ℝ => exp (-(σ ^ 2 * ξ ^ 2))).continuousAt.div
          (hH ξ).continuousAt (hpos ξ).ne')).continuousWithinAt
    obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
    obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    set B := max (max B1 B2) 1 with hB
    have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hev := (hinv.eventually (Metric.ball_mem_nhds 0 (show 0 < δ / B by positivity))).and
      (eventually_gt_atTop 0)
    filter_upwards [hev] with L ⟨hL1, hL2⟩ ξ hξ
    have hIL := hIpos L hL2
    have hIL0 : 0 < redI H σ L := lt_of_lt_of_le hL2 (hIge L hL2.le)
    have hsmall : (redI H σ L)⁻¹ ≤ δ / B := by
      have := hL1
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hIL0)] at this
      exact this.le
    have hb1 : |H ξ * redI H σ ξ| ≤ B := by
      have := hB1 ξ hξ; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hb2 : |H' ξ * redI H σ ξ + exp (-(σ ^ 2 * ξ ^ 2)) / H ξ| ≤ B := by
      have := hB2 ξ hξ; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    have e1 : truncSol H σ L ξ - H ξ = -(H ξ * redI H σ ξ) * (redI H σ L)⁻¹ := by
      simp only [truncSol]; field_simp; ring
    have e2 : truncSol' H H' σ L ξ - H' ξ =
        -(H' ξ * redI H σ ξ + exp (-(σ ^ 2 * ξ ^ 2)) / H ξ) * (redI H σ L)⁻¹ := by
      simp only [truncSol']; field_simp; ring
    have hinvpos : 0 ≤ (redI H σ L)⁻¹ := (inv_pos.mpr hIL0).le
    constructor
    · rw [e1, abs_mul, abs_neg, abs_of_nonneg hinvpos]
      calc |H ξ * redI H σ ξ| * (redI H σ L)⁻¹ ≤ B * (δ / B) :=
            mul_le_mul hb1 hsmall hinvpos hBpos.le
        _ = δ := by field_simp
    · rw [e2, abs_mul, abs_neg, abs_of_nonneg hinvpos]
      calc |H' ξ * redI H σ ξ + exp (-(σ ^ 2 * ξ ^ 2)) / H ξ| * (redI H σ L)⁻¹ ≤ B * (δ / B) :=
            mul_le_mul hb2 hsmall hinvpos hBpos.le
        _ = δ := by field_simp

end Nanofluid.Exact
