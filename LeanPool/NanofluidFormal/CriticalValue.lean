/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.ShiftedSelected

/-!
Proposition 5(2) of the paper, ODE part, for `F = ξ + S`:
* for `S ≥ 0` and `0 ≤ μ < 2` the selected solution exists and is positive on `[0, ∞)`
  (`prop5_positive`); the paper states positivity for `S = 0`;
* at `S = 0`, `μ = 2` (`q = 2ε`) the fast solution is `ξ e^{-εξ²/2}`, which vanishes at the wall:
  the selected problem has no solution and the truncations `H_L(L) = 0` diverge
  (`prop5_resonance_two`). With `prop5_S0_ge_one` and `Exact.selected_problem`, this shows that
  `μ = 2` is the first `μ ≥ 0` with `H_f(0) = 0`, i.e. the first resonance `q₁ = 2ε`.

The spectral statement of Proposition 4 (that the resonances are the Dirichlet eigenvalues of
`T = -d²/dξ² + V`) is not formalized; see `FORMALIZATION.md`.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Critical

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Exact Nanofluid.Shifted

/-- `H_ν(z) > 0` for `z ≥ 0` and `ν < 1`. -/
lemma hermiteH_pos_of_nonneg {ν z : ℝ} (hν : ν < 1) (hz : 0 ≤ z) : 0 < hermiteH ν z := by
  unfold hermiteH
  have h1 := M_pos (s := -ν) (by linarith) z
  have h2 := M_pos (s := 1 - ν) (by linarith) z
  exact div_pos (by nlinarith) (Gamma_pos_of_pos (by linarith))

/-- **Proposition 5(2), positivity.** For `F = ξ + S` with `S ≥ 0`, `ε > 0` and `0 ≤ μ < 2`, the
selected problem has a solution, and it is positive on `[0, ∞)`. -/
theorem prop5_positive {ε μ S : ℝ} (hε : 0 < ε) (hS : 0 ≤ S) (hμ0 : 0 ≤ μ) (hμ2 : μ < 2) :
    ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-μ)) ∧ ∀ ξ ∈ Ici (0 : ℝ), 0 < H ξ := by
  have hσ : 0 < √(ε / 2) := sqrt_pos.mpr (by positivity)
  rcases lt_or_ge μ 1 with hμ1 | hμ1
  · obtain ⟨H, H', hH, hH0, hHo, hform, -⟩ := prop5_selected (D := 1) (S := S) hε one_pos hμ0 hμ1
    refine ⟨H, H', hH, hH0, hHo, fun ξ _ => ?_⟩
    rw [hform ξ]
    exact div_pos (mul_pos (exp_pos _) (M_pos (by linarith) _)) (M_pos (by linarith) _)
  · have hne : hermiteH (μ - 1) (√(ε / 2) * S) ≠ 0 :=
      (hermiteH_pos_of_nonneg (by linarith) (mul_nonneg hσ.le hS)).ne'
    obtain ⟨H, H', hH, hH0, hHo, hform, -⟩ :=
      (prop5_selected_ge_one (D := 1) (S := S) hε hμ1 hμ2).2 hne
    refine ⟨H, H', hH, hH0, hHo, fun ξ hξ => ?_⟩
    rw [hform ξ]
    have hz : 0 ≤ √(ε / 2) * (ξ + S) := mul_nonneg hσ.le (by linarith [mem_Ici.mp hξ])
    exact div_pos (mul_pos (exp_pos _) (hermiteH_pos_of_nonneg (by linarith) hz))
      (hermiteH_pos_of_nonneg (by linarith) (mul_nonneg hσ.le hS))

/-- For `μ = 2` and `F = ξ`, `ξ e^{-εξ²/2}` is a fast solution. -/
lemma fast_two {ε : ℝ} (hε : 0 < ε) :
    IsSol (fun ξ => ξ + 0) ε 2 (fun ξ => ξ * exp (-(ε / 2 * ξ ^ 2)))
      (fun ξ => (1 - ε * ξ ^ 2) * exp (-(ε / 2 * ξ ^ 2))) ∧
    (fun ξ => ξ * exp (-(ε / 2 * ξ ^ 2))) =o[atTop] fun ξ => (ξ + 0) ^ (-(2 : ℝ)) := by
  have hE : ∀ x, HasDerivAt (fun ξ => exp (-(ε / 2 * ξ ^ 2)))
      (-(ε * x) * exp (-(ε / 2 * x ^ 2))) x := fun x => by
    have := ((hasDerivAt_pow 2 x).const_mul (ε / 2)).fun_neg.exp
    refine this.congr_deriv ?_
    simp; ring
  refine ⟨fun t _ => ⟨?_, ?_⟩, ?_⟩
  · exact (((hasDerivAt_id' t).fun_mul (hE t)).congr_deriv (by ring)).hasDerivWithinAt
  · have h := ((((hasDerivAt_pow 2 t).const_mul ε).const_sub 1).fun_mul (hE t))
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  · rw [isLittleO_iff_tendsto]
    simp only [add_zero]
    have hdom := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (ε / 2) (by positivity)
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun ξ hξ => ?_⟩)
      (eventually_atTop.mpr ⟨1, fun ξ hξ => ?_⟩) hdom
    · have : (0 : ℝ) < ξ := by linarith
      positivity
    · have hξ0 : (0 : ℝ) < ξ := by linarith
      have e : ξ ^ (2 : ℝ) * (ξ * exp (-(ε / 2 * ξ ^ 2))) = ξ ^ (3 : ℝ) * exp (-(ε / 2 * ξ ^ 2)) :=
          by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add_one hξ0.ne']; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      have : ξ ≤ ξ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ ε / 2)]

/-- **Proposition 5(2), the first resonance `μ_c = 2`.** For `F = ξ` and `μ = 2` (`q = 2ε`), the
fast solution `ξ e^{-εξ²/2}` vanishes at the wall. Hence the selected problem has no solution, and
the truncated problems `H_L(0) = 1`, `H_L(L) = 0` do not converge: `|H_L'(0)| → ∞`. -/
theorem prop5_resonance_two {ε : ℝ} (hε : 0 < ε) :
    (¬ ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε 2 H H' ∧ H 0 = 1 ∧
      H =o[atTop] fun ξ => (ξ + 0) ^ (-(2 : ℝ))) ∧
    ∀ M : ℝ, ∀ᶠ L in atTop, ∀ H H' : ℝ → ℝ,
      IsSolOn (fun ξ => ξ + 0) ε 2 L H H' → H 0 = 1 → H L = 0 → M ≤ |H' 0| := by
  obtain ⟨hf, hfo⟩ := fast_two hε
  have hfn : (0 : ℝ) * exp (-(ε / 2 * 0 ^ 2)) ≠ 0 ∨ (1 - ε * 0 ^ 2) * exp (-(ε / 2 * 0 ^ 2)) ≠ 0 :=
    Or.inr (by simp)
  have hf0 : (0 : ℝ) * exp (-(ε / 2 * 0 ^ 2)) = 0 := zero_mul _
  refine ⟨fun h => ?_, fun M => prop3_resonance (drift_linear 0) hε hf hfn hfo hf0 M⟩
  exact ((prop3_selected (drift_linear 0) hε hf hfn hfo).1.mp h) hf0

end Nanofluid.Critical
