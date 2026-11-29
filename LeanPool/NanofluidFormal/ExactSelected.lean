/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Consequences of the closed form of Proposition 5 for `S = 0` (`paper/main.tex`, Eq. (5.4)):

  `Nu*(μ) = √(2 A₅ Pr D) · Γ(1 - μ/2) / Γ((1 - μ)/2)`.

**Scope.** The derivation of this closed form from the selected boundary-value problem uses
Hermite functions `H_ν` of non-integer order, which are not available in Mathlib; it is *not*
formalized.  The closed form is taken here as a definition, and we formalize what the paper
deduces from it with the Gamma function alone: the sign structure in Proposition 5(2) and the
`S = 0` statements of Corollary 2.  At `μ = 1` the paper's value `Nu* = 0` is the value of the
entire function `1/Γ` at `0`; we prove it as a limit, so it does not rely on Mathlib's
convention `Γ(0) = 0`.
-/

@[expose] public section

open Filter Topology Real

namespace Nanofluid.Exact

/-- The closed-form selected Nusselt number for `S = 0`, with `c = A₅ Pr`. -/
noncomputable def NuStar (c D μ : ℝ) : ℝ := √(2 * c * D) * Gamma (1 - μ / 2) / Gamma ((1 - μ) / 2)

/-- `Γ` is negative on `(-1, 0)`. -/
lemma Gamma_neg_of_mem {s : ℝ} (h1 : -1 < s) (h2 : s < 0) : Gamma s < 0 := by
  have hpos : 0 < Gamma (s + 1) := Gamma_pos_of_pos (by linarith)
  rw [Gamma_add_one h2.ne] at hpos
  by_contra h
  push Not at h
  nlinarith

/-- `x ↦ 1/Γ(x)` is continuous on `ℝ` (restriction of the entire function `1/Γ`). -/
lemma continuous_inv_Gamma : Continuous fun x : ℝ => (Gamma x)⁻¹ := by
  have h : (fun x : ℝ => (Gamma x)⁻¹) = fun x : ℝ => ((Complex.Gamma (x : ℂ))⁻¹).re := by
    funext x
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)

/-- **Proposition 5(2), positive branch.** `Nu* > 0` for `μ < 1` (the paper states `0 ≤ μ < 1`;
the proof also covers heat absorption, `μ < 0`). -/
theorem NuStar_pos {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (h1 : μ < 1) :
    0 < NuStar c D μ := by
  unfold NuStar
  have : 0 < √(2 * c * D) := sqrt_pos.mpr (by positivity)
  exact div_pos (mul_pos this (Gamma_pos_of_pos (by linarith)))
    (Gamma_pos_of_pos (by linarith))

/-- **Proposition 5(2), negative branch.** `Nu* < 0` for `1 < μ < 2` (the interior is hotter than
the wall). -/
theorem NuStar_neg {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (h1 : 1 < μ) (h2 : μ < 2) :
    NuStar c D μ < 0 := by
  unfold NuStar
  have : 0 < √(2 * c * D) := sqrt_pos.mpr (by positivity)
  exact div_neg_of_pos_of_neg (mul_pos this (Gamma_pos_of_pos (by linarith)))
    (Gamma_neg_of_mem (by linarith) (by linarith))

/-- **Proposition 5(2), `μ = 1`.** `Nu* → 0` as `μ → 1` (and `Nu*` is continuous there). -/
theorem NuStar_tendsto_one (c D : ℝ) : Tendsto (NuStar c D) (𝓝 1) (𝓝 0) := by
  have hG : ContinuousAt (fun μ : ℝ => Gamma (1 - μ / 2)) 1 := by
    have hd : DifferentiableAt ℝ Gamma (1 - 1 / 2 : ℝ) := by
      refine differentiableAt_Gamma fun m h => ?_
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      norm_num at h; linarith
    exact ContinuousAt.comp (g := Gamma) (f := fun μ : ℝ => 1 - μ / 2) (x := 1)
      hd.continuousAt (by fun_prop)
  have hI : ContinuousAt (fun μ : ℝ => (Gamma ((1 - μ) / 2))⁻¹) 1 :=
    continuous_inv_Gamma.continuousAt.comp (by fun_prop)
  have hcont : ContinuousAt (fun μ => √(2 * c * D) * Gamma (1 - μ / 2) *
      (Gamma ((1 - μ) / 2))⁻¹) 1 := (continuousAt_const.mul hG).mul hI
  have := hcont.tendsto
  simp only [sub_self, zero_div, Gamma_zero, inv_zero, mul_zero] at this
  exact this

/-- **Corollary 2, `S = 0`, fixed dimensional heating coefficient.** At fixed `C` the parameter
`μ = C/(A₅ Pr)` does not depend on `A₆`, and
`∂ Nu*/∂A₆ = Nu*/(2D)`; in particular `∂ ln Nu*/∂ ln A₆ = A₆/(2D)` wherever `Nu* ≠ 0`. -/
theorem NuStar_hasDerivAt_fixedC {c Ra A₆ μ : ℝ} (hc : 0 < c) (hD : 0 < A₆ + Ra) :
    HasDerivAt (fun a => NuStar c (a + Ra) μ) (NuStar c (A₆ + Ra) μ / (2 * (A₆ + Ra))) A₆ := by
  set G := Gamma (1 - μ / 2) / Gamma ((1 - μ) / 2)
  have hfun : (fun a => NuStar c (a + Ra) μ) = fun a => √(2 * c * (a + Ra)) * G := by
    funext a; simp only [NuStar, G, mul_div_assoc]
  have hpos : 0 < 2 * c * (A₆ + Ra) := by positivity
  have hs : HasDerivAt (fun a => √(2 * c * (a + Ra))) (2 * c / (2 * √(2 * c * (A₆ + Ra)))) A₆ := by
    have h1 : HasDerivAt (fun a => 2 * c * (a + Ra)) (2 * c) A₆ := by
      simpa using ((hasDerivAt_id A₆).add_const Ra).const_mul (2 * c)
    have := h1.sqrt hpos.ne'
    exact this
  rw [hfun]
  refine (hs.mul_const G).congr_deriv ?_
  simp only [NuStar, G]
  have hsq : √(2 * c * (A₆ + Ra)) * √(2 * c * (A₆ + Ra)) = 2 * c * (A₆ + Ra) :=
    mul_self_sqrt hpos.le
  have hsq0 : 0 < √(2 * c * (A₆ + Ra)) := sqrt_pos.mpr hpos
  field_simp
  rw [sq_sqrt hpos.le]

/-- **Corollary 2, `S = 0`: no reversal at fixed `C`.** The sign of `∂Nu*/∂A₆` is that of `1 - μ`
on `[0, 2)`: positive on the positive-flux branch `0 ≤ μ < 1`, negative for `1 < μ < 2`. -/
theorem fixedC_sign {c Ra A₆ μ : ℝ} (hc : 0 < c) (hD : 0 < A₆ + Ra) :
    (0 ≤ μ → μ < 1 → 0 < NuStar c (A₆ + Ra) μ / (2 * (A₆ + Ra))) ∧
    (1 < μ → μ < 2 → NuStar c (A₆ + Ra) μ / (2 * (A₆ + Ra)) < 0) := by
  refine ⟨fun _ h1 => div_pos (NuStar_pos hc hD h1) (by positivity),
    fun h1 h2 => div_neg_of_neg_of_pos (NuStar_neg hc hD h1 h2) (by positivity)⟩

/-- **Corollary 2, `S = 0`:** the logarithmic elasticity at fixed `C` is `A₆/(2D) > 0` on the
positive-flux branch. -/
theorem fixedC_elasticity {c Ra A₆ μ : ℝ} (hc : 0 < c) (hA₆ : 0 < A₆) (hRa : 0 ≤ Ra)
    (h1 : μ < 1) :
    A₆ * ((NuStar c (A₆ + Ra) μ / (2 * (A₆ + Ra))) / NuStar c (A₆ + Ra) μ) =
      A₆ / (2 * (A₆ + Ra)) ∧ 0 < A₆ / (2 * (A₆ + Ra)) := by
  have hD : 0 < A₆ + Ra := by linarith
  have hN := (NuStar_pos hc hD h1).ne'
  refine ⟨by field_simp, by positivity⟩

/-- **Corollary 2, `S = 0`:** `Q_μ(0) = Γ(1 - μ/2)/(2Γ((3-μ)/2)) > 0` for `μ < 2`. -/
theorem Q_zero_pos {μ : ℝ} (h : μ < 2) : 0 < Gamma (1 - μ / 2) / (2 * Gamma ((3 - μ) / 2)) :=
  div_pos (Gamma_pos_of_pos (by linarith)) (mul_pos two_pos (Gamma_pos_of_pos (by linarith)))

end Nanofluid.Exact
