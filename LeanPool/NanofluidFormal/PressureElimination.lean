/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
Formalization of `paper/main.tex`, Observation 4 (pressure elimination).

From the radial equation `P' = A₁F'²/R` and the tangential equation `2κP/R = G`, the pressure
can be eliminated: `G' + G/R - 2κA₁F'²/R² = 0`, which expands to the fourth-order equation (6.1).
We also prove that the pressure-free equation printed in Sandeep et al. (2026), Eq. (14), is not a
consequence of the parent equations: any solution of the parent system that also satisfies the
printed equation at a point (with `A₄ Gr = 0`) has `F F' = 0` there.
-/

@[expose] public section

open Filter Topology Set

namespace Nanofluid.Elimination

/-- The right-hand side `G` of the tangential momentum equation (2.2). -/
noncomputable def Gtan (κ A₁ A₂ A₃ A₄ Gr M : ℝ) (F F1 F2 F3 H : ℝ → ℝ) (x : ℝ) : ℝ :=
  -A₁ * (κ / (x + κ)) * (F1 x ^ 2 - F x * F2 x - F x * F1 x / (x + κ)) - A₃ * M * (F1 x - 1) +
    A₄ * Gr * H x + A₂ * (F3 x + F2 x / (x + κ) - F1 x / (x + κ) ^ 2)

/-- Left-hand side of the pressure-eliminated equation (6.1). -/
noncomputable def derivedLHS (κ A₁ A₂ A₃ A₄ Gr M : ℝ) (F F1 F2 F3 F4 H H1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  A₂ * (F4 x + 2 * F3 x / (x + κ) - F2 x / (x + κ) ^ 2 + F1 x / (x + κ) ^ 3) -
    A₃ * M * (F2 x + (F1 x - 1) / (x + κ)) -
    A₁ * (κ / (x + κ)) * (F1 x * F2 x - F x * F3 x + (F1 x ^ 2 - F x * F2 x) / (x + κ) +
      F x * F1 x / (x + κ) ^ 2) +
    A₄ * Gr * (H1 x + H x / (x + κ))

/-- Left-hand side of the pressure-free equation as printed in Sandeep et al. (2026), Eq. (14). -/
noncomputable def printedLHS (κ A₁ A₂ A₃ A₄ Gr M : ℝ) (F F1 F2 F3 F4 _H H1 H2 : ℝ → ℝ) (x : ℝ) :
    ℝ :=
  A₂ * (F4 x + 2 * F3 x / (x + κ) - F2 x / (x + κ) ^ 2 + F1 x / (x + κ) ^ 3) -
    A₃ * M * (F2 x + (F1 x - 1) / (x + κ)) -
    A₁ * (κ / (x + κ)) * (F1 x * F2 x - F x * F3 x + (F1 x ^ 2 - F x * F2 x) / (x + κ) -
      F x * F1 x / (x + κ) ^ 2) +
    A₄ * Gr * (H2 x + H1 x / (x + κ))

variable {F F1 F2 F3 F4 H H1 P : ℝ → ℝ} {κ A₁ A₂ A₃ A₄ Gr M : ℝ}

/-- **Observation 4 (pressure elimination).** If `(F, H, P)` satisfies the radial equation
`P' = A₁F'²/R` and the tangential equation `2κP/R = G` on `(0, ∞)` (with `F ∈ C⁴`, `H ∈ C¹`),
then the pressure-eliminated equation (6.1) holds on `(0, ∞)`. -/
theorem pressure_elimination (hκ : 0 < κ)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F1 x) x)
    (hF1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F1 (F2 x) x)
    (hF2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F2 (F3 x) x)
    (hF3 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F3 (F4 x) x)
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H1 x) x)
    (hP : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt P (A₁ * F1 x ^ 2 / (x + κ)) x)
    (htan : ∀ x ∈ Ioi (0 : ℝ), 2 * κ * P x / (x + κ) = Gtan κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 H x) :
    ∀ x ∈ Ioi (0 : ℝ), derivedLHS κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 F4 H H1 x = 0 := by
  intro x hx
  have hx0 : 0 < x := hx
  have hRne : x + κ ≠ 0 := by linarith
  have hR : HasDerivAt (fun y : ℝ => y + κ) 1 x := (hasDerivAt_id x).add_const κ
  have hk : HasDerivAt (fun y : ℝ => κ / (y + κ)) _ x := (hasDerivAt_const x κ).div hR hRne
  have t1 := (((hF1 x hx).pow 2).fun_sub ((hF x hx).fun_mul (hF2 x hx))).fun_sub
    (((hF x hx).fun_mul (hF1 x hx)).div hR hRne)
  have part1 := (hk.const_mul (-A₁)).fun_mul t1
  have part2 := ((hF1 x hx).sub_const 1).const_mul (A₃ * M)
  have part3 := (hH x hx).const_mul (A₄ * Gr)
  have part4 := (((hF3 x hx).fun_add ((hF2 x hx).div hR hRne)).fun_sub
    ((hF1 x hx).div (hR.pow 2) (pow_ne_zero 2 hRne))).const_mul A₂
  have hG : HasDerivAt (Gtan κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 H) _ x :=
    ((part1.fun_sub part2).fun_add part3).fun_add part4
  have hPR := (hR.fun_mul hG).div_const (2 * κ)
  have hev : P =ᶠ[𝓝 x] fun y => (y + κ) * Gtan κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 H y / (2 * κ) := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    have hy0 : y + κ ≠ 0 := by have := mem_Ioi.mp hy; linarith
    rw [← htan y hy]
    field_simp
  have key := (hP x hx).unique (hPR.congr_of_eventuallyEq hev)
  simp only [Gtan, Pi.pow_apply, Pi.div_apply] at key
  norm_num at key
  simp only [derivedLHS]
  linear_combination (norm := skip) (-(2 * κ) / (x + κ)) * key
  field_simp
  ring

/-- The printed and the derived equations differ by `2A₁κFF'/R³ + A₄Gr(H'' + H'/R - H' - H/R)`. -/
theorem printed_sub_derived (F F1 F2 F3 F4 H H1 H2 : ℝ → ℝ) (x : ℝ) (hx : x + κ ≠ 0) :
    printedLHS κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 F4 H H1 H2 x -
      derivedLHS κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 F4 H H1 x =
      2 * A₁ * κ * F x * F1 x / (x + κ) ^ 3 +
        A₄ * Gr * (H2 x + H1 x / (x + κ) - H1 x - H x / (x + κ)) := by
  simp only [printedLHS, derivedLHS]
  field_simp
  ring

/-- **Observation 4, inconsistency of the printed equation.** If `(F, H, P)` solves the radial and
tangential equations and also the printed pressure-free equation at a point `x > 0`, and
`A₄ Gr = 0` (no buoyancy), then `A₁ κ F(x) F'(x) = 0`. Hence for `A₁, κ > 0` the printed equation
is not implied by its parent equations wherever `F F' ≠ 0`. -/
theorem printed_inconsistent {H2 : ℝ → ℝ} (hκ : 0 < κ)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F1 x) x)
    (hF1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F1 (F2 x) x)
    (hF2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F2 (F3 x) x)
    (hF3 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F3 (F4 x) x)
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H1 x) x)
    (hP : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt P (A₁ * F1 x ^ 2 / (x + κ)) x)
    (htan : ∀ x ∈ Ioi (0 : ℝ), 2 * κ * P x / (x + κ) = Gtan κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 H x)
    (hGr : A₄ * Gr = 0) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ))
    (hprinted : printedLHS κ A₁ A₂ A₃ A₄ Gr M F F1 F2 F3 F4 H H1 H2 x = 0) :
    A₁ * κ * F x * F1 x = 0 := by
  have hRne : x + κ ≠ 0 := by have := mem_Ioi.mp hx; linarith
  have hd := pressure_elimination hκ hF hF1 hF2 hF3 hH hP htan x hx
  have h := printed_sub_derived (κ := κ) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (Gr := Gr)
    (M := M) F F1 F2 F3 F4 H H1 H2 x hRne
  rw [hprinted, hd, sub_zero] at h
  have h2 : 2 * A₁ * κ * F x * F1 x / (x + κ) ^ 3 = 0 := by
    have : A₄ * Gr * (H2 x + H1 x / (x + κ) - H1 x - H x / (x + κ)) = 0 := by rw [hGr, zero_mul]
    linarith
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 (pow_ne_zero 3 hRne)

end Nanofluid.Elimination
