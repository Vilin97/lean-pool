/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.PropTwoB
public import LeanPool.NanofluidFormal.GlobalODE

/-!
The non-uniqueness conclusion of `paper/main.tex`, Proposition 2, for the curved geometries:

  "In each case every solution tends to zero. Hence `H(∞) = 0` imposes nothing: the solutions with
  `H(0) = 1` form a one-parameter family on which `Nu = -D H'(0)` takes every real value."

For the curved stretching sheet (case (b)) and the curved stagnation flow (case (c)) we prove:
for every prescribed `N ∈ ℝ` there is a solution with `H(0) = 1`, `H(∞) = 0` and `-D H'(0) = N`.
Existence comes from `GlobalODE.exists_linear_second_order`; decay from Props. 2(b), 2(c).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Modes

open Nanofluid.GlobalODE

/-- Existence of a solution of the source equation with prescribed `H(0)`, `H'(0)`. -/
lemma exists_source_solution {F : ℝ → ℝ} (hc : ContinuousOn F (Ici 0)) {ε κ q : ℝ} (hκ : 0 < κ)
    (h₀ h₁ : ℝ) :
    ∃ H H' H'' : ℝ → ℝ, H 0 = h₀ ∧ H' 0 = h₁ ∧ HasDerivWithinAt H (H' 0) (Ici 0) 0 ∧
      ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x ∧ HasDerivAt H' (H'' x) x ∧
        H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0 := by
  have hp : ContinuousOn (fun t => (1 + ε * κ * F t) / (t + κ)) (Ici 0) :=
    (continuousOn_const.add (continuousOn_const.mul hc)).div (continuousOn_id.add
        continuousOn_const)
      (fun t ht => by have := mem_Ici.mp ht; change t + κ ≠ 0; exact ne_of_gt (by linarith))
  obtain ⟨H, H', hH0, hH'0, hsol⟩ :=
    exists_linear_second_order (p := fun t => (1 + ε * κ * F t) / (t + κ)) (q := fun _ => q)
      (a := 0) hp continuousOn_const h₀ h₁
  refine ⟨H, H', fun t => -((1 + ε * κ * F t) / (t + κ) * H' t) - q * H t, hH0, hH'0,
    (hsol 0 (mem_Ici.mpr le_rfl)).1, fun x hx => ⟨?_, ?_, by ring⟩⟩
  · exact (hsol x (mem_Ici.mpr (le_of_lt hx))).1.hasDerivAt (Ici_mem_nhds hx)
  · exact (hsol x (mem_Ici.mpr (le_of_lt hx))).2.hasDerivAt (Ici_mem_nhds hx)

/-- **Proposition 2(b), non-uniqueness (curved stretching sheet).** For every `N ∈ ℝ` there is a
solution with `H(0) = 1`, `H(∞) = 0` and Nusselt number `-D H'(0) = N`. -/
theorem prop2b_family {F F' F'' : ℝ → ℝ} {Finf : ℝ} (hF : SheetFlow F F' F'' Finf)
    {ε κ q D : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hq : 0 < q) (hD : 0 < D) (N : ℝ) :
    ∃ H H' H'' : ℝ → ℝ, H 0 = 1 ∧ HasDerivWithinAt H (H' 0) (Ici 0) 0 ∧ -D * H' 0 = N ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x ∧ HasDerivAt H' (H'' x) x ∧
        H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0) ∧
      Tendsto H atTop (𝓝 0) := by
  obtain ⟨H, H', H'', hH0, hH'0, hd0, hsol⟩ :=
    exists_source_solution (ε := ε) (q := q) hF.cont hκ 1 (-N / D)
  refine ⟨H, H', H'', hH0, hd0, by rw [hH'0]; field_simp, hsol, ?_⟩
  exact prop2b_tendsto hF hε hκ hq (fun x hx => (hsol x hx).1) (fun x hx => (hsol x hx).2.1)
    (fun x hx => (hsol x hx).2.2)

/-- **Proposition 2(c), decay.** Every solution in the curved stagnation case tends to zero. -/
theorem prop2c_tendsto {F F' H H' H'' : ℝ → ℝ} {ε κ q : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (hq : 0 < q) (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1)) (hF'lim : Tendsto F' atTop (𝓝 1))
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0) :
    Tendsto H atTop (𝓝 0) := by
  set σ := ε * κ / 2 - √(ε ^ 2 * κ ^ 2 / 4 - q)
  have hσ : 0 < σ := (prop2c (η := 1) hε hκ hq one_pos hF hFlin hF'lim hH hH' hode).1
  obtain ⟨-, hO⟩ := prop2c (η := σ / 2) hε hκ hq (half_pos hσ) hF hFlin hF'lim hH hH' hode
  have hexp : Tendsto (fun x => exp (-(σ - σ / 2) * x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hsum := hO.trans_tendsto hexp
  refine squeeze_zero_norm' (Eventually.of_forall fun x => ?_) hsum
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg (H' x)]

/-- **Proposition 2(c), non-uniqueness (curved stagnation flow).** If moreover `F` is continuous on
`[0, ∞)`, then for every `N ∈ ℝ` there is a solution with `H(0) = 1`, `H(∞) = 0` and
`-D H'(0) = N`. -/
theorem prop2c_family {F F' : ℝ → ℝ} {ε κ q D : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hq : 0 < q)
    (hD : 0 < D) (hFc : ContinuousOn F (Ici 0)) (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1)) (hF'lim : Tendsto F' atTop (𝓝 1)) (N : ℝ) :
    ∃ H H' H'' : ℝ → ℝ, H 0 = 1 ∧ HasDerivWithinAt H (H' 0) (Ici 0) 0 ∧ -D * H' 0 = N ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x ∧ HasDerivAt H' (H'' x) x ∧
        H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0) ∧
      Tendsto H atTop (𝓝 0) := by
  obtain ⟨H, H', H'', hH0, hH'0, hd0, hsol⟩ :=
    exists_source_solution (ε := ε) (q := q) hFc hκ 1 (-N / D)
  refine ⟨H, H', H'', hH0, hd0, by rw [hH'0]; field_simp, hsol, ?_⟩
  exact prop2c_tendsto hε hκ hq hF hFlin hF'lim (fun x hx => (hsol x hx).1)
    (fun x hx => (hsol x hx).2.1) (fun x hx => (hsol x hx).2.2)

end Nanofluid.Modes
