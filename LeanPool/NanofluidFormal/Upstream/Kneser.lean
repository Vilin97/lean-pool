/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.Upstream.Sturm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kneser's oscillation theorem

For the equation `v'' + Q v = 0` on `[t₀, ∞)`, `t₀ > 0`, Kneser's theorem compares `Q` with the
Euler potential `c / t²`:

* `ODE.kneser_nonoscillation`: if `t² Q(t) ≤ 1/4`, then every nontrivial solution has at most one
  zero in `[t₀, ∞)`;
* `ODE.kneser_oscillation`: if `t² Q(t) ≥ c > 1/4`, then every solution vanishes in each interval
  `[T, T e^{π/ω}]`, `ω = √(c - 1/4)`, `T ≥ t₀`. In particular its zeros are unbounded
  (`ODE.kneser_oscillation_unbounded`).

The constant `1/4` is sharp: `√t` solves `u'' + u/(4t²) = 0` without vanishing, and
`√t sin(ω log(t/T))` solves `u'' + c u/t² = 0` with `c = ω² + 1/4`. Both are used as comparison
functions in the Sturm comparison theorem `ODE.sturm_comparison`.

## References

* [P. Hartman, *Ordinary Differential Equations*, Chapter XI, Corollary 7.1][hartman2002]
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace ODE

/-- `√t` solves `u'' + u/(4t²) = 0` on any set of positive reals. -/
theorem isSturmSolOn_sqrt {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t) :
    IsSturmSolOn (fun _ => 1) (fun t => 1 / (4 * t ^ 2)) s (fun t => √t)
      (fun t => 1 / (2 * √t)) := by
  intro t ht
  have h0 := hs t ht
  have hd := Real.hasDerivAt_sqrt h0.ne'
  have hsq : 0 < √t := Real.sqrt_pos.mpr h0
  refine ⟨hd.hasDerivWithinAt.congr_deriv (by simp), ?_⟩
  have h2 := (hasDerivAt_const t (1 : ℝ)).div (hd.const_mul 2) (by positivity)
  refine h2.hasDerivWithinAt.congr_deriv ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 := ⟨√t, hsq, (Real.sq_sqrt h0.le).symm⟩
  simp only [Real.sqrt_sq hr.le]
  field_simp
  ring

/-- `√t sin(ω (log t - log T))` solves `u'' + (ω² + 1/4) u / t² = 0` on any set of positive reals,
with quasi-derivative `(sin(ω L)/2 + ω cos(ω L))/√t`, `L = log t - log T`. -/
theorem isSturmSolOn_sqrt_sin {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t) (ω T : ℝ) :
    IsSturmSolOn (fun _ => 1) (fun t => (ω ^ 2 + 1 / 4) / t ^ 2) s
      (fun t => √t * Real.sin (ω * (Real.log t - Real.log T)))
      (fun t => (Real.sin (ω * (Real.log t - Real.log T)) / 2 +
        ω * Real.cos (ω * (Real.log t - Real.log T))) / √t) := by
  intro t ht
  have h0 := hs t ht
  have hsq : 0 < √t := Real.sqrt_pos.mpr h0
  have hd := Real.hasDerivAt_sqrt h0.ne'
  have hL : HasDerivAt (fun y => ω * (Real.log y - Real.log T)) (ω * t⁻¹) t :=
    ((Real.hasDerivAt_log h0.ne').sub_const _).const_mul ω
  have hsin := (Real.hasDerivAt_sin _).comp t hL
  have hcos := (Real.hasDerivAt_cos _).comp t hL
  have hu := hd.mul hsin
  have hU := ((hsin.div_const 2).add (hcos.const_mul ω)).div hd hsq.ne'
  refine ⟨hu.hasDerivWithinAt.congr_deriv ?_, hU.hasDerivWithinAt.congr_deriv ?_⟩
  · simp only [Function.comp_apply]
    obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 := ⟨√t, hsq, (Real.sq_sqrt h0.le).symm⟩
    simp only [Real.sqrt_sq hr.le]
    field_simp
  · simp only [Function.comp_apply, Pi.add_apply]
    obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 := ⟨√t, hsq, (Real.sq_sqrt h0.le).symm⟩
    simp only [Real.sqrt_sq hr.le]
    field_simp
    ring

variable {Q v V : ℝ → ℝ} {t₀ : ℝ}

/-- **Kneser's theorem, nonoscillation.** If `t² Q(t) ≤ 1/4` on `[t₀, ∞)`, `t₀ > 0`, then a
nontrivial solution of `v'' + Q v = 0` has at most one zero in `[t₀, ∞)`. -/
theorem kneser_nonoscillation (ht₀ : 0 < t₀) (hQc : ContinuousOn Q (Ici t₀))
    (hQ : ∀ t ∈ Ici t₀, Q t ≤ 1 / (4 * t ^ 2))
    (hv : IsSturmSolOn (fun _ => 1) Q (Ici t₀) v V) (hnt : ∃ t ∈ Ici t₀, v t ≠ 0) :
    {t ∈ Ici t₀ | v t = 0}.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  wlog h : x < y generalizing x y
  · exact this hy hx (fun e => hxy e.symm)
      (lt_of_le_of_ne (not_lt.mp h) fun e => hxy e.symm)
  obtain ⟨w, hw, hvw⟩ := hnt
  have hx0 : t₀ ≤ x := hx.1
  have hsub : Icc t₀ (max y w) ⊆ Ici t₀ := Icc_subset_Ici_self
  obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero (fun _ _ => one_ne_zero) continuousOn_const
    (hQc.mono hsub) (hv.mono hsub) ⟨w, ⟨hw, le_max_right _ _⟩, hvw⟩
    ⟨hx0, h.le.trans (le_max_left _ _)⟩ ⟨hy.1, le_max_left _ _⟩ h hx.2 hy.2
  have hsub2 : Icc x d ⊆ Ici t₀ := fun t ht => mem_Ici.mpr (hx0.trans ht.1)
  have hpos : ∀ t ∈ Icc x d, 0 < t := fun t ht => by linarith [ht.1]
  have hc2 : ContinuousOn (fun t : ℝ => 1 / (4 * t ^ 2)) (Icc x d) :=
    continuousOn_const.div (continuous_const.mul (continuous_pow 2)).continuousOn
      fun t ht => by have := hpos t ht; positivity
  rcases sturm_comparison hd.1 (fun _ _ => one_pos) continuousOn_const (hQc.mono hsub2) hc2
    (fun t ht => hQ t (hsub2 ht)) (hv.mono hsub2) (isSturmSolOn_sqrt hpos) hx.2 hvd hvne with
    ⟨c, hc, hsc⟩ | ⟨-, k, hk⟩
  · exact (Real.sqrt_pos.mpr (hpos c (Ioo_subset_Icc_self hc))).ne' hsc
  · have hxI : x ∈ Icc x d := left_mem_Icc.mpr hd.1.le
    have := (hk x hxI).1
    rw [hx.2, mul_zero] at this
    exact (Real.sqrt_pos.mpr (hpos x hxI)).ne' this

/-- **Kneser's theorem, oscillation.** If `t² Q(t) ≥ c > 1/4` on `[t₀, ∞)`, `t₀ > 0`, then every
solution of `v'' + Q v = 0` vanishes in each interval `[T, T e^{π/ω}]`, `ω = √(c - 1/4)`,
`T ≥ t₀`. -/
theorem kneser_oscillation {c : ℝ} (hc : 1 / 4 < c) (ht₀ : 0 < t₀) (hQc : ContinuousOn Q (Ici t₀))
    (hQ : ∀ t ∈ Ici t₀, c / t ^ 2 ≤ Q t) (hv : IsSturmSolOn (fun _ => 1) Q (Ici t₀) v V)
    {T : ℝ} (hT : t₀ ≤ T) : ∃ t ∈ Icc T (T * Real.exp (π / √(c - 1 / 4))), v t = 0 := by
  set ω := √(c - 1 / 4) with hωdef
  have hω : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hω2 : ω ^ 2 + 1 / 4 = c := by rw [hωdef, Real.sq_sqrt (by linarith)]; ring
  have hT0 : 0 < T := ht₀.trans_le hT
  set B := T * Real.exp (π / ω) with hB
  have hlogB : Real.log B = Real.log T + π / ω := by
    rw [hB, Real.log_mul hT0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hTB : T < B := by
    rw [hB]
    have he := Real.add_one_le_exp (π / ω)
    have hp := div_pos Real.pi_pos hω
    exact lt_mul_of_one_lt_right hT0 (by linarith)
  have hsub : Icc T B ⊆ Ici t₀ := fun t ht => mem_Ici.mpr (hT.trans ht.1)
  have hpos : ∀ t ∈ Icc T B, 0 < t := fun t ht => by linarith [ht.1]
  have hu := isSturmSolOn_sqrt_sin hpos ω T
  rw [hω2] at hu
  have hc2 : ContinuousOn (fun t : ℝ => c / t ^ 2) (Icc T B) :=
    continuousOn_const.div (continuous_pow 2).continuousOn fun t ht => by
      have := hpos t ht; positivity
  have huT : √T * Real.sin (ω * (Real.log T - Real.log T)) = 0 := by simp
  have huB : √B * Real.sin (ω * (Real.log B - Real.log T)) = 0 := by
    rw [hlogB, show ω * (Real.log T + π / ω - Real.log T) = π by field_simp; ring, Real.sin_pi,
      mul_zero]
  have hu0 : ∀ t ∈ Ioo T B, √t * Real.sin (ω * (Real.log t - Real.log T)) ≠ 0 := by
    intro t ht
    have ht0 : 0 < t := hT0.trans ht.1
    have h1 : Real.log T < Real.log t := Real.log_lt_log hT0 ht.1
    have h2 : Real.log t < Real.log B := Real.log_lt_log ht0 ht.2
    refine mul_ne_zero (Real.sqrt_pos.mpr ht0).ne'
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (by linarith)) ?_).ne'
    calc ω * (Real.log t - Real.log T) < ω * (π / ω) :=
          mul_lt_mul_of_pos_left (by rw [hlogB] at h2; linarith) hω
      _ = π := by field_simp
  rcases sturm_comparison hTB (fun _ _ => one_pos) continuousOn_const hc2 (hQc.mono hsub)
    (fun t ht => hQ t (hsub ht)) hu (hv.mono hsub) huT huB hu0 with ⟨t, ht, hvt⟩ | ⟨-, k, hk⟩
  · exact ⟨t, Ioo_subset_Icc_self ht, hvt⟩
  · refine ⟨T, left_mem_Icc.mpr hTB.le, ?_⟩
    rw [(hk T (left_mem_Icc.mpr hTB.le)).1, huT, mul_zero]

/-- Under the hypotheses of `ODE.kneser_oscillation`, the zeros of every solution are unbounded. -/
theorem kneser_oscillation_unbounded {c : ℝ} (hc : 1 / 4 < c) (ht₀ : 0 < t₀)
    (hQc : ContinuousOn Q (Ici t₀)) (hQ : ∀ t ∈ Ici t₀, c / t ^ 2 ≤ Q t)
    (hv : IsSturmSolOn (fun _ => 1) Q (Ici t₀) v V) (T : ℝ) : ∃ t, T ≤ t ∧ t₀ ≤ t ∧ v t = 0 := by
  obtain ⟨t, ht, hvt⟩ := kneser_oscillation hc ht₀ hQc hQ hv (le_max_right T t₀)
  exact ⟨t, (le_max_left T t₀).trans ht.1, (le_max_right T t₀).trans ht.1, hvt⟩

end ODE
