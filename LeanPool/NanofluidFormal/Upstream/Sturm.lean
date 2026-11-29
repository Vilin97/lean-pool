/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sturm comparison and separation theorems

We consider the Sturm–Liouville equation `(P u')' + Q u = 0` on an interval `[a, b]`, with `P`
continuous and positive and `Q` continuous. It is written as a first-order system for `u` and its
*quasi-derivative* `U = P u'`:
`u' = U / P` and `U' = -Q u` (`ODE.IsSturmSolOn`). So `P` need not be differentiable. For `P = 1`
this is `u'' + Q u = 0`.

## Main results

* `ODE.IsSturmSolOn.hasDerivWithinAt_wronskian`: for solutions `(u, U)` of the equation with `Q₁`
  and `(v, V)` with `Q₂`, the Wronskian `U v - u V` has derivative `(Q₂ - Q₁) u v`.
* `ODE.IsSturmSolOn.eq_zero_of_eq_zero`: a solution vanishing together with its quasi-derivative at
  one point of `[a, b]` vanishes on `[a, b]`. In particular, zeros of nontrivial solutions are
  simple (`ODE.IsSturmSolOn.quasiDeriv_ne_zero`) and isolated (`ODE.exists_next_zero`).
* `ODE.sturm_comparison` (**Sturm comparison theorem**): let `Q₁ ≤ Q₂`, and let `u` solve the
  equation with `Q₁` and have consecutive zeros `a < b`. Then every solution `v` of the equation
  with `Q₂` vanishes somewhere in `(a, b)`, unless `Q₁ = Q₂` on `[a, b]` and `v` is a multiple of
  `u`.
* `ODE.sturm_separation` (**Sturm separation theorem**): between two consecutive zeros of a solution
  there is exactly one zero of any linearly independent solution of the same equation.
* `ODE.exists_zero_of_le_Q`, `ODE.le_sub_of_Q_le`, `ODE.subsingleton_zeros_of_Q_nonpos`: oscillation
  criteria for `u'' + Q u = 0`. If `Q ≥ m²`, every solution has a zero in every closed interval of
  length `π / m`. If `Q ≤ m²`, consecutive zeros are at least `π / m` apart. If `Q ≤ 0`, a
  nontrivial solution has at most one zero.

## References

* [P. Hartman, *Ordinary Differential Equations*, Chapter XI][hartman2002]
* [E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, Chapter 8]
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace ODE

/-- `(u, U)` solves the Sturm–Liouville equation `(P u')' + Q u = 0` on `s`, written with the
quasi-derivative `U = P u'` as the system `u' = U / P`, `U' = -Q u` (derivatives within `s`). -/
def IsSturmSolOn (P Q : ℝ → ℝ) (s : Set ℝ) (u U : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt u (U t / P t) s t ∧ HasDerivWithinAt U (-(Q t * u t)) s t

namespace IsSturmSolOn

variable {P Q Q₁ Q₂ u U v V : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}

theorem continuousOn (h : IsSturmSolOn P Q s u U) : ContinuousOn u s ∧ ContinuousOn U s :=
  ⟨fun t ht => (h t ht).1.continuousWithinAt, fun t ht => (h t ht).2.continuousWithinAt⟩

theorem mono (h : IsSturmSolOn P Q s u U) {t : Set ℝ} (hts : t ⊆ s) : IsSturmSolOn P Q t u U :=
  fun x hx => ⟨(h x (hts hx)).1.mono hts, (h x (hts hx)).2.mono hts⟩

theorem const_mul (h : IsSturmSolOn P Q s u U) (k : ℝ) :
    IsSturmSolOn P Q s (fun t => k * u t) (fun t => k * U t) := fun t ht =>
  ⟨((h t ht).1.const_mul k).congr_deriv (by ring), ((h t ht).2.const_mul k).congr_deriv (by ring)⟩

theorem neg (h : IsSturmSolOn P Q s u U) : IsSturmSolOn P Q s (fun t => -u t) (fun t => -U t) :=
  fun t ht => ⟨((h t ht).1.neg).congr_deriv (by ring), ((h t ht).2.neg).congr_deriv (by ring)⟩

theorem sub (hu : IsSturmSolOn P Q s u U) (hv : IsSturmSolOn P Q s v V) :
    IsSturmSolOn P Q s (fun t => u t - v t) (fun t => U t - V t) := fun t ht =>
  ⟨((hu t ht).1.sub (hv t ht).1).congr_deriv (by ring),
    ((hu t ht).2.sub (hv t ht).2).congr_deriv (by ring)⟩

/-- Changing `Q` on a set where the solution is studied. -/
theorem congr_Q (h : IsSturmSolOn P Q₁ s u U) (hQ : ∀ t ∈ s, Q₁ t = Q₂ t) :
    IsSturmSolOn P Q₂ s u U := fun t ht =>
  ⟨(h t ht).1, (h t ht).2.congr_deriv (by rw [hQ t ht])⟩

/-- **Wronskian identity.** For a solution `(u, U)` of `(P u')' + Q₁ u = 0` and a solution
`(v, V)` of `(P v')' + Q₂ v = 0`, the Wronskian `U v - u V` has derivative `(Q₂ - Q₁) u v`. -/
theorem hasDerivWithinAt_wronskian (hu : IsSturmSolOn P Q₁ s u U) (hv : IsSturmSolOn P Q₂ s v V)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun t => U t * v t - u t * V t) ((Q₂ t - Q₁ t) * (u t * v t)) s t :=
  (((hu t ht).2.mul (hv t ht).1).sub ((hu t ht).1.mul (hv t ht).2)).congr_deriv (by ring)

end IsSturmSolOn

section Auxiliary

variable {a b : ℝ} {f f' : ℝ → ℝ}

/-- A function with nonnegative derivative on `(a, b)` is monotone on `[a, b]`. -/
theorem monotoneOn_Icc_of_hasDerivWithinAt
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (h : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht =>
    (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t ht => (hf t ht).continuousWithinAt)
    ?_ ?_
  · rw [interior_Icc]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro t ht; rw [(hd t ht).deriv]; exact h t ht

/-- A function with nonpositive derivative on `(a, b)` is antitone on `[a, b]`. -/
theorem antitoneOn_Icc_of_hasDerivWithinAt
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (h : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have := monotoneOn_Icc_of_hasDerivWithinAt (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) (fun t ht => by simpa using h t ht)
  exact fun x hx y hy hxy => neg_le_neg_iff.mp (this hx hy hxy)

/-- If `f` vanishes at `a` and is positive on `(a, b)`, its right derivative at `a` is `≥ 0`. -/
theorem nonneg_of_hasDerivWithinAt_left (hab : a < b) {d : ℝ}
    (hf : HasDerivWithinAt f d (Icc a b) a) (h0 : f a = 0) (hpos : ∀ t ∈ Ioo a b, 0 < f t) :
    0 ≤ d := by
  have := left_nhdsWithin_Ioo_neBot hab
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioo a b) (fun h => lt_irrefl a h.1)).mp
    (hf.mono Ioo_subset_Icc_self)
  refine ge_of_tendsto h (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (hpos t ht).le (by linarith [ht.1])

/-- If `f` vanishes at `b` and is positive on `(a, b)`, its left derivative at `b` is `≤ 0`. -/
theorem nonpos_of_hasDerivWithinAt_right (hab : a < b) {d : ℝ}
    (hf : HasDerivWithinAt f d (Icc a b) b) (h0 : f b = 0) (hpos : ∀ t ∈ Ioo a b, 0 < f t) :
    d ≤ 0 := by
  have := right_nhdsWithin_Ioo_neBot hab
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioo a b) (fun h => lt_irrefl b h.2)).mp
    (hf.mono Ioo_subset_Icc_self)
  refine le_of_tendsto h (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (by linarith [ht.2])

/-- A function continuous on `[a, b]` and positive on `(a, b)` is nonnegative at the endpoints. -/
theorem nonneg_endpoints_of_pos (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < f t) : 0 ≤ f a ∧ 0 ≤ f b := by
  constructor
  · have := left_nhdsWithin_Ioo_neBot hab
    exact ge_of_tendsto ((hf a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).le)
  · have := right_nhdsWithin_Ioo_neBot hab
    exact ge_of_tendsto ((hf b (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).le)

/-- A continuous function without zeros on `(a, b)` has constant sign there. -/
theorem pos_or_neg_of_ne_zero (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Ioo a b, f t ≠ 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∨ ∀ t ∈ Ioo a b, f t < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hcon
  have hxy : 0 ∈ uIcc (f x) (f y) := mem_uIcc.mpr (Or.inl ⟨hfx, hfy⟩)
  have hsub : uIcc x y ⊆ Ioo a b := (ordConnected_Ioo).uIcc_subset hx hy
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hf.mono (hsub.trans Ioo_subset_Icc_self)) hxy
  exact h c (hsub hc) hc0

end Auxiliary

namespace IsSturmSolOn

variable {P Q Q₁ Q₂ u U v V : ℝ → ℝ} {a b : ℝ}

/-- **Uniqueness.** A solution on `[a, b]` that vanishes together with its quasi-derivative at one
point of `[a, b]` vanishes identically. (Grönwall's inequality for the energy `u² + U²`.) -/
theorem eq_zero_of_eq_zero (hP : ∀ t ∈ Icc a b, P t ≠ 0) (hPc : ContinuousOn P (Icc a b))
    (hQc : ContinuousOn Q (Icc a b)) (h : IsSturmSolOn P Q (Icc a b) u U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu0 : u t₀ = 0) (hU0 : U t₀ = 0) :
    ∀ t ∈ Icc a b, u t = 0 ∧ U t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hPc.inv₀ hP).sub hQc)
  set E : ℝ → ℝ := fun t => u t ^ 2 + U t ^ 2 with hE
  have hEd : ∀ t ∈ Icc a b, HasDerivWithinAt E (2 * (u t * U t) * ((P t)⁻¹ - Q t)) (Icc a b) t :=
    fun t ht => (((h t ht).1.pow 2).add ((h t ht).2.pow 2)).congr_deriv (by ring)
  have hEb : ∀ t ∈ Icc a b, |2 * (u t * U t) * ((P t)⁻¹ - Q t)| ≤ |C| * E t := by
    intro t ht
    have h1 : |(P t)⁻¹ - Q t| ≤ |C| := by
      have := hC t ht
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self C)
    have h2 : |2 * (u t * U t)| ≤ E t := by
      rw [abs_mul, abs_mul, abs_two]
      have := two_mul_le_add_sq |u t| |U t|
      simp only [hE, sq_abs] at this ⊢
      linarith
    rw [abs_mul]
    calc |2 * (u t * U t)| * |(P t)⁻¹ - Q t| ≤ E t * |C| :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = |C| * E t := mul_comm _ _
  have hE0 : ∀ t, 0 ≤ E t := fun t => by positivity
  have hEt₀ : E t₀ = 0 := by simp [hE, hu0, hU0]
  have hEzero : ∀ t ∈ Icc a b, E t = 0 := by
    intro t ht
    rcases le_total t₀ t with htt | htt
    · -- forward: `E e^{-|C| t}` is antitone
      have hanti := antitoneOn_Icc_of_hasDerivWithinAt
        (f := fun t => E t * Real.exp (-|C| * t))
        (f' := fun t => 2 * (u t * U t) * ((P t)⁻¹ - Q t) * Real.exp (-|C| * t) +
          E t * (Real.exp (-|C| * t) * -|C|))
        (fun t ht => (hEd t ht).mul (((hasDerivAt_id t).const_mul (-|C|)).exp.congr_deriv
          (by simp)).hasDerivWithinAt)
        (fun t ht => by
          have := (le_abs_self _).trans (hEb t (Ioo_subset_Icc_self ht))
          have he := Real.exp_pos (-|C| * t)
          nlinarith)
      have := hanti ht₀ ht htt
      simp only [hEt₀, zero_mul] at this
      have he := Real.exp_pos (-|C| * t)
      nlinarith [hE0 t]
    · -- backward: `E e^{|C| t}` is monotone
      have hmono := monotoneOn_Icc_of_hasDerivWithinAt
        (f := fun t => E t * Real.exp (|C| * t))
        (f' := fun t => 2 * (u t * U t) * ((P t)⁻¹ - Q t) * Real.exp (|C| * t) +
          E t * (Real.exp (|C| * t) * |C|))
        (fun t ht => (hEd t ht).mul (((hasDerivAt_id t).const_mul |C|).exp.congr_deriv
          (by simp)).hasDerivWithinAt)
        (fun t ht => by
          have := (neg_abs_le _).trans' (neg_le_neg (hEb t (Ioo_subset_Icc_self ht)))
          have he := Real.exp_pos (|C| * t)
          nlinarith)
      have := hmono ht ht₀ htt
      simp only [hEt₀, zero_mul] at this
      have he := Real.exp_pos (|C| * t)
      nlinarith [hE0 t]
  intro t ht
  have h := hEzero t ht
  simp only [hE] at h
  exact ⟨by nlinarith [sq_nonneg (u t), sq_nonneg (U t)],
    by nlinarith [sq_nonneg (u t), sq_nonneg (U t)]⟩

/-- Two solutions of the same equation with the same data at a point of `[a, b]` coincide. -/
theorem eqOn_of_eq (hP : ∀ t ∈ Icc a b, P t ≠ 0) (hPc : ContinuousOn P (Icc a b))
    (hQc : ContinuousOn Q (Icc a b)) (hu : IsSturmSolOn P Q (Icc a b) u U)
    (hv : IsSturmSolOn P Q (Icc a b) v V) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (h0 : u t₀ = v t₀)
    (h1 : U t₀ = V t₀) : ∀ t ∈ Icc a b, u t = v t ∧ U t = V t := fun t ht => by
  have := (hu.sub hv).eq_zero_of_eq_zero hP hPc hQc ht₀ (sub_eq_zero.mpr h0)
    (sub_eq_zero.mpr h1) t ht
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩

/-- **Zeros are simple.** At a zero of a nontrivial solution the quasi-derivative is nonzero. -/
theorem quasiDeriv_ne_zero (hP : ∀ t ∈ Icc a b, P t ≠ 0) (hPc : ContinuousOn P (Icc a b))
    (hQc : ContinuousOn Q (Icc a b)) (h : IsSturmSolOn P Q (Icc a b) u U)
    (hnt : ∃ t ∈ Icc a b, u t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hu0 : u t₀ = 0) :
    U t₀ ≠ 0 := by
  intro hU0
  obtain ⟨t, ht, hne⟩ := hnt
  exact hne (h.eq_zero_of_eq_zero hP hPc hQc ht₀ hu0 hU0 t ht).1

end IsSturmSolOn

open IsSturmSolOn

section Comparison

variable {P Q Q₁ Q₂ u U v V : ℝ → ℝ} {a b : ℝ}

/-- The Sturm comparison theorem when `u` and `v` are positive on `(a, b)`: then `Q₁ = Q₂` on
`[a, b]` and `v` is a multiple of `u`. -/
theorem sturm_comparison_of_pos (hab : a < b) (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQ₁c : ContinuousOn Q₁ (Icc a b))
    (hQ₂c : ContinuousOn Q₂ (Icc a b)) (hQ : ∀ t ∈ Icc a b, Q₁ t ≤ Q₂ t)
    (hu : IsSturmSolOn P Q₁ (Icc a b) u U) (hv : IsSturmSolOn P Q₂ (Icc a b) v V)
    (hua : u a = 0) (hub : u b = 0) (hupos : ∀ t ∈ Ioo a b, 0 < u t)
    (hvpos : ∀ t ∈ Ioo a b, 0 < v t) :
    (∀ t ∈ Icc a b, Q₁ t = Q₂ t) ∧ ∃ k : ℝ, ∀ t ∈ Icc a b, v t = k * u t ∧ V t = k * U t := by
  have hP0 : ∀ t ∈ Icc a b, P t ≠ 0 := fun t ht => (hP t ht).ne'
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  set W : ℝ → ℝ := fun t => U t * v t - u t * V t with hW
  have hWd : ∀ t ∈ Icc a b, HasDerivWithinAt W ((Q₂ t - Q₁ t) * (u t * v t)) (Icc a b) t :=
    fun t ht => hu.hasDerivWithinAt_wronskian hv ht
  have hmono : MonotoneOn W (Icc a b) := monotoneOn_Icc_of_hasDerivWithinAt hWd fun t ht =>
    mul_nonneg (sub_nonneg.mpr (hQ t (Ioo_subset_Icc_self ht)))
      (mul_pos (hupos t ht) (hvpos t ht)).le
  -- signs at the endpoints
  obtain ⟨hva, hvb⟩ := nonneg_endpoints_of_pos hab hv.continuousOn.1 hvpos
  have hUa : 0 ≤ U a := by
    have h := nonneg_of_hasDerivWithinAt_left hab (hu a ha).1 hua hupos
    have e : U a = U a / P a * P a := (div_mul_cancel₀ _ (hP0 a ha)).symm
    rw [e]; exact mul_nonneg h (hP a ha).le
  have hUb : U b ≤ 0 := by
    have h := nonpos_of_hasDerivWithinAt_right hab (hu b hb).1 hub hupos
    have e : U b = U b / P b * P b := (div_mul_cancel₀ _ (hP0 b hb)).symm
    rw [e]; nlinarith [hP b hb]
  have hWa : 0 ≤ W a := by simp only [hW, hua, zero_mul, sub_zero]; exact mul_nonneg hUa hva
  have hWb : W b ≤ 0 := by simp only [hW, hub, zero_mul, sub_zero]; nlinarith
  have hW0 : ∀ t ∈ Icc a b, W t = 0 := fun t ht =>
    le_antisymm (by linarith [hmono ht hb ht.2]) (by linarith [hmono ha ht ht.1])
  -- `Q₁ = Q₂` on `(a, b)`, hence on `[a, b]`
  have hQeq : ∀ t ∈ Ioo a b, Q₁ t = Q₂ t := by
    intro t ht
    have hd := (hWd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h0 : HasDerivAt W 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun x hx => hW0 x hx)
    have hp := mul_pos (hupos t ht) (hvpos t ht)
    rcases mul_eq_zero.mp (hd.unique h0) with h | h
    · linarith
    · exact absurd h hp.ne'
  have hQeq' : ∀ t ∈ Icc a b, Q₁ t = Q₂ t := fun t ht =>
    Set.EqOn.of_subset_closure hQeq hQ₁c hQ₂c Ioo_subset_Icc_self (closure_Ioo hab.ne).ge ht
  refine ⟨hQeq', ?_⟩
  -- `v` is a multiple of `u`
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hUa0 : U a ≠ 0 := hu.quasiDeriv_ne_zero hP0 hPc hQ₁c
    ⟨(a + b) / 2, Ioo_subset_Icc_self hmid, (hupos _ hmid).ne'⟩ ha hua
  have hva0 : v a = 0 := by
    have h := hW0 a ha
    simp only [hW, hua, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hUa0
  refine ⟨V a / U a, fun t ht => ?_⟩
  exact hv.eqOn_of_eq hP0 hPc hQ₂c ((hu.congr_Q hQeq').const_mul (V a / U a)) ha
    (by rw [hva0, hua, mul_zero]) (div_mul_cancel₀ _ hUa0).symm t ht

/-- **Sturm comparison theorem.** Let `P > 0`, `P`, `Q₁`, `Q₂` be continuous on `[a, b]` with
`Q₁ ≤ Q₂`. Let `(u, U)` solve `(P u')' + Q₁ u = 0` with consecutive zeros `a < b`, and let `(v, V)`
solve `(P v')' + Q₂ v = 0`. Then `v` has a zero in `(a, b)`, or else `Q₁ = Q₂` on `[a, b]` and `v`
is a constant multiple of `u`. -/
theorem sturm_comparison (hab : a < b) (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQ₁c : ContinuousOn Q₁ (Icc a b))
    (hQ₂c : ContinuousOn Q₂ (Icc a b)) (hQ : ∀ t ∈ Icc a b, Q₁ t ≤ Q₂ t)
    (hu : IsSturmSolOn P Q₁ (Icc a b) u U) (hv : IsSturmSolOn P Q₂ (Icc a b) v V)
    (hua : u a = 0) (hub : u b = 0) (hu0 : ∀ t ∈ Ioo a b, u t ≠ 0) :
    (∃ c ∈ Ioo a b, v c = 0) ∨
      (∀ t ∈ Icc a b, Q₁ t = Q₂ t) ∧ ∃ k : ℝ, ∀ t ∈ Icc a b, v t = k * u t ∧ V t = k * U t := by
  by_cases hv0 : ∃ c ∈ Ioo a b, v c = 0
  · exact Or.inl hv0
  right
  push Not at hv0
  have hua' : (fun t => -u t) a = 0 := by simp [hua]
  have hub' : (fun t => -u t) b = 0 := by simp [hub]
  rcases pos_or_neg_of_ne_zero hu.continuousOn.1 hu0 with hup | hun <;>
    rcases pos_or_neg_of_ne_zero hv.continuousOn.1 hv0 with hvp | hvn
  · exact sturm_comparison_of_pos hab hP hPc hQ₁c hQ₂c hQ hu hv hua hub hup hvp
  · obtain ⟨hQe, k, hk⟩ := sturm_comparison_of_pos hab hP hPc hQ₁c hQ₂c hQ hu hv.neg hua hub hup
      fun t ht => neg_pos.mpr (hvn t ht)
    exact ⟨hQe, -k, fun t ht => ⟨by linarith [(hk t ht).1], by linarith [(hk t ht).2]⟩⟩
  · obtain ⟨hQe, k, hk⟩ := sturm_comparison_of_pos hab hP hPc hQ₁c hQ₂c hQ hu.neg hv hua' hub'
      (fun t ht => neg_pos.mpr (hun t ht)) hvp
    exact ⟨hQe, -k, fun t ht => ⟨by linarith [(hk t ht).1], by linarith [(hk t ht).2]⟩⟩
  · obtain ⟨hQe, k, hk⟩ := sturm_comparison_of_pos hab hP hPc hQ₁c hQ₂c hQ hu.neg hv.neg hua' hub'
      (fun t ht => neg_pos.mpr (hun t ht)) fun t ht => neg_pos.mpr (hvn t ht)
    exact ⟨hQe, k, fun t ht => ⟨by linarith [(hk t ht).1], by linarith [(hk t ht).2]⟩⟩

end Comparison

section Separation

variable {P Q u U v V : ℝ → ℝ} {a b : ℝ}

/-- **Zeros are isolated.** If a nontrivial solution vanishes at `c₁ < c₂`, there is a first zero
`d ∈ (c₁, c₂]` after `c₁`. -/
theorem exists_next_zero (hP : ∀ t ∈ Icc a b, P t ≠ 0) (hPc : ContinuousOn P (Icc a b))
    (hQc : ContinuousOn Q (Icc a b)) (hv : IsSturmSolOn P Q (Icc a b) v V)
    (hnt : ∃ t ∈ Icc a b, v t ≠ 0) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Icc a b) (hc₂ : c₂ ∈ Icc a b)
    (h12 : c₁ < c₂) (hv1 : v c₁ = 0) (hv2 : v c₂ = 0) :
    ∃ d ∈ Ioc c₁ c₂, v d = 0 ∧ ∀ t ∈ Ioo c₁ d, v t ≠ 0 := by
  have hV1 : V c₁ / P c₁ ≠ 0 :=
    div_ne_zero (hv.quasiDeriv_ne_zero hP hPc hQc hnt hc₁ hv1) (hP c₁ hc₁)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hv c₁ hc₁).1.eventually_ne hV1 (c := 0)))
  set e := min (ε / 2) ((c₂ - c₁) / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have he1 : e ≤ ε / 2 := min_le_left _ _
  have he2 : e ≤ (c₂ - c₁) / 2 := min_le_right _ _
  have hsub : Icc (c₁ + e) c₂ ⊆ Icc a b := fun t ht => ⟨by linarith [hc₁.1, ht.1], ht.2.trans hc₂.2⟩
  set S := Icc (c₁ + e) c₂ ∩ v ⁻¹' {0} with hS
  have hSc : IsClosed S := (hv.continuousOn.1.mono hsub).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := ⟨c₂, ⟨by linarith, le_rfl⟩, hv2⟩
  have hSb : BddBelow S := ⟨c₁ + e, fun t ht => ht.1.1⟩
  have hd : sInf S ∈ S := hSc.csInf_mem hSne hSb
  refine ⟨sInf S, ⟨by linarith [hd.1.1], hd.1.2⟩, hd.2, fun t ht => ?_⟩
  by_cases hte : t < c₁ + e
  · have htI : t ∈ Icc a b := ⟨by linarith [hc₁.1, ht.1], by linarith [hc₂.2]⟩
    refine hball (by rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith) ⟨htI, ?_⟩
    exact fun h => lt_irrefl c₁ (by rw [mem_singleton_iff] at h; linarith [ht.1])
  · intro h0
    have htS : t ∈ S := ⟨⟨not_lt.mp hte, by linarith [ht.2, hd.1.2]⟩, h0⟩
    linarith [csInf_le hSb htS, ht.2]

/-- The Wronskian of two solutions of the same equation is constant. -/
theorem wronskian_eq (hu : IsSturmSolOn P Q (Icc a b) u U) (hv : IsSturmSolOn P Q (Icc a b) v V)
    {t : ℝ} (ht : t ∈ Icc a b) : U t * v t - u t * V t = U a * v a - u a * V a := by
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun t => U t * v t - u t * V t) 0 (Icc a b) s :=
    fun s hs => (hu.hasDerivWithinAt_wronskian hv hs).congr_deriv (by ring)
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  exact le_antisymm
    (antitoneOn_Icc_of_hasDerivWithinAt (f' := fun _ => 0) hd (fun _ _ => le_rfl) ha ht ht.1)
    (monotoneOn_Icc_of_hasDerivWithinAt (f' := fun _ => 0) hd (fun _ _ => le_rfl) ha ht ht.1)

/-- Existence part of the separation theorem. -/
theorem exists_zero_of_wronskian_ne_zero (hab : a < b) (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hu : IsSturmSolOn P Q (Icc a b) u U) (hv : IsSturmSolOn P Q (Icc a b) v V)
    (hua : u a = 0) (hub : u b = 0) (hu0 : ∀ t ∈ Ioo a b, u t ≠ 0)
    (hW : U a * v a - u a * V a ≠ 0) : ∃ c ∈ Ioo a b, v c = 0 := by
  rcases sturm_comparison hab hP hPc hQc hQc (fun _ _ => le_rfl) hu hv hua hub hu0 with h | h
  · exact h
  · obtain ⟨-, k, hk⟩ := h
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    exact absurd (by rw [(hk a ha).1, (hk a ha).2]; ring) hW

/-- **Sturm separation theorem.** Let `(u, U)` and `(v, V)` be linearly independent solutions of
`(P y')' + Q y = 0` (nonzero Wronskian), with `P > 0`, `P`, `Q` continuous on `[a, b]`. If `a < b`
are consecutive zeros of `u`, then `v` has exactly one zero in `(a, b)`. -/
theorem sturm_separation (hab : a < b) (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hu : IsSturmSolOn P Q (Icc a b) u U) (hv : IsSturmSolOn P Q (Icc a b) v V)
    (hua : u a = 0) (hub : u b = 0) (hu0 : ∀ t ∈ Ioo a b, u t ≠ 0)
    (hW : U a * v a - u a * V a ≠ 0) : ∃! c, c ∈ Ioo a b ∧ v c = 0 := by
  obtain ⟨c, hc, hvc⟩ := exists_zero_of_wronskian_ne_zero hab hP hPc hQc hu hv hua hub hu0 hW
  refine ⟨c, ⟨hc, hvc⟩, fun c' ⟨hc', hvc'⟩ => ?_⟩
  have hP0 : ∀ t ∈ Icc a b, P t ≠ 0 := fun t ht => (hP t ht).ne'
  have hnt : ∃ t ∈ Icc a b, v t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hW (by rw [hua, hcon a (left_mem_Icc.mpr hab.le)]; ring)
  -- two distinct zeros `c₁ < c₂` of `v` would force a zero of `u` between them
  have key : ∀ c₁ c₂, c₁ ∈ Ioo a b → c₂ ∈ Ioo a b → c₁ < c₂ → v c₁ = 0 → v c₂ = 0 → False := by
    intro c₁ c₂ h1 h2 h12 hv1 hv2
    obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero hP0 hPc hQc hv hnt (Ioo_subset_Icc_self h1)
      (Ioo_subset_Icc_self h2) h12 hv1 hv2
    have hsub : Icc c₁ d ⊆ Icc a b := Icc_subset_Icc h1.1.le (hd.2.trans h2.2.le)
    have hWc : V c₁ * u c₁ - v c₁ * U c₁ ≠ 0 := by
      have := wronskian_eq hu hv (Ioo_subset_Icc_self h1)
      rw [hv1] at this ⊢
      intro h
      apply hW
      rw [← this]
      linarith
    obtain ⟨e, he, hue⟩ := exists_zero_of_wronskian_ne_zero hd.1 (fun t ht => hP t (hsub ht))
      (hPc.mono hsub) (hQc.mono hsub) (hv.mono hsub) (hu.mono hsub) hv1 hvd hvne hWc
    exact hu0 e ⟨h1.1.trans he.1, he.2.trans_le (hd.2.trans h2.2.le)⟩ hue
  rcases lt_trichotomy c' c with h | h | h
  · exact (key c' c hc' hc h hvc' hvc).elim
  · exact h
  · exact (key c c' hc hc' h hvc hvc').elim

end Separation

section Oscillation

variable {P Q v V : ℝ → ℝ} {a b m : ℝ}

/-- `sin (m (t - a))` solves `u'' + m² u = 0`. -/
theorem isSturmSolOn_sin (s : Set ℝ) (a m : ℝ) :
    IsSturmSolOn (fun _ => 1) (fun _ => m ^ 2) s (fun t => Real.sin (m * (t - a)))
      (fun t => m * Real.cos (m * (t - a))) := by
  intro t _
  have hlin : HasDerivAt (fun t => m * (t - a)) m t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul m
  refine ⟨((Real.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv (by ring),
    (((Real.hasDerivAt_cos _).comp t hlin).const_mul m).hasDerivWithinAt.congr_deriv (by ring)⟩

/-- **Oscillation.** If `Q ≥ m² > 0` on `[a, a + π/m]`, every solution of `v'' + Q v = 0` vanishes
somewhere in `[a, a + π/m]`. -/
theorem exists_zero_of_le_Q (hm : 0 < m) (hQc : ContinuousOn Q (Icc a (a + π / m)))
    (hQ : ∀ t ∈ Icc a (a + π / m), m ^ 2 ≤ Q t)
    (hv : IsSturmSolOn (fun _ => 1) Q (Icc a (a + π / m)) v V) :
    ∃ c ∈ Icc a (a + π / m), v c = 0 := by
  have hπm : 0 < π / m := div_pos Real.pi_pos hm
  have hab : a < a + π / m := by linarith
  have hsin := isSturmSolOn_sin (Icc a (a + π / m)) a m
  have hu0 : ∀ t ∈ Ioo a (a + π / m), Real.sin (m * (t - a)) ≠ 0 := fun t ht => by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm (by linarith [ht.1])) ?_).ne'
    calc m * (t - a) < m * (π / m) := mul_lt_mul_of_pos_left (by linarith [ht.2]) hm
      _ = π := by field_simp
  have hend : Real.sin (m * (a + π / m - a)) = 0 := by
    rw [show m * (a + π / m - a) = π by field_simp; ring]; exact Real.sin_pi
  rcases sturm_comparison hab (fun _ _ => one_pos) continuousOn_const continuousOn_const hQc hQ hsin
    hv (by simp) hend hu0 with ⟨c, hc, hvc⟩ | ⟨-, k, hk⟩
  · exact ⟨c, Ioo_subset_Icc_self hc, hvc⟩
  · exact ⟨a, left_mem_Icc.mpr hab.le, by rw [(hk a (left_mem_Icc.mpr hab.le)).1]; simp⟩

/-- **Spacing of zeros.** If `Q ≤ m²` on `[a, b]`, `m > 0`, and `a < b` are consecutive zeros of a
solution of `v'' + Q v = 0`, then `b - a ≥ π / m`. -/
theorem le_sub_of_Q_le (hm : 0 < m) (hab : a < b) (hQc : ContinuousOn Q (Icc a b))
    (hQ : ∀ t ∈ Icc a b, Q t ≤ m ^ 2) (hv : IsSturmSolOn (fun _ => 1) Q (Icc a b) v V)
    (hva : v a = 0) (hvb : v b = 0) (hv0 : ∀ t ∈ Ioo a b, v t ≠ 0) : π / m ≤ b - a := by
  by_contra hlt
  push Not at hlt
  have hpos : ∀ t ∈ Ioc a b, 0 < Real.sin (m * (t - a)) := fun t ht => by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hm (by linarith [ht.1])) ?_
    calc m * (t - a) ≤ m * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hm.le
      _ < m * (π / m) := mul_lt_mul_of_pos_left hlt hm
      _ = π := by field_simp
  rcases sturm_comparison hab (fun _ _ => one_pos) continuousOn_const hQc continuousOn_const hQ hv
    (isSturmSolOn_sin (Icc a b) a m) hva hvb hv0 with ⟨c, hc, hsc⟩ | ⟨-, k, hk⟩
  · exact (hpos c (Ioo_subset_Ioc_self hc)).ne' hsc
  · have h := (hk b (right_mem_Icc.mpr hab.le)).1
    rw [hvb, mul_zero] at h
    exact (hpos b ⟨hab, le_rfl⟩).ne' h

/-- **Nonoscillation.** If `Q ≤ 0` on `[a, b]`, a nontrivial solution of `(P v')' + Q v = 0` has at
most one zero in `[a, b]`. -/
theorem subsingleton_zeros_of_Q_nonpos (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hQ : ∀ t ∈ Icc a b, Q t ≤ 0) (hv : IsSturmSolOn P Q (Icc a b) v V)
    (hnt : ∃ t ∈ Icc a b, v t ≠ 0) : {t ∈ Icc a b | v t = 0}.Subsingleton := by
  have hP0 : ∀ t ∈ Icc a b, P t ≠ 0 := fun t ht => (hP t ht).ne'
  have key : ∀ c₁ c₂, c₁ ∈ Icc a b → c₂ ∈ Icc a b → c₁ < c₂ → v c₁ = 0 → v c₂ = 0 → False := by
    intro c₁ c₂ h1 h2 h12 hv1 hv2
    obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero hP0 hPc hQc hv hnt h1 h2 h12 hv1 hv2
    have hsub : Icc c₁ d ⊆ Icc a b := Icc_subset_Icc h1.1 (hd.2.trans h2.2)
    have hone : IsSturmSolOn P (fun _ => 0) (Icc c₁ d) (fun _ => 1) (fun _ => 0) := fun t _ =>
      ⟨(hasDerivWithinAt_const _ _ _).congr_deriv (by simp),
        (hasDerivWithinAt_const _ _ _).congr_deriv (by simp)⟩
    rcases sturm_comparison hd.1 (fun t ht => hP t (hsub ht)) (hPc.mono hsub) (hQc.mono hsub)
      continuousOn_const (fun t ht => hQ t (hsub ht)) (hv.mono hsub) hone hv1 hvd hvne with
      ⟨c, -, hc⟩ | ⟨-, k, hk⟩
    · exact one_ne_zero hc
    · have h := (hk c₁ (left_mem_Icc.mpr hd.1.le)).1
      rw [hv1, mul_zero] at h
      exact one_ne_zero h
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · exact (key x y hx.1 hy.1 h hx.2 hy.2).elim
  · exact h
  · exact (key y x hy.1 hx.1 h hy.2 hx.2).elim

end Oscillation

end ODE
