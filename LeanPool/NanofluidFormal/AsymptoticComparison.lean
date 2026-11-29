/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
Formalization of `paper/main.tex`, Lemma 1 (asymptotic comparison):

  Let `c, h₀` be `C¹` on `[ξ₀, ∞)` with `c > 0`, `∫^∞ c = ∞`, `h₀ ≠ 0` and `(h₀/c)' = o(h₀)`.
  If `y' + c y = h₀ (1 + o(1))` then `y = (h₀/c)(1 + o(1))`.

The formal version is slightly more general: only continuity of `c, h₀` and differentiability of
`h₀/c` are assumed (this is implied by `c, h₀ ∈ C¹`, `c > 0`), and `y` need only be
differentiable.  The proof is by comparison: with `E = ∫ c`, `N = e^E h₀/c`, `W = e^E y - N`, the
functions `4ηN ± W` are eventually nondecreasing, and `N → ∞`.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Asymptotic

/-- A continuous function without zeros on `[a, ∞)` has constant sign there. -/
lemma pos_or_neg_of_continuousOn {h : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn h (Ici a))
    (hne : ∀ x ∈ Ici a, h x ≠ 0) :
    (∀ x ∈ Ici a, 0 < h x) ∨ (∀ x ∈ Ici a, h x < 0) := by
  rcases lt_or_gt_of_ne (hne a (mem_Ici.mpr le_rfl)) with ha | ha
  · right
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (mem_Ici.mp hx)
      (hc.mono Icc_subset_Ici_self) ⟨ha.le, hcon⟩
    exact hne z hz.1 hz0
  · left
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (mem_Ici.mp hx)
      (hc.mono Icc_subset_Ici_self) ⟨hcon, ha.le⟩
    exact hne z hz.1 hz0

/-- Monotonicity on `[X, ∞)` from a nonnegative derivative on `(X, ∞)`. -/
lemma monotoneOn_Ici_of_hasDerivAt {g g' : ℝ → ℝ} {X : ℝ} (hcont : ContinuousOn g (Ici X))
    (hd : ∀ x ∈ Ioi X, HasDerivAt g (g' x) x) (hnn : ∀ x ∈ Ioi X, 0 ≤ g' x) :
    MonotoneOn g (Ici X) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici X) hcont
  · rw [interior_Ici]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro x hx; rw [(hd x hx).deriv]; exact hnn x hx

/-- A continuous function bounded below by `m > 0` on `[a, ∞)` has divergent integral. -/
lemma tendsto_integral_of_ge {c : ℝ → ℝ} {a m : ℝ} (hm : 0 < m) (hc : ContinuousOn c (Ici a))
    (hge : ∀ x ∈ Ici a, m ≤ c x) :
    Tendsto (fun x => ∫ t in a..x, c t) atTop atTop := by
  have hlow : ∀ x, a ≤ x → m * (x - a) ≤ ∫ t in a..x, c t := by
    intro x hx
    have := intervalIntegral.integral_mono_on hx (continuous_const.intervalIntegrable (μ :=
        MeasureTheory.volume) a x)
      ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)
      (fun t ht => hge t ht.1)
    simpa [intervalIntegral.integral_const, mul_comm] using this
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨a, hlow⟩) ?_
  exact Tendsto.const_mul_atTop hm (tendsto_atTop_add_const_right _ (-a) tendsto_id)

/-- Lemma 1 in the case `h₀ > 0`. -/
theorem asym_comparison_pos {c h₀ k y y' : ℝ → ℝ} {ξ₀ : ℝ}
    (hc : ContinuousOn c (Ici ξ₀)) (hcpos : ∀ x ∈ Ici ξ₀, 0 < c x)
    (hcint : Tendsto (fun x => ∫ t in ξ₀..x, c t) atTop atTop)
    (hh₀pos : ∀ x ∈ Ici ξ₀, 0 < h₀ x)
    (hk : ∀ x ∈ Ici ξ₀, HasDerivAt (fun x => h₀ x / c x) (k x) x) (hko : k =o[atTop] h₀)
    (hy : ∀ x ∈ Ici ξ₀, HasDerivAt y (y' x) x)
    (hr : (fun x => y' x + c x * y x - h₀ x) =o[atTop] h₀) :
    (fun x => y x - h₀ x / c x) =o[atTop] (fun x => h₀ x / c x) := by
  -- integrating factor, built from a continuous extension of `c`
  set c' : ℝ → ℝ := fun x => c (max x ξ₀) with hc'
  have hc'cont : Continuous c' :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun x => mem_Ici.mpr (le_max_right _
        _))
  have hc'eq : ∀ x ∈ Ici ξ₀, c' x = c x := fun x hx => by
    simp [hc', max_eq_left (mem_Ici.mp hx)]
  set E : ℝ → ℝ := fun x => ∫ t in ξ₀..x, c' t with hE
  have hEd : ∀ x, HasDerivAt E (c' x) x := fun x =>
    (hc'cont.integral_hasStrictDerivAt ξ₀ x).hasDerivAt
  have hEtend : Tendsto E atTop atTop := by
    refine hcint.congr' (eventually_atTop.mpr ⟨ξ₀, fun x hx => ?_⟩)
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    exact (hc'eq t ht.1).symm
  set N : ℝ → ℝ := fun x => exp (E x) * (h₀ x / c x) with hN
  set W : ℝ → ℝ := fun x => exp (E x) * y x - N x with hW
  have hNd : ∀ x ∈ Ici ξ₀, HasDerivAt N (exp (E x) * (h₀ x + k x)) x := by
    intro x hx
    have := ((hEd x).exp).mul (hk x hx)
    convert this using 1
    rw [hc'eq x hx]
    field_simp [(hcpos x hx).ne']
  have hWd : ∀ x ∈ Ici ξ₀, HasDerivAt W
      (exp (E x) * ((y' x + c x * y x - h₀ x) - k x)) x := by
    intro x hx
    have := (((hEd x).exp).mul (hy x hx)).sub (hNd x hx)
    convert this using 1
    rw [hc'eq x hx]
    ring
  have hNpos : ∀ x ∈ Ici ξ₀, 0 < N x := fun x hx =>
    mul_pos (exp_pos _) (div_pos (hh₀pos x hx) (hcpos x hx))
  refine IsLittleO.of_bound fun η hη => ?_
  -- choose `X` beyond which the error terms are small
  have hk' := hko.def (show (0 : ℝ) < min (1 / 2) (η / 10) by positivity)
  have hr' := hr.def (show (0 : ℝ) < η / 10 by positivity)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hk'.and hr')
  set X := max X₁ ξ₀ with hX
  have hXξ : ξ₀ ≤ X := le_max_right _ _
  have hbounds : ∀ x, X ≤ x → |k x| ≤ min (1 / 2) (η / 10) * h₀ x ∧
      |y' x + c x * y x - h₀ x| ≤ η / 10 * h₀ x := by
    intro x hx
    have h1 := hX₁ x ((le_max_left _ _).trans hx)
    have hpos := hh₀pos x (hXξ.trans hx)
    simp only [Real.norm_eq_abs, abs_of_pos hpos] at h1
    exact h1
  -- lower bound for `N'`
  have hN'low : ∀ x, X ≤ x → exp (E x) * h₀ x / 2 ≤ exp (E x) * (h₀ x + k x) := by
    intro x hx
    have := (hbounds x hx).1
    have hk1 : -(h₀ x / 2) ≤ k x := by
      have : |k x| ≤ 1 / 2 * h₀ x :=
        this.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (hh₀pos x (hXξ.trans hx)).le)
      linarith [neg_abs_le (k x)]
    have := exp_pos (E x)
    nlinarith
  -- `|W'| ≤ (η/2.5) N'` beyond `X`
  have hW'le : ∀ x, X ≤ x → |exp (E x) * ((y' x + c x * y x - h₀ x) - k x)| ≤
      (2 * η / 5) * (exp (E x) * (h₀ x + k x)) := by
    intro x hx
    obtain ⟨hk1, hr1⟩ := hbounds x hx
    have hpos := hh₀pos x (hXξ.trans hx)
    have hk2 : |k x| ≤ η / 10 * h₀ x :=
      hk1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le)
    have htri : |(y' x + c x * y x - h₀ x) - k x| ≤ η / 5 * h₀ x := by
      have := abs_sub (y' x + c x * y x - h₀ x) (k x)
      linarith
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have := hN'low x hx
    have he := exp_pos (E x)
    calc exp (E x) * |(y' x + c x * y x - h₀ x) - k x| ≤ exp (E x) * (η / 5 * h₀ x) :=
          mul_le_mul_of_nonneg_left htri he.le
      _ = (2 * η / 5) * (exp (E x) * h₀ x / 2) := by ring
      _ ≤ (2 * η / 5) * (exp (E x) * (h₀ x + k x)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have hcontW : ContinuousOn W (Ici X) := fun x hx =>
    (hWd x (hXξ.trans hx)).continuousAt.continuousWithinAt
  have hcontN : ContinuousOn N (Ici X) := fun x hx =>
    (hNd x (hXξ.trans hx)).continuousAt.continuousWithinAt
  -- the comparison functions `(2η/5) N ± W` are nondecreasing
  have hmono1 : MonotoneOn (fun x => (2 * η / 5) * N x - W x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt ((continuousOn_const.mul hcontN).sub hcontW)
      (fun x hx => ((hNd x (hXξ.trans (le_of_lt hx))).const_mul _).fun_sub
        (hWd x (hXξ.trans (le_of_lt hx)))) (fun x hx => ?_)
    have := hW'le x (le_of_lt hx)
    linarith [le_abs_self (exp (E x) * ((y' x + c x * y x - h₀ x) - k x))]
  have hmono2 : MonotoneOn (fun x => (2 * η / 5) * N x + W x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt ((continuousOn_const.mul hcontN).add hcontW)
      (fun x hx => ((hNd x (hXξ.trans (le_of_lt hx))).const_mul _).fun_add
        (hWd x (hXξ.trans (le_of_lt hx)))) (fun x hx => ?_)
    have := hW'le x (le_of_lt hx)
    linarith [neg_abs_le (exp (E x) * ((y' x + c x * y x - h₀ x) - k x))]
  have hWbound : ∀ x, X ≤ x → |W x| ≤ |W X| + (2 * η / 5) * N x := by
    intro x hx
    have h1 := hmono1 ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr hx) hx
    have h2 := hmono2 ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr hx) hx
    have hNX := hNpos X (mem_Ici.mpr hXξ)
    simp only at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (W X), le_abs_self (W X), neg_abs_le (W X)]
  -- `N → ∞`
  have hNtend : Tendsto N atTop atTop := by
    set M : ℝ → ℝ := fun x => N x * exp (-(E x / 2)) with hM
    have hMmono : MonotoneOn M (Ici X) := by
      refine monotoneOn_Ici_of_hasDerivAt
        (hcontN.mul (by fun_prop : Continuous fun x => exp (-(E x / 2))).continuousOn)
        (fun x hx => (hNd x (hXξ.trans (le_of_lt hx))).fun_mul
          (((hEd x).div_const 2).fun_neg.exp)) (fun x hx => ?_)
      have hxξ : x ∈ Ici ξ₀ := hXξ.trans (le_of_lt hx)
      have h1 := hN'low x (le_of_lt hx)
      rw [hc'eq x hxξ]
      have hcx := hcpos x hxξ
      have : exp (E x) * (h₀ x + k x) - N x * (c x / 2) ≥ 0 := by
        simp only [hN]
        have : exp (E x) * (h₀ x / c x) * (c x / 2) = exp (E x) * h₀ x / 2 := by
          field_simp
        linarith
      have he := exp_pos (-(E x / 2))
      nlinarith [mul_nonneg this he.le]
    have hMX : 0 < M X := mul_pos (hNpos X (mem_Ici.mpr hXξ)) (exp_pos _)
    have hlow : ∀ x, X ≤ x → M X * exp (E x / 2) ≤ N x := by
      intro x hx
      have := hMmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
      simp only [hM] at this ⊢
      calc N X * exp (-(E X / 2)) * exp (E x / 2) ≤
            N x * exp (-(E x / 2)) * exp (E x / 2) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = N x := by rw [mul_assoc, ← exp_add]; simp
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨X, hlow⟩) ?_
    exact (tendsto_exp_atTop.comp (hEtend.atTop_div_const two_pos)).const_mul_atTop hMX
  -- conclude
  have hev : ∀ᶠ x in atTop, |W X| ≤ (3 * η / 5) * N x :=
    hNtend.eventually_ge_atTop (|W X| / (3 * η / 5)) |>.mono fun x hx => by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hx
  filter_upwards [hev, eventually_ge_atTop X] with x hx hxX
  have hxξ : x ∈ Ici ξ₀ := hXξ.trans hxX
  have hWx := hWbound x hxX
  have heq : y x - h₀ x / c x = exp (-E x) * W x := by
    simp only [hW, hN]; rw [mul_sub, ← mul_assoc, ← mul_assoc, ← exp_add]; simp
  have heq2 : h₀ x / c x = exp (-E x) * N x := by
    simp only [hN]; rw [← mul_assoc, ← exp_add]; simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, heq2, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    abs_of_pos (hNpos x hxξ)]
  have he := exp_pos (-E x)
  calc exp (-E x) * |W x| ≤ exp (-E x) * (η * N x) :=
        mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = η * (exp (-E x) * N x) := by ring

/-- **Lemma 1 (asymptotic comparison).** Let `c, h₀` be continuous on `[ξ₀, ∞)` with `c > 0`,
`∫_{ξ₀}^∞ c = ∞`, `h₀ ≠ 0`, and let `h₀/c` have derivative `k = o(h₀)`. If `y' + c y ∼ h₀`,
then `y ∼ h₀/c`. -/
theorem asym_comparison {c h₀ k y y' : ℝ → ℝ} {ξ₀ : ℝ}
    (hc : ContinuousOn c (Ici ξ₀)) (hcpos : ∀ x ∈ Ici ξ₀, 0 < c x)
    (hcint : Tendsto (fun x => ∫ t in ξ₀..x, c t) atTop atTop)
    (hh₀ : ContinuousOn h₀ (Ici ξ₀)) (hh₀ne : ∀ x ∈ Ici ξ₀, h₀ x ≠ 0)
    (hk : ∀ x ∈ Ici ξ₀, HasDerivAt (fun x => h₀ x / c x) (k x) x) (hko : k =o[atTop] h₀)
    (hy : ∀ x ∈ Ici ξ₀, HasDerivAt y (y' x) x)
    (hyeq : IsEquivalent atTop (fun x => y' x + c x * y x) h₀) :
    IsEquivalent atTop y (fun x => h₀ x / c x) := by
  have hr : (fun x => y' x + c x * y x - h₀ x) =o[atTop] h₀ := hyeq
  rcases pos_or_neg_of_continuousOn hh₀ hh₀ne with hpos | hneg
  · exact asym_comparison_pos hc hcpos hcint hpos hk hko hy hr
  · have := asym_comparison_pos (h₀ := fun x => -h₀ x) (k := fun x => -k x)
      (y := fun x => -y x) (y' := fun x => -y' x) hc hcpos hcint
      (fun x hx => neg_pos.mpr (hneg x hx))
      (fun x hx => (hk x hx).fun_neg.congr_of_eventuallyEq
        (Eventually.of_forall fun z => neg_div (c z) (h₀ z)))
      (by simpa using hko.neg_left.neg_right)
      (fun x hx => (hy x hx).fun_neg)
      (by
        have := hr.neg_left.neg_right
        refine this.congr_left fun x => ?_
        ring)
    have h2 := this.neg_left.neg_right
    refine h2.congr (fun x => ?_) (fun x => ?_) <;> simp [neg_div]; ring

end Nanofluid.Asymptotic
