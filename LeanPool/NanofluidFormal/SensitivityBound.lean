/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
Formalization of `paper/main.tex`, Section 3: Proposition 1 (sensitivity bound) and
Corollary 1 (finite shape differences).

Mathematical content.  For a fixed, nondecreasing, non-constant drift `f ≥ 0` put
`Φ(x) = ∫₀ˣ f`, `u = εΦ`, `I(ε) = ∫₀^∞ e^{-εΦ}`, `J(ε) = ∫₀^∞ Φ e^{-εΦ}`. Then

* every solution of `D H'' + c f H' = 0`, `H(0) = 1`, `H(∞) = 0` has `-D H'(0) = D / I(c/D)`;
* `I` is differentiable with `I' = -J`;
* `0 < ⟨u⟩ := εJ/I < 1` (the convexity / integration-by-parts argument of the paper);
* hence `∂ ln Nu / ∂ ln A₆ = (A₆/D)(1 - ⟨u⟩) ∈ (0, A₆/D)`, and the finite-difference form.

The curved-sheet case is reduced to the flat one by the substitution `s = ln(R/κ)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace Nanofluid.Sensitivity

/-! ### Abstract drift and the quadrature functionals -/

/-- Hypotheses on the (extended) drift used in the core argument: continuous, nondecreasing,
nonnegative at the wall and not constant. -/
structure Drift (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  nonneg : 0 ≤ f 0
  nonconst : ∃ x₀, f 0 < f x₀

/-- `Φ(x) = ∫₀ˣ f`. -/
noncomputable def Φ (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

/-- `I(ε) = ∫₀^∞ exp(-ε Φ)`. -/
noncomputable def I (f : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), exp (-(ε * Φ f x))

/-- `J(ε) = ∫₀^∞ Φ exp(-ε Φ)`. -/
noncomputable def J (f : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), Φ f x * exp (-(ε * Φ f x))

/-- The mean `⟨u⟩ = ∫ u e^{-u} / ∫ e^{-u}` with `u = ε Φ`. -/
noncomputable def meanU (f : ℝ → ℝ) (ε : ℝ) : ℝ := ε * J f ε / I f ε

variable {f : ℝ → ℝ}

lemma Drift.hasDerivAt_Φ (hf : Drift f) (x : ℝ) : HasDerivAt (Φ f) (f x) x :=
  (hf.cont.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Drift.continuous_Φ (hf : Drift f) : Continuous (Φ f) :=
  continuous_iff_continuousAt.2 fun x => (hf.hasDerivAt_Φ x).continuousAt

@[simp] lemma Φ_zero : Φ f 0 = 0 := by simp [Φ]

lemma Drift.nonneg_of_nonneg (hf : Drift f) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.nonneg.trans (hf.mono hx)

lemma Drift.Φ_nonneg (hf : Drift f) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Φ f x :=
  intervalIntegral.integral_nonneg hx fun _ ht => hf.nonneg_of_nonneg ht.1

/-- `Φ(x) ≤ x f(x)` for `x ≥ 0` (monotonicity of `f`; this is `u ≤ s u_s` in the paper). -/
lemma Drift.Φ_le (hf : Drift f) {x : ℝ} (hx : 0 ≤ x) : Φ f x ≤ x * f x := by
  have h := intervalIntegral.integral_mono_on hx (hf.cont.intervalIntegrable (μ := volume) 0 x)
    (continuous_const.intervalIntegrable (μ := volume) 0 x) (fun t ht => hf.mono ht.2)
  simpa [Φ, mul_comm] using h

/-- A point `x₀ > 0` with `f 0 < f x₀`. -/
lemma Drift.exists_pos (hf : Drift f) : ∃ x₀, 0 < x₀ ∧ f 0 < f x₀ := by
  obtain ⟨x₀, hx₀⟩ := hf.nonconst
  refine ⟨x₀, ?_, hx₀⟩
  by_contra h
  exact absurd (hf.mono (not_lt.mp h)) (not_le.mpr hx₀)

/-- Strict form of `Φ(x) ≤ x f(x)` beyond a point where `f` has increased. -/
lemma Drift.Φ_lt (hf : Drift f) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hfx₀ : f 0 < f x₀) (hx : x₀ ≤ x) :
    Φ f x < x * f x := by
  have hx' : 0 < x := hx₀.trans_le hx
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx'
    hf.cont.continuousOn continuousOn_const (fun t ht => hf.mono ht.2)
    ⟨0, ⟨le_rfl, hx'.le⟩, hfx₀.trans_le (hf.mono hx)⟩
  simpa [Φ, mul_comm] using h

/-- Linear lower bound `Φ(x) ≥ f(x₀)(x - x₀)` for `x ≥ 0`. -/
lemma Drift.Φ_lower (hf : Drift f) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) :
    f x₀ * (x - x₀) ≤ Φ f x := by
  rcases le_total x₀ x with h | h
  · have hsplit : Φ f x = Φ f x₀ + ∫ t in x₀..x, f t :=
      (integral_add_adjacent_intervals (hf.cont.intervalIntegrable 0 x₀)
        (hf.cont.intervalIntegrable x₀ x)).symm
    have h2 : ∫ t in x₀..x, f x₀ ≤ ∫ t in x₀..x, f t :=
      intervalIntegral.integral_mono_on h (continuous_const.intervalIntegrable _ _)
        (hf.cont.intervalIntegrable _ _) (fun t ht => hf.mono ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    rw [hsplit]
    nlinarith [hf.Φ_nonneg hx₀]
  · have : f x₀ * (x - x₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hf.nonneg_of_nonneg hx₀) (by linarith)
    exact this.trans (hf.Φ_nonneg hx)

/-- Exponential majorant of the integrand. -/
lemma Drift.exp_le (hf : Drift f) {ε x₀ x : ℝ} (hε : 0 < ε) (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) :
    exp (-(ε * Φ f x)) ≤ exp (ε * f x₀ * x₀) * exp (-(ε * f x₀) * x) := by
  rw [← exp_add]
  apply exp_le_exp.mpr
  have := hf.Φ_lower hx₀ hx
  nlinarith

lemma Drift.integrableOn_exp (hf : Drift f) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x => exp (-(ε * Φ f x))) (Ioi 0) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf.exists_pos
  have hm : 0 < f x₀ := hf.nonneg.trans_lt hfx₀
  have hg : IntegrableOn (fun x => exp (ε * f x₀ * x₀) * exp (-(ε * f x₀) * x)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
  refine hg.mono' ?_ ?_
  · exact (continuous_exp.comp ((continuous_const.mul hf.continuous_Φ).neg)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hf.exp_le hε hx₀.le (le_of_lt hx)

/-- `t e^{-εt} ≤ (2/ε) e^{-εt/2}` for `t ≥ 0`. -/
lemma mul_exp_neg_le {ε t : ℝ} (hε : 0 < ε) :
    t * exp (-(ε * t)) ≤ 2 / ε * exp (-(ε / 2 * t)) := by
  have h1 : exp (-(ε / 2 * t)) = exp (ε / 2 * t) * exp (-(ε * t)) := by
    rw [← exp_add]; ring_nf
  rw [h1, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h2 := add_one_le_exp (ε / 2 * t)
  calc t ≤ 2 / ε * (ε / 2 * t + 1) := by
        rw [mul_add, ← mul_assoc, div_mul_div_comm, mul_comm 2 ε, div_self (by positivity)]
        have : (0 : ℝ) ≤ 2 / ε * 1 := by positivity
        linarith
    _ ≤ 2 / ε * exp (ε / 2 * t) := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma Drift.integrableOn_Φ_exp (hf : Drift f) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x => Φ f x * exp (-(ε * Φ f x))) (Ioi 0) := by
  have hg := (hf.integrableOn_exp (ε := ε / 2) (by positivity)).const_mul (2 / ε)
  refine hg.mono' ?_ ?_
  · exact (hf.continuous_Φ.mul (continuous_exp.comp
      ((continuous_const.mul hf.continuous_Φ).neg))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    have hΦ := hf.Φ_nonneg (le_of_lt hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΦ (exp_pos _).le)]
    exact mul_exp_neg_le hε

lemma Drift.I_pos (hf : Drift f) {ε : ℝ} (hε : 0 < ε) : 0 < I f ε := by
  unfold I
  rw [integral_pos_iff_support_of_nonneg (fun x => (exp_pos _).le) (hf.integrableOn_exp hε)]
  have : Function.support (fun x => exp (-(ε * Φ f x))) = univ :=
    Set.eq_univ_of_forall fun x => Function.mem_support.mpr (exp_pos _).ne'
  rw [this, Measure.restrict_apply_univ, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma Drift.J_pos (hf : Drift f) {ε : ℝ} (hε : 0 < ε) : 0 < J f ε := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf.exists_pos
  have hm : 0 < f x₀ := hf.nonneg.trans_lt hfx₀
  unfold J
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (hf.Φ_nonneg (le_of_lt hx)) (exp_pos _).le) (hf.integrableOn_Φ_exp hε)]
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (2 * x₀)) ?_)
  · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · intro x hx
    simp only [mem_Ioi] at hx
    refine ⟨?_, by simp only [mem_Ioi]; linarith⟩
    have h1 := hf.Φ_lower hx₀.le (by linarith : (0 : ℝ) ≤ x)
    have h2 : 0 < f x₀ * (x - x₀) := mul_pos hm (by linarith)
    exact mul_ne_zero (by linarith) (exp_pos _).ne'

/-! ### Differentiation under the integral sign: `I' = -J` -/

theorem Drift.hasDerivAt_I (hf : Drift f) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    HasDerivAt (I f) (-J f ε₀) ε₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun ε x => exp (-(ε * Φ f x)))
    (F' := fun ε x => -(Φ f x * exp (-(ε * Φ f x))))
    (bound := fun x => Φ f x * exp (-(ε₀ / 2 * Φ f x)))
    (x₀ := ε₀) (s := Ioi (ε₀ / 2)) (Ioi_mem_nhds (half_lt_self hε₀))
    (Eventually.of_forall fun ε =>
      (continuous_exp.comp ((continuous_const.mul hf.continuous_Φ).neg)).aestronglyMeasurable)
    (hf.integrableOn_exp hε₀)
    ((hf.continuous_Φ.mul (continuous_exp.comp
      ((continuous_const.mul hf.continuous_Φ).neg))).neg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ε hε => by
      have hΦ := hf.Φ_nonneg (le_of_lt hx)
      have hε' : ε₀ / 2 < ε := hε
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΦ (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hΦ)
    (hf.integrableOn_Φ_exp (half_pos hε₀))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ε _ => by
      have := (((hasDerivAt_id ε).mul_const (Φ f x)).fun_neg).exp
      convert this using 1 <;> simp only [id]; ring)
  have h2 := key.2
  unfold I J
  rw [MeasureTheory.integral_neg] at h2
  exact h2

/-! ### The strict mean bound `0 < ⟨u⟩ < 1` -/

theorem Drift.meanU_pos (hf : Drift f) {ε : ℝ} (hε : 0 < ε) : 0 < meanU f ε :=
  div_pos (mul_pos hε (hf.J_pos hε)) (hf.I_pos hε)

/-- The key inequality `ε J(ε) < I(ε)`, i.e. `∫ u e^{-u} < ∫ e^{-u}`
(integration by parts plus `u ≤ s u_s`, strict because `f` is not constant). -/
theorem Drift.eps_J_lt_I (hf : Drift f) {ε : ℝ} (hε : 0 < ε) : ε * J f ε < I f ε := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf.exists_pos
  -- the gap integrand
  set g : ℝ → ℝ := fun x => (ε * x * f x - ε * Φ f x) * exp (-(ε * Φ f x)) with hg
  have hgc : Continuous g := by
    simp only [hg]
    exact ((continuous_const.mul continuous_id).mul hf.cont |>.sub
      (continuous_const.mul hf.continuous_Φ)).mul
      (continuous_exp.comp ((continuous_const.mul hf.continuous_Φ).neg))
  have hg_nonneg : ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx => by
    have := hf.Φ_le hx
    exact mul_nonneg (by nlinarith) (exp_pos _).le
  have hg_pos : ∀ x, x₀ ≤ x → 0 < g x := fun x hx => by
    have := hf.Φ_lt hx₀ hfx₀ hx
    exact mul_pos (by nlinarith) (exp_pos _)
  -- the interval identity `∫₀ˣ (e^{-u} - u e^{-u}) = X e^{-u(X)} + ∫₀ˣ g`
  have hint : ∀ X, 0 ≤ X →
      ∫ x in (0 : ℝ)..X, (exp (-(ε * Φ f x)) - ε * (Φ f x * exp (-(ε * Φ f x)))) =
        X * exp (-(ε * Φ f X)) + ∫ x in (0 : ℝ)..X, g x := by
    intro X _
    have hk : ∀ x ∈ uIcc (0 : ℝ) X, HasDerivAt (fun x => x * exp (-(ε * Φ f x)))
        (exp (-(ε * Φ f x)) - ε * (Φ f x * exp (-(ε * Φ f x))) - g x) x := by
      intro x _
      have := (hasDerivAt_id x).fun_mul (((hf.hasDerivAt_Φ x).const_mul ε).fun_neg.exp)
      convert this using 1 <;> simp only [hg, id]; ring
    have hcont : Continuous fun x =>
        exp (-(ε * Φ f x)) - ε * (Φ f x * exp (-(ε * Φ f x))) - g x := by
      have hE : Continuous fun x => exp (-(ε * Φ f x)) :=
        continuous_exp.comp ((continuous_const.mul hf.continuous_Φ).neg)
      exact (hE.sub (continuous_const.mul (hf.continuous_Φ.mul hE))).sub hgc
    have hFTC := integral_eq_sub_of_hasDerivAt hk (hcont.intervalIntegrable 0 X)
    have hE : Continuous fun x => exp (-(ε * Φ f x)) :=
      continuous_exp.comp ((continuous_const.mul hf.continuous_Φ).neg)
    have hA : Continuous fun x => exp (-(ε * Φ f x)) - ε * (Φ f x * exp (-(ε * Φ f x))) :=
      hE.sub (continuous_const.mul (hf.continuous_Φ.mul hE))
    rw [intervalIntegral.integral_sub (hA.intervalIntegrable 0 X) (hgc.intervalIntegrable 0 X)]
      at hFTC
    simp only [zero_mul, sub_zero] at hFTC
    linarith
  -- a fixed positive lower bound for `∫₀ˣ g`
  set γ := ∫ x in x₀..(x₀ + 1), g x with hγ
  have hγpos : 0 < γ :=
    intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _)
      (fun x hx => hg_pos x (le_of_lt hx.1)) (by linarith)
  have hlow : ∀ X, x₀ + 1 ≤ X →
      γ ≤ ∫ x in (0 : ℝ)..X, (exp (-(ε * Φ f x)) - ε * (Φ f x * exp (-(ε * Φ f x)))) := by
    intro X hX
    rw [hint X (by linarith)]
    have h1 : γ ≤ ∫ x in (0 : ℝ)..X, g x := by
      apply intervalIntegral.integral_mono_interval hx₀.le (by linarith) hX
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hg_nonneg x (le_of_lt hx.1)
      · exact hgc.intervalIntegrable _ _
    have h2 : 0 ≤ X * exp (-(ε * Φ f X)) := mul_nonneg (by linarith) (exp_pos _).le
    linarith
  -- pass to the limit
  have hlim : Tendsto (fun X => ∫ x in (0 : ℝ)..X,
      (exp (-(ε * Φ f x)) - ε * (Φ f x * exp (-(ε * Φ f x))))) atTop
      (𝓝 (I f ε - ε * J f ε)) := by
    have hi := (hf.integrableOn_exp hε).sub ((hf.integrableOn_Φ_exp hε).const_mul ε)
    have := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
    simp only [Pi.sub_apply, id] at this
    rw [integral_sub (hf.integrableOn_exp hε) ((hf.integrableOn_Φ_exp hε).const_mul ε),
      MeasureTheory.integral_const_mul] at this
    exact this
  have : γ ≤ I f ε - ε * J f ε :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨x₀ + 1, hlow⟩)
  linarith

theorem Drift.meanU_lt_one (hf : Drift f) {ε : ℝ} (hε : 0 < ε) : meanU f ε < 1 :=
  (div_lt_one (hf.I_pos hε)).mpr (hf.eps_J_lt_I hε)

/-! ### From the boundary-value problem to the quadrature (flat case) -/

/-- Any solution of `D H'' + c f H' = 0` on `[0,∞)` with `H(0) = 1`, `H(∞) = 0` has
`H'(0) = -1 / I(c/D)`. -/
theorem Drift.deriv_zero_of_solution (hf : Drift f) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' x) (Ici 0) x)
    (hH' : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H' (H'' x) (Ici 0) x)
    (hode : ∀ x ∈ Ici (0 : ℝ), D * H'' x + c * f x * H' x = 0)
    (h0 : H 0 = 1) (hinf : Tendsto H atTop (𝓝 0)) :
    H' 0 = -1 / I f (c / D) := by
  set ε := c / D with hεdef
  have hε : 0 < ε := div_pos hc hD
  -- `H' e^{εΦ}` is constant
  have hconst : ∀ x, 0 ≤ x → H' x = H' 0 * exp (-(ε * Φ f x)) := by
    intro X hX
    set P : ℝ → ℝ := fun x => H' x * exp (ε * Φ f x) with hP
    have hPd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt P 0 (Ici 0) x := by
      intro x hx
      have h1 := (hH' x hx).mul (((hf.hasDerivAt_Φ x).const_mul ε).exp.hasDerivWithinAt
        (s := Ici 0))
      convert h1 using 1
      have := hode x hx
      have hH'' : H'' x = -(ε * f x * H' x) := by
        rw [hεdef]; field_simp; linarith
      rw [hH'']; ring
    have hPc : ContinuousOn P (Icc 0 X) := fun x hx =>
      ((hPd x hx.1).continuousWithinAt).mono Icc_subset_Ici_self
    have := constant_of_has_deriv_right_zero hPc
      (fun x hx => (hPd x hx.1).mono (Ici_subset_Ici.mpr hx.1)) X ⟨hX, le_rfl⟩
    simp only [hP, Φ_zero, mul_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add]; simp
  -- integrate once
  have hHX : ∀ X, 0 ≤ X → H X - 1 = H' 0 * ∫ x in (0 : ℝ)..X, exp (-(ε * Φ f x)) := by
    intro X hX
    have hE : Continuous fun x => H' 0 * exp (-(ε * Φ f x)) :=
      continuous_const.mul (continuous_exp.comp ((continuous_const.mul hf.continuous_Φ).neg))
    have := integral_eq_sub_of_hasDeriv_right_of_le hX
      (fun x hx => ((hH x hx.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun x hx => by
        have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun y hy =>
          le_trans (le_of_lt hx.1) (le_of_lt (mem_Ioi.mp hy))
        have := (hH x (le_of_lt hx.1)).mono hsub
        rwa [hconst x (le_of_lt hx.1)] at this)
      (hE.intervalIntegrable 0 X)
    rw [intervalIntegral.integral_const_mul] at this
    rw [← h0, ← this]
  have hlim : Tendsto (fun X => H' 0 * ∫ x in (0 : ℝ)..X, exp (-(ε * Φ f x))) atTop
      (𝓝 (H' 0 * I f ε)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (hf.integrableOn_exp hε) tendsto_id).const_mul _
  have hlim' : Tendsto (fun X => H X - 1) atTop (𝓝 (0 - 1)) := hinf.sub_const 1
  have heq : H' 0 * I f ε = 0 - 1 :=
    tendsto_nhds_unique (hlim.congr' (eventually_atTop.mpr ⟨0, fun X hX => (hHX X hX).symm⟩))
      hlim'
  have hI := hf.I_pos hε
  field_simp
  linarith

/-! ### Elasticity (Proposition 1) and finite differences (Corollary 1) -/

/-- The Nusselt number `Nu(A₆) = D / I(c/D)`, `D = A₆ + Ra`, for the abstract drift. -/
noncomputable def Nu (f : ℝ → ℝ) (c Ra a : ℝ) : ℝ := (a + Ra) / I f (c / (a + Ra))

theorem Drift.Nu_pos (hf : Drift f) {c Ra a : ℝ} (hc : 0 < c) (hD : 0 < a + Ra) :
    0 < Nu f c Ra a :=
  div_pos hD (hf.I_pos (div_pos hc hD))

theorem Drift.hasDerivAt_log_Nu (hf : Drift f) {c Ra a : ℝ} (hc : 0 < c) (hD : 0 < a + Ra) :
    HasDerivAt (fun a => log (Nu f c Ra a))
      ((1 - meanU f (c / (a + Ra))) / (a + Ra)) a := by
  set D := a + Ra
  have hε : 0 < c / D := div_pos hc hD
  have hI := hf.I_pos hε
  have hεd : HasDerivAt (fun a => c / (a + Ra)) (-(c / D ^ 2)) a := by
    have := ((hasDerivAt_id a).add_const Ra).inv hD.ne'
    have := this.const_mul c
    convert this using 1
    · ext x; simp [div_eq_mul_inv]
    · simp [D]; ring
  have hId0 := (hf.hasDerivAt_I hε).comp a hεd
  have hId : HasDerivAt (fun a => I f (c / (a + Ra))) (-J f (c / D) * -(c / D ^ 2)) a :=
    hId0
  have h1 : HasDerivAt (fun a => log (a + Ra)) (1 / (a + Ra)) a :=
    ((hasDerivAt_id a).add_const Ra).log hD.ne'
  have h3 := h1.fun_sub (hId.log hI.ne')
  have hev : (fun a => log (Nu f c Ra a)) =ᶠ[𝓝 a]
      fun a => log (a + Ra) - log (I f (c / (a + Ra))) := by
    filter_upwards [Ioi_mem_nhds (show -Ra < a by linarith)] with b hb
    have hb' : 0 < b + Ra := by simp only [mem_Ioi] at hb; linarith
    simp only [Nu]
    rw [log_div hb'.ne' (hf.I_pos (div_pos hc hb')).ne']
  refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [meanU, show a + Ra = D from rfl]
  field_simp

/-- **Proposition 1 (abstract form).** The conductivity elasticity of the Nusselt number is
`∂ ln Nu / ∂ ln A₆ = (A₆/D)(1 - ⟨u⟩)` and lies strictly between `0` and `A₆/D`. -/
theorem Drift.elasticity (hf : Drift f) {c Ra A₆ : ℝ} (hc : 0 < c) (hRa : 0 ≤ Ra)
    (hA₆ : 0 < A₆) :
    HasDerivAt (fun a => log (Nu f c Ra a)) ((1 - meanU f (c / (A₆ + Ra))) / (A₆ + Ra)) A₆ ∧
    A₆ * ((1 - meanU f (c / (A₆ + Ra))) / (A₆ + Ra)) =
      A₆ / (A₆ + Ra) * (1 - meanU f (c / (A₆ + Ra))) ∧
    0 < A₆ / (A₆ + Ra) * (1 - meanU f (c / (A₆ + Ra))) ∧
    A₆ / (A₆ + Ra) * (1 - meanU f (c / (A₆ + Ra))) < A₆ / (A₆ + Ra) := by
  have hD : 0 < A₆ + Ra := by linarith
  have hε : 0 < c / (A₆ + Ra) := div_pos hc hD
  have h1 := hf.meanU_pos hε
  have h2 := hf.meanU_lt_one hε
  have hq : 0 < A₆ / (A₆ + Ra) := div_pos hA₆ hD
  refine ⟨hf.hasDerivAt_log_Nu hc hD, by ring, mul_pos hq (by linarith), ?_⟩
  nlinarith

/-- **Corollary 1 (abstract form).** If two closures give `A₆ˢ > A₆ᶜ > 0` at the same flow,
then `0 < ln(Nuˢ/Nuᶜ) < ln((A₆ˢ+Ra)/(A₆ᶜ+Ra))`. -/
theorem Drift.finite_difference (hf : Drift f) {c Ra As Ac : ℝ} (hc : 0 < c) (hRa : 0 ≤ Ra)
    (hAc : 0 < Ac) (hlt : Ac < As) :
    0 < log (Nu f c Ra As / Nu f c Ra Ac) ∧
    log (Nu f c Ra As / Nu f c Ra Ac) < log ((As + Ra) / (Ac + Ra)) := by
  have hAs : 0 < As := hAc.trans hlt
  have hderiv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt (fun a => log (Nu f c Ra a))
      ((1 - meanU f (c / (a + Ra))) / (a + Ra)) a :=
    fun a ha => hf.hasDerivAt_log_Nu hc (by simp only [mem_Ioi] at ha; linarith)
  -- `log Nu` strictly increasing
  have hmono : StrictMonoOn (fun a => log (Nu f c Ra a)) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun a ha => (hderiv a ha).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Ioi] at ha
      have hD : 0 < a + Ra := by simp only [mem_Ioi] at ha; linarith
      rw [(hderiv a ha).deriv]
      exact div_pos (by linarith [hf.meanU_lt_one (div_pos hc hD)]) hD
  -- `log Nu - log D` strictly decreasing
  have hanti : StrictAntiOn (fun a => log (Nu f c Ra a) - log (a + Ra)) (Ioi 0) := by
    have hd2 : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt (fun a => log (Nu f c Ra a) - log (a + Ra))
        ((1 - meanU f (c / (a + Ra))) / (a + Ra) - 1 / (a + Ra)) a := by
      intro a ha
      have hD : 0 < a + Ra := by simp only [mem_Ioi] at ha; linarith
      have := ((hasDerivAt_id a).add_const Ra).log hD.ne'
      exact ((hderiv a ha).fun_sub this).congr_deriv (by simp [id, one_div])
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun a ha => (hd2 a ha).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Ioi] at ha
      have hD : 0 < a + Ra := by simp only [mem_Ioi] at ha; linarith
      rw [(hd2 a ha).deriv]
      have := hf.meanU_pos (div_pos hc hD)
      rw [div_sub_div_same]
      exact div_neg_of_neg_of_pos (by linarith) hD
  have hNs := hf.Nu_pos hc (by linarith : 0 < As + Ra)
  have hNc := hf.Nu_pos hc (by linarith : 0 < Ac + Ra)
  have e1 := hmono (mem_Ioi.mpr hAc) (mem_Ioi.mpr hAs) hlt
  have e2 := hanti (mem_Ioi.mpr hAc) (mem_Ioi.mpr hAs) hlt
  simp only at e1 e2
  rw [log_div hNs.ne' hNc.ne', log_div (by linarith) (by linarith)]
  constructor <;> linarith

end Nanofluid.Sensitivity
