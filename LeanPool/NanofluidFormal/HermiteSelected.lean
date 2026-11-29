/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.ExactSelected
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Derivation of the closed form of Proposition 5 for `S = 0` on the positive-flux branch
`0 ≤ μ < 1`, from an integral representation of the Hermite function `H_{μ-1}`:

  `K(z) = ∫₀^∞ t^{-μ} e^{-t² - 2tz} dt`   (`= Γ(1-μ) H_{μ-1}(z)`),

which satisfies Hermite's equation `K'' - 2zK' + 2(μ-1)K = 0` (`hermite_ode`).  Then
`H(ξ) = e^{-εξ²/2} K(√(ε/2) ξ)/K(0)` solves the flat source equation `H'' + εξH' + μεH = 0`, is
positive, satisfies `H ≤ e^{-εξ²/2}` (so it has zero slow-mode amplitude, `H = o(ξ^{-μ})`), and
its Nusselt number is the closed form `NuStar` of `ExactSelected.lean`:
`-D H'(0) = √(2A₅Pr D) Γ(1-μ/2)/Γ((1-μ)/2)`.

Not proved here: that a solution with `H(0) = 1` and `H = o(ξ^{-μ})` is unique (Proposition 3(1)).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real Asymptotics

namespace Nanofluid.Exact

/-- `M s z = ∫₀^∞ t^s e^{-t² - 2tz} dt`. -/
noncomputable def M (s z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ s * exp (-t ^ 2 - 2 * t * z)

/-- Gaussian majorant: `-t² - 2tz ≤ -t²/2 + 2R²` when `|z| ≤ R`. -/
lemma exponent_le {t z R : ℝ} (ht : 0 ≤ t) (hz : |z| ≤ R) :
    -t ^ 2 - 2 * t * z ≤ -(1 / 2) * t ^ 2 + 2 * R ^ 2 := by
  have h1 : -(2 * t * z) ≤ 2 * t * R := by
    have := neg_abs_le z; have := le_abs_self z; nlinarith
  nlinarith [sq_nonneg (t - 2 * R)]

lemma integrableOn_M {s : ℝ} (hs : -1 < s) (z : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ s * exp (-t ^ 2 - 2 * t * z)) (Ioi 0) := by
  have hg := (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hs).const_mul
    (exp (2 * |z| ^ 2))
  refine hg.mono' ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (fun t ht => ((continuousAt_rpow_const t s
      (Or.inl (ne_of_gt ht))).mul (by fun_prop)).continuousWithinAt) measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)]
    have := exponent_le ht0.le (le_refl |z|)
    calc t ^ s * exp (-t ^ 2 - 2 * t * z) ≤ t ^ s * exp (-(1 / 2) * t ^ 2 + 2 * |z| ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr this) (rpow_nonneg ht0.le _)
      _ = exp (2 * |z| ^ 2) * (t ^ s * exp (-(1 / 2) * t ^ 2)) := by rw [exp_add]; ring

/-- `∂_z M(s, z) = -2 M(s+1, z)`. -/
theorem hasDerivAt_M {s : ℝ} (hs : -1 < s) (z₀ : ℝ) :
    HasDerivAt (M s) (-2 * M (s + 1) z₀) z₀ := by
  set R := |z₀| + 1 with hR
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t => t ^ s * exp (-t ^ 2 - 2 * t * z))
    (F' := fun z t => -2 * (t ^ (s + 1) * exp (-t ^ 2 - 2 * t * z)))
    (bound := fun t => 2 * exp (2 * R ^ 2) * (t ^ (s + 1) * exp (-(1 / 2) * t ^ 2)))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (integrableOn_M hs z).aestronglyMeasurable)
    (integrableOn_M hs z₀)
    (((integrableOn_M (by linarith : -1 < s + 1) z₀).const_mul (-2)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => by
      have ht0 : 0 < t := ht
      have hzR : |z| ≤ R := by
        have := Metric.mem_ball.mp hz
        rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub z z₀
        simp only [hR]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _)
        (exp_pos _).le)]
      have := exponent_le ht0.le hzR
      calc |(-2:ℝ)| * (t ^ (s + 1) * exp (-t ^ 2 - 2 * t * z)) ≤
          2 * (t ^ (s + 1) * exp (-(1 / 2) * t ^ 2 + 2 * R ^ 2)) := by
            rw [abs_neg, abs_two]
            gcongr
        _ = 2 * exp (2 * R ^ 2) * (t ^ (s + 1) * exp (-(1 / 2) * t ^ 2)) := by
            rw [exp_add]; ring)
    (((integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : -1 < s + 1)).const_mul (2 * exp (2 * R ^ 2))))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z _ => by
      have ht0 : 0 < t := ht
      have h := (((hasDerivAt_id z).const_mul (2 * t)).const_sub (-t ^ 2)).exp.const_mul (t ^ s)
      refine h.congr_deriv ?_
      rw [rpow_add_one ht0.ne']
      simp only [id]; ring)
  have h := key.2
  simp only [M]
  rw [integral_const_mul] at h
  exact h

/-- Integration by parts: `(s+1) M(s) - 2 M(s+2) - 2z M(s+1) = 0` for `s > -1`. -/
theorem M_ibp {s : ℝ} (hs : -1 < s) (z : ℝ) :
    (s + 1) * M s z - 2 * M (s + 1 + 1) z - 2 * z * M (s + 1) z = 0 := by
  have hs1 : 0 < s + 1 := by linarith
  set f : ℝ → ℝ := fun t => t ^ (s + 1) * exp (-t ^ 2 - 2 * t * z) with hf
  set f' : ℝ → ℝ := fun t => (s + 1) * (t ^ s * exp (-t ^ 2 - 2 * t * z)) -
    2 * (t ^ (s + 1 + 1) * exp (-t ^ 2 - 2 * t * z)) -
    2 * z * (t ^ (s + 1) * exp (-t ^ 2 - 2 * t * z)) with hf'
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht => by
    have ht0 : 0 < t := ht
    have h1 := hasDerivAt_rpow_const (x := t) (p := s + 1) (Or.inl ht0.ne')
    have hin : HasDerivAt (fun t : ℝ => -t ^ 2 - 2 * t * z) (-(2 * t) - 2 * z) t := by
      have := ((hasDerivAt_pow 2 t).fun_neg).fun_sub (((hasDerivAt_id t).const_mul 2).mul_const z)
      refine this.congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
    have h := h1.fun_mul hin.exp
    refine h.congr_deriv ?_
    rw [show s + 1 - 1 = s by ring]
    simp only [hf']
    rw [rpow_add_one ht0.ne' (s + 1)]
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    (((integrableOn_M hs z).const_mul (s + 1)).sub
      ((integrableOn_M (by linarith : -1 < s + 1 + 1) z).const_mul 2)).sub
      ((integrableOn_M (by linarith : -1 < s + 1) z).const_mul (2 * z))
  have hcont : ContinuousWithinAt f (Ici 0) 0 :=
    ((continuousAt_rpow_const 0 (s + 1) (Or.inr hs1.le)).mul (by fun_prop)).continuousWithinAt
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ => exp (2 * |z| ^ 2) * (t ^ (s + 1) * exp (-(1 / 2) * t)))
        atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 1) (1 / 2)
        (by norm_num)).const_mul (exp (2 * |z| ^ 2))
      rw [mul_zero] at h0
      exact h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
      (h := fun t : ℝ => exp (2 * |z| ^ 2) * (t ^ (s + 1) * exp (-(1 / 2) * t)))
      tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : 0 ≤ t := by linarith
      have h1 := exponent_le ht0 (le_refl |z|)
      have h2 : -(1 / 2) * t ^ 2 ≤ -(1 / 2) * t := by nlinarith
      calc t ^ (s + 1) * exp (-t ^ 2 - 2 * t * z) ≤
          t ^ (s + 1) * exp (-(1 / 2) * t + 2 * |z| ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (rpow_nonneg ht0 _)
        _ = exp (2 * |z| ^ 2) * (t ^ (s + 1) * exp (-(1 / 2) * t)) := by rw [exp_add]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hf0 : f 0 = 0 := by simp [hf, zero_rpow hs1.ne']
  rw [hf0, sub_zero] at h
  simp only [hf'] at h
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul] at h
  · simp only [M]; linarith
  · exact ((integrableOn_M hs z).const_mul (s + 1))
  · exact ((integrableOn_M (by linarith : -1 < s + 1 + 1) z).const_mul 2)
  · exact (((integrableOn_M hs z).const_mul (s + 1)).sub
      ((integrableOn_M (by linarith : -1 < s + 1 + 1) z).const_mul 2))
  · exact ((integrableOn_M (by linarith : -1 < s + 1) z).const_mul (2 * z))

/-- **Hermite's equation.** `K = M(-μ, ·)` satisfies `K'' - 2zK' + 2(μ-1)K = 0` for `μ < 1`,
with `K' = -2M(1-μ, ·)` and `K'' = 4M(2-μ, ·)`. -/
theorem hermite_ode {μ : ℝ} (hμ : μ < 1) (z : ℝ) :
    4 * M (-μ + 1 + 1) z - 2 * z * (-2 * M (-μ + 1) z) + 2 * (μ - 1) * M (-μ) z = 0 := by
  have := M_ibp (s := -μ) (by linarith) z
  linear_combination (-2 : ℝ) * this

/-- `M(s, 0) = ½ Γ((s+1)/2)`. -/
theorem M_zero {s : ℝ} (hs : -1 < s) : M s 0 = 1 / 2 * Gamma ((s + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := s) two_pos hs
  simp only [M]
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp

lemma M_pos {s : ℝ} (hs : -1 < s) (z : ℝ) : 0 < M s z := by
  simp only [M]
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le) (integrableOn_M hs z)]
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun t ht => ⟨?_, ht⟩)
  · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · exact (mul_pos (rpow_pos_of_pos ht _) (exp_pos _)).ne'

lemma M_le_M_zero {s : ℝ} (hs : -1 < s) {z : ℝ} (hz : 0 ≤ z) : M s z ≤ M s 0 := by
  simp only [M]
  refine setIntegral_mono_on (integrableOn_M hs z) (integrableOn_M hs 0) measurableSet_Ioi
    fun t ht => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg (le_of_lt ht) _)
  have : 0 ≤ t * z := mul_nonneg (le_of_lt ht) hz
  linarith

/-- **Proposition 5(1) for `S = 0`, `0 ≤ μ < 1` (derived closed form).** With `ε = c/D`
(`c = A₅Pr`) there is a solution `H` of the flat source equation `H'' + εξH' + μεH = 0` with
`H(0) = 1`, `H > 0`, `H ≤ e^{-εξ²/2}` on `[0, ∞)`, zero slow-mode amplitude `H = o(ξ^{-μ})`,
and Nusselt number `-D H'(0) = NuStar c D μ = √(2cD) Γ(1-μ/2)/Γ((1-μ)/2)`. -/
theorem selected_solution {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ H H' H'' : ℝ → ℝ, H 0 = 1 ∧
      (∀ ξ, HasDerivAt H (H' ξ) ξ ∧ HasDerivAt H' (H'' ξ) ξ ∧
        H'' ξ + c / D * ξ * H' ξ + μ * (c / D) * H ξ = 0) ∧
      (∀ ξ, 0 < H ξ) ∧ (∀ ξ, 0 ≤ ξ → H ξ ≤ exp (-(c / D) * ξ ^ 2 / 2)) ∧
      H =o[atTop] (fun ξ => ξ ^ (-μ)) ∧
      -D * H' 0 = NuStar c D μ ∧
      (∀ ξ, H ξ = exp (-(√(c / D / 2) ^ 2 * ξ ^ 2)) * M (-μ) (√(c / D / 2) * ξ) / M (-μ) 0) := by
  set ε := c / D with hεdef
  have hε : 0 < ε := div_pos hc hD
  set σ := √(ε / 2) with hσdef
  have hσ : 0 < σ := sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = ε / 2 := sq_sqrt (by positivity)
  have hs0 : -1 < -μ := by linarith
  have hs1 : -1 < -μ + 1 := by linarith
  set K0 := M (-μ) 0 with hK0
  have hK0pos : 0 < K0 := M_pos hs0 0
  set H : ℝ → ℝ := fun ξ => exp (-(σ ^ 2 * ξ ^ 2)) * M (-μ) (σ * ξ) / K0 with hH
  set H' : ℝ → ℝ := fun ξ => (-(2 * σ ^ 2 * ξ) * exp (-(σ ^ 2 * ξ ^ 2)) * M (-μ) (σ * ξ) +
    exp (-(σ ^ 2 * ξ ^ 2)) * (-2 * M (-μ + 1) (σ * ξ) * σ)) / K0 with hH'
  set H'' : ℝ → ℝ := fun ξ =>
    ((-(2 * σ ^ 2) * exp (-(σ ^ 2 * ξ ^ 2)) +
        -(2 * σ ^ 2 * ξ) * (-(2 * σ ^ 2 * ξ) * exp (-(σ ^ 2 * ξ ^ 2)))) * M (-μ) (σ * ξ) +
      -(2 * σ ^ 2 * ξ) * exp (-(σ ^ 2 * ξ ^ 2)) * (-2 * M (-μ + 1) (σ * ξ) * σ) +
      ((-(2 * σ ^ 2 * ξ) * exp (-(σ ^ 2 * ξ ^ 2))) * (-2 * M (-μ + 1) (σ * ξ) * σ) +
        exp (-(σ ^ 2 * ξ ^ 2)) * (-2 * (-2 * M (-μ + 1 + 1) (σ * ξ)) * σ * σ))) / K0 with hH''
  -- derivative pieces
  have hE : ∀ ξ, HasDerivAt (fun ξ => exp (-(σ ^ 2 * ξ ^ 2))) (-(2 * σ ^ 2 * ξ) *
      exp (-(σ ^ 2 * ξ ^ 2))) ξ := fun ξ => by
    have := ((hasDerivAt_pow 2 ξ).const_mul (σ ^ 2)).fun_neg.exp
    refine this.congr_deriv ?_
    ring
  have hMc : ∀ (s : ℝ), -1 < s → ∀ ξ, HasDerivAt (fun ξ => M s (σ * ξ)) (-2 * M (s + 1) (σ * ξ) * σ)
      ξ := fun s hs ξ => by
    have := (hasDerivAt_M hs (σ * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul σ)
    refine this.congr_deriv ?_
    ring
  have hHd : ∀ ξ, HasDerivAt H (H' ξ) ξ := fun ξ => by
    have h := ((hE ξ).fun_mul (hMc (-μ) hs0 ξ)).div_const K0
    refine h.congr_deriv ?_
    ring
  have hH'd : ∀ ξ, HasDerivAt H' (H'' ξ) ξ := fun ξ => by
    have hE' : HasDerivAt (fun ξ => -(2 * σ ^ 2 * ξ) * exp (-(σ ^ 2 * ξ ^ 2)))
        (-(2 * σ ^ 2) * exp (-(σ ^ 2 * ξ ^ 2)) +
          -(2 * σ ^ 2 * ξ) * (-(2 * σ ^ 2 * ξ) * exp (-(σ ^ 2 * ξ ^ 2)))) ξ := by
      have := (((hasDerivAt_id ξ).const_mul (2 * σ ^ 2)).fun_neg).fun_mul (hE ξ)
      refine this.congr_deriv ?_
      simp only [id_eq]; ring
    have h1 := hE'.fun_mul (hMc (-μ) hs0 ξ)
    have h2 := (hE ξ).fun_mul (((hMc (-μ + 1) hs1 ξ).const_mul (-2)).mul_const σ)
    have h := (h1.fun_add h2).div_const K0
    refine h.congr_deriv ?_
    ring
  refine ⟨H, H', H'', ?_, fun ξ => ⟨hHd ξ, hH'd ξ, ?_⟩, fun ξ => ?_, fun ξ hξ => ?_, ?_, ?_,
    fun ξ => rfl⟩
  · change exp (-(σ ^ 2 * 0 ^ 2)) * M (-μ) (σ * 0) / K0 = 1
    rw [mul_zero, zero_pow two_ne_zero, mul_zero, neg_zero, exp_zero, one_mul]
    exact div_self hK0pos.ne'
  · -- the flat equation, via Hermite's equation at `z = σξ`
    have hh := hermite_ode hμ1 (σ * ξ)
    have hεσ : ε = 2 * σ ^ 2 := by rw [hσ2]; ring
    simp only [hH, hH', hH'']
    rw [hεσ]
    linear_combination (σ ^ 2 * exp (-(σ ^ 2 * ξ ^ 2)) / K0) * hh
  · exact div_pos (mul_pos (exp_pos _) (M_pos hs0 _)) hK0pos
  · have hle := M_le_M_zero hs0 (mul_nonneg hσ.le hξ)
    simp only [hH]
    rw [div_le_iff₀ hK0pos]
    have he : exp (-(σ ^ 2 * ξ ^ 2)) = exp (-ε * ξ ^ 2 / 2) := by
      congr 1; rw [hσ2]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hle (exp_pos _).le
  · -- zero slow-mode amplitude: `H ξ^μ ≤ e^{-εξ²/2} ξ^μ → 0`
    have hev : ∀ᶠ ξ in atTop, (ξ : ℝ) ^ (-μ) = 0 → H ξ = 0 :=
      (eventually_gt_atTop 0).mono fun ξ hξ h => absurd h (rpow_pos_of_pos hξ _).ne'
    rw [isLittleO_iff_tendsto' hev]
    have hdom : Tendsto (fun ξ : ℝ => ξ ^ μ * exp (-(ε / 2) * ξ)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ (ε / 2) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
      (h := fun ξ : ℝ => ξ ^ μ * exp (-(ε / 2) * ξ)) tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      exact div_nonneg (div_pos (mul_pos (exp_pos _) (M_pos hs0 _)) hK0pos).le
        (rpow_pos_of_pos hξ _).le
    · filter_upwards [eventually_ge_atTop 1] with ξ hξ
      have hξ0 : 0 < ξ := by linarith
      have hle := M_le_M_zero hs0 (mul_nonneg hσ.le hξ0.le)
      have hHle : H ξ ≤ exp (-(σ ^ 2 * ξ ^ 2)) := by
        simp only [hH]
        rw [div_le_iff₀ hK0pos]
        exact mul_le_mul_of_nonneg_left hle (exp_pos _).le
      have hexp : exp (-(σ ^ 2 * ξ ^ 2)) ≤ exp (-(ε / 2) * ξ) := by
        apply exp_le_exp.mpr
        rw [hσ2]
        nlinarith [mul_le_mul_of_nonneg_left (show ξ ≤ ξ ^ 2 by nlinarith) (by positivity : (0 : ℝ)
            ≤ ε / 2)]
      rw [rpow_neg hξ0.le, div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hHle.trans hexp) (rpow_nonneg hξ0.le _)
  · -- the Nusselt number
    have e1 : M (-μ + 1) 0 = 1 / 2 * Gamma (1 - μ / 2) := by
      rw [M_zero hs1]; congr 2; ring
    have e2 : K0 = 1 / 2 * Gamma ((1 - μ) / 2) := by
      rw [hK0, M_zero hs0]; congr 2; ring
    have hG := Gamma_pos_of_pos (show 0 < (1 - μ) / 2 by linarith)
    have hsq : √(2 * c * D) = 2 * D * σ := by
      rw [show 2 * c * D = (2 * D * σ) ^ 2 by
        rw [mul_pow, hσ2, hεdef]; field_simp]
      exact sqrt_sq (by positivity)
    simp only [hH', NuStar, mul_zero, zero_pow two_ne_zero, neg_zero, exp_zero, zero_mul,
      one_mul, zero_add]
    rw [e1, e2, hsq]
    field_simp

end Nanofluid.Exact
