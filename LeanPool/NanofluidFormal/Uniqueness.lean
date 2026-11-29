/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.StartupExplicit
public import LeanPool.NanofluidFormal.StartupEvolution
public import LeanPool.NanofluidFormal.Upstream.Lyapunov
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Uniqueness of the start-up solution on the half-line

The paper poses the start-up problem (4.4) in `L²_ρ` and speaks of "the" solution. This file
proves uniqueness in the corresponding class of classical solutions: those that are bounded in
`L²_ρ(0, ∞)` on bounded time intervals and start from the cold state in `L²_ρ`.

* `IsHalfSol`: classical solutions of `G_t = G'' + εFG' + εμG` on `(0, ∞) × [0, ∞)`. Joint
  continuity is not assumed. It is enough that `G` and `G_t` are locally bounded and that `G_t` is
  measurable in `ξ`.
* `cutE`, `hasDerivAt_cutE`, `cutE_deriv_le`: the cut-off energy
  `E_L(t) = ∫₀^{2L} ρ φ_L² G²` with `φ_L = 1 - (ξ/2L)²`. After integration by parts and Young's
  inequality, `E_L' ≤ 2εμ E_L + (2/L²) ∫₀^{2L} ρ G²`. No boundary term at infinity appears.
* `halfline_unique` (**uniqueness, general drift**): a solution with `G(t, 0) = 0`, zero initial
  trace in `L²_ρ(0, L)` for every `L`, and bounded in `L²_ρ` on bounded time intervals vanishes.
* `abs_heatDir_le_unif`, `Hst_isHalfSol`, `Hst_bdd`: for `F = ξ` the explicit solution
  `Explicit.Hst` belongs to this class.
* `startup_unique`, `startup_wellposed` (**Prop. 4, `F = ξ`**): the cold start-up problem has
  exactly one solution in the class, namely `Explicit.Hst`.
-/

@[expose] public section

open Filter Topology Set Real MeasureTheory
open scoped Interval

namespace Nanofluid.Uniqueness

open Nanofluid.Spectral

variable {F : ℝ → ℝ} {ε μ : ℝ}

/-- Classical solutions of `G_t = G'' + εFG' + εμG` on `(0, ∞) × [0, ∞)`, with `G` and `G_t`
locally bounded on `(0, ∞) × [0, ∞)` and `G_t(t, ·)` measurable. No boundary condition and no
initial condition is included. -/
structure IsHalfSol (F : ℝ → ℝ) (ε μ : ℝ) (G Gx Gxx Gt : ℝ → ℝ → ℝ) : Prop where
  space : ∀ t, 0 < t → ∀ ξ ∈ Ici (0 : ℝ),
    HasDerivWithinAt (G t) (Gx t ξ) (Ici 0) ξ ∧ HasDerivWithinAt (Gx t) (Gxx t ξ) (Ici 0) ξ
  time : ∀ ξ ∈ Ici (0 : ℝ), ∀ t, 0 < t → HasDerivAt (fun s => G s ξ) (Gt t ξ) t
  pde : ∀ t, 0 < t → ∀ ξ ∈ Ici (0 : ℝ), Gt t ξ = Gxx t ξ + ε * F ξ * Gx t ξ + ε * μ * G t ξ
  meas : ∀ t, 0 < t → Measurable (Gt t)
  loc : ∀ t₀, 0 < t₀ → ∀ L, ∃ C, ∀ t ∈ Icc (t₀ / 2) (2 * t₀), ∀ ξ ∈ Icc 0 L,
    |G t ξ| ≤ C ∧ |Gt t ξ| ≤ C

section General

variable {G Gx Gxx Gt : ℝ → ℝ → ℝ}

lemma IsHalfSol.contG (hG : IsHalfSol F ε μ G Gx Gxx Gt) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (G t) (Ici 0) := fun ξ hξ => (hG.space t ht ξ hξ).1.continuousWithinAt

lemma IsHalfSol.contGx (hG : IsHalfSol F ε μ G Gx Gxx Gt) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (Gx t) (Ici 0) := fun ξ hξ => (hG.space t ht ξ hξ).2.continuousWithinAt

/-- The equation is linear: differences of solutions are solutions. -/
lemma IsHalfSol.sub {G₁ Gx₁ Gxx₁ Gt₁ G₂ Gx₂ Gxx₂ Gt₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHalfSol F ε μ G₁ Gx₁ Gxx₁ Gt₁) (h₂ : IsHalfSol F ε μ G₂ Gx₂ Gxx₂ Gt₂) :
    IsHalfSol F ε μ (fun t ξ => G₁ t ξ - G₂ t ξ) (fun t ξ => Gx₁ t ξ - Gx₂ t ξ)
      (fun t ξ => Gxx₁ t ξ - Gxx₂ t ξ) (fun t ξ => Gt₁ t ξ - Gt₂ t ξ) where
  space t ht ξ hξ := ⟨(h₁.space t ht ξ hξ).1.sub (h₂.space t ht ξ hξ).1,
    (h₁.space t ht ξ hξ).2.sub (h₂.space t ht ξ hξ).2⟩
  time ξ hξ t ht := (h₁.time ξ hξ t ht).sub (h₂.time ξ hξ t ht)
  pde t ht ξ hξ := by rw [h₁.pde t ht ξ hξ, h₂.pde t ht ξ hξ]; ring
  meas t ht := (h₁.meas t ht).sub (h₂.meas t ht)
  loc t₀ ht₀ L := by
    obtain ⟨C₁, hC₁⟩ := h₁.loc t₀ ht₀ L
    obtain ⟨C₂, hC₂⟩ := h₂.loc t₀ ht₀ L
    exact ⟨C₁ + C₂, fun t ht ξ hξ =>
      ⟨(abs_sub _ _).trans (add_le_add (hC₁ t ht ξ hξ).1 (hC₂ t ht ξ hξ).1),
        (abs_sub _ _).trans (add_le_add (hC₁ t ht ξ hξ).2 (hC₂ t ht ξ hξ).2)⟩⟩

/-- The cut-off `φ_L(ξ) = 1 - (ξ/2L)²`. -/
noncomputable def phi (L ξ : ℝ) : ℝ := 1 - (ξ / (2 * L)) ^ 2

lemma continuous_phi (L : ℝ) : Continuous (phi L) := by unfold phi; fun_prop

lemma hasDerivAt_phi {L : ℝ} (hL : 0 < L) (ξ : ℝ) :
    HasDerivAt (phi L) (-(ξ / (2 * L ^ 2))) ξ := by
  have h := (((hasDerivAt_id ξ).div_const (2 * L)).pow 2).const_sub 1
  refine h.congr_deriv ?_
  have := hL.ne'
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

lemma phi_bounds {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 (2 * L)) :
    0 ≤ phi L ξ ∧ phi L ξ ≤ 1 := by
  have h1 : 0 ≤ ξ / (2 * L) := div_nonneg hξ.1 (by positivity)
  have h2 : ξ / (2 * L) ≤ 1 := (div_le_one (by positivity)).mpr hξ.2
  unfold phi
  constructor <;> nlinarith

lemma phi_ge {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) : 3 / 4 ≤ phi L ξ := by
  have h1 : 0 ≤ ξ / (2 * L) := div_nonneg hξ.1 (by positivity)
  have h2 : ξ / (2 * L) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hξ.2]
  unfold phi
  nlinarith

/-- The cut-off energy `E_L(t) = ∫₀^{2L} ρ φ_L² G(t)²`. -/
noncomputable def cutE (F : ℝ → ℝ) (ε L : ℝ) (G : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * phi L ξ ^ 2 * G t ξ ^ 2

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hb : ∀ x ∈ Icc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hc : IntegrableOn (fun _ : ℝ => C) (Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  exact Integrable.mono' hc hm (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
    rw [Real.norm_eq_abs]; exact hb x hx)

/-- The cut-off energy is differentiable for `t > 0`, with `E_L' = ∫₀^{2L} ρ φ_L² · 2 G G_t`. -/
theorem hasDerivAt_cutE (hFc : ContinuousOn F (Ici 0)) {G Gx Gxx Gt : ℝ → ℝ → ℝ}
    (hG : IsHalfSol F ε μ G Gx Gxx Gt) {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cutE F ε L G)
      (∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * phi L ξ ^ 2 * (2 * G t ξ * Gt t ξ)) t := by
  have hL2 : (0 : ℝ) ≤ 2 * L := by positivity
  set w : ℝ → ℝ := fun ξ => rho F ε ξ * phi L ξ ^ 2 with hw
  have hwc : Continuous w := (continuous_rho hFc).mul ((continuous_phi L).pow 2)
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hwc.continuousOn : ContinuousOn w (Icc 0 (2 * L)))
  obtain ⟨C, hC⟩ := hG.loc t ht (2 * L)
  have hC0 : 0 ≤ C :=
    (abs_nonneg _).trans (hC t ⟨by linarith, by linarith⟩ 0 ⟨le_rfl, hL2⟩).1
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0 ⟨le_rfl, hL2⟩)
  have hIoc : Ι (0 : ℝ) (2 * L) ⊆ Icc 0 (2 * L) := by
    rw [uIoc_of_le hL2]; exact Ioc_subset_Icc_self
  have hs : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hGc : ∀ x, 0 < x → ContinuousOn (G x) (Icc 0 (2 * L)) := fun x hx =>
    (hG.contG hx).mono Icc_subset_Ici_self
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x ξ => w ξ * G x ξ ^ 2) (F' := fun x ξ => w ξ * (2 * G x ξ * Gt x ξ))
    (bound := fun _ => Cw * (2 * C * C)) hs
    (Eventually.mono (Ioi_mem_nhds ht) fun x hx =>
      ((hwc.continuousOn.mul ((hGc x hx).pow 2)).mono hIoc).aestronglyMeasurable
        measurableSet_uIoc)
    ((hwc.continuousOn.mul ((hGc t ht).pow 2)).intervalIntegrable_of_Icc hL2)
    (hwc.aestronglyMeasurable.mul
      ((((continuousOn_const.mul (hGc t ht)).mono hIoc).aestronglyMeasurable
        measurableSet_uIoc).mul (hG.meas t ht).aestronglyMeasurable))
    (Eventually.of_forall fun ξ hξ x hx => by
      obtain ⟨h1, h2⟩ := hC x ⟨hx.1.le, hx.2.le⟩ ξ (hIoc hξ)
      have h3 := hCw ξ (hIoc hξ)
      rw [norm_mul]
      refine mul_le_mul h3 ?_ (norm_nonneg _) hCw0
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) h2 (abs_nonneg _)
        (by positivity))
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun ξ hξ x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      exact (((hG.time ξ (hIoc hξ).1 x hx0).pow 2).const_mul (w ξ)).congr_deriv (by ring))
  exact h.2

/-- **The cut-off energy inequality.** If `G(t, 0) = 0`, then
`E_L'(t) ≤ 2εμ E_L(t) + (2/L²) ∫₀^{2L} ρ G(t)²`. -/
theorem cutE_deriv_le (hFc : ContinuousOn F (Ici 0)) {G Gx Gxx Gt : ℝ → ℝ → ℝ}
    (hG : IsHalfSol F ε μ G Gx Gxx Gt) {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t)
    (hbc : G t 0 = 0) :
    ∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * phi L ξ ^ 2 * (2 * G t ξ * Gt t ξ) ≤
      2 * (ε * μ) * cutE F ε L G t +
        2 / L ^ 2 * ∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * G t ξ ^ 2 := by
  have hL2 : (0 : ℝ) ≤ 2 * L := by positivity
  have hρc : Continuous (rho F ε) := continuous_rho hFc
  have hGc : ContinuousOn (G t) (Icc 0 (2 * L)) := (hG.contG ht).mono Icc_subset_Ici_self
  have hGxc : ContinuousOn (Gx t) (Icc 0 (2 * L)) := (hG.contGx ht).mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := hG.loc t ht (2 * L)
  obtain ⟨Cρ, hCρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρc.continuousOn : ContinuousOn (rho F ε) (Icc 0 (2 * L)))
  set φ := phi L with hφ
  set φ' : ℝ → ℝ := fun ξ => -(ξ / (2 * L ^ 2)) with hφ'
  set u : ℝ → ℝ := fun ξ => φ ξ ^ 2 * G t ξ with hu
  set u' : ℝ → ℝ := fun ξ => 2 * φ ξ * φ' ξ * G t ξ + φ ξ ^ 2 * Gx t ξ with hu'
  set v : ℝ → ℝ := fun ξ => rho F ε ξ * Gx t ξ with hv
  set v' : ℝ → ℝ := fun ξ => rho F ε ξ * (Gt t ξ - ε * μ * G t ξ) with hv'
  have hIoo : ∀ {ξ}, ξ ∈ Ioo (min 0 (2 * L)) (max 0 (2 * L)) → ξ ∈ Ioo 0 (2 * L) := fun hξ => by
    rwa [min_eq_left hL2, max_eq_right hL2] at hξ
  have hφc : Continuous φ := continuous_phi L
  have hφ'c : Continuous φ' := by rw [hφ']; fun_prop
  have hv'i : IntervalIntegrable v' volume 0 (2 * L) := by
    refine intervalIntegrable_of_bdd hL2 (hρc.aestronglyMeasurable.mul
      ((hG.meas t ht).aestronglyMeasurable.sub
        ((continuousOn_const.mul hGc).aestronglyMeasurable measurableSet_Icc)))
      (C := Cρ * (C + |ε * μ| * C)) fun ξ hξ => ?_
    obtain ⟨h1, h2⟩ := hC t ⟨by linarith, by linarith⟩ ξ hξ
    have h3 := hCρ ξ hξ
    rw [Real.norm_eq_abs] at h3
    rw [hv', abs_mul]
    refine mul_le_mul h3 ((abs_sub _ _).trans (add_le_add h2 ?_)) (abs_nonneg _)
      ((abs_nonneg _).trans h3)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  -- integration by parts: `∫ u v' = -∫ u' v`
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (v := v) (u' := u') (v' := v')
    (by rw [uIcc_of_le hL2]; exact (hφc.continuousOn.pow 2).mul hGc)
    (by rw [uIcc_of_le hL2]; exact hρc.continuousOn.mul hGxc)
    (fun ξ hξ => by
      have hξ' := hIoo hξ
      have hGd := ((hG.space t ht ξ hξ'.1.le).1).hasDerivAt (Ici_mem_nhds hξ'.1)
      exact (((hasDerivAt_phi hL ξ).pow 2).mul hGd).congr_deriv (by
        simp only [hφ', hu', hφ, Pi.pow_apply]; ring))
    (fun ξ hξ => by
      have hξ' := hIoo hξ
      have hGd := ((hG.space t ht ξ hξ'.1.le).2).hasDerivAt (Ici_mem_nhds hξ'.1)
      have hρd := hasDerivAt_rho (ε := ε) hFc hξ'.1.le
      refine (hρd.mul hGd).congr_deriv ?_
      simp only [hv']
      rw [hG.pde t ht ξ hξ'.1.le]; ring)
    (by
      have hu'c : ContinuousOn u' (Icc 0 (2 * L)) := by
        rw [hu']; fun_prop
      exact hu'c.intervalIntegrable_of_Icc hL2) hv'i
  have hφ2L : φ (2 * L) = 0 := by
    rw [hφ, phi, div_self (by positivity : (2 * L) ≠ 0)]; norm_num
  simp only [hu, hv, hφ2L, hbc] at hparts
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_mul, zero_mul, mul_zero, zero_mul, sub_zero,
    zero_sub] at hparts
  -- the left-hand side, rewritten with the equation
  have hcongr : ∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * phi L ξ ^ 2 * (2 * G t ξ * Gt t ξ) =
      ∫ ξ in (0 : ℝ)..(2 * L), (2 * (u ξ * v' ξ) +
        2 * (ε * μ) * (rho F ε ξ * phi L ξ ^ 2 * G t ξ ^ 2)) :=
    intervalIntegral.integral_congr fun ξ _ => by simp only [hu, hv', hφ]; ring
  have iuv : IntervalIntegrable (fun ξ => 2 * (u ξ * v' ξ)) volume 0 (2 * L) := by
    have := hv'i.continuousOn_mul (g := u)
      (by rw [uIcc_of_le hL2]; exact (hφc.continuousOn.pow 2).mul hGc)
    exact this.const_mul 2
  have iE : IntervalIntegrable (fun ξ => 2 * (ε * μ) * (rho F ε ξ * phi L ξ ^ 2 * G t ξ ^ 2))
      volume 0 (2 * L) :=
    (continuousOn_const.mul ((hρc.continuousOn.mul (hφc.continuousOn.pow 2)).mul
      (hGc.pow 2))).intervalIntegrable_of_Icc hL2
  rw [hcongr, intervalIntegral.integral_add iuv iE, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hparts]
  -- Young's inequality
  have iu'v : IntervalIntegrable (fun ξ => -2 * (u' ξ * v ξ)) volume 0 (2 * L) := by
    have hu'c : ContinuousOn u' (Icc 0 (2 * L)) := by rw [hu']; fun_prop
    have hvc : ContinuousOn v (Icc 0 (2 * L)) := by rw [hv]; fun_prop
    have : ContinuousOn (fun ξ => -2 * (u' ξ * v ξ)) (Icc 0 (2 * L)) := by fun_prop
    exact this.intervalIntegrable_of_Icc hL2
  have iρG : IntervalIntegrable (fun ξ => 2 / L ^ 2 * (rho F ε ξ * G t ξ ^ 2)) volume 0 (2 * L) :=
    (continuousOn_const.mul (hρc.continuousOn.mul (hGc.pow 2))).intervalIntegrable_of_Icc hL2
  have hmono : ∫ ξ in (0 : ℝ)..(2 * L), -2 * (u' ξ * v ξ) ≤
      ∫ ξ in (0 : ℝ)..(2 * L), 2 / L ^ 2 * (rho F ε ξ * G t ξ ^ 2) := by
    refine intervalIntegral.integral_mono_on hL2 iu'v iρG fun ξ hξ => ?_
    have hρ : 0 < rho F ε ξ := exp_pos _
    have hP : 0 ≤ rho F ε ξ * (φ ξ * Gx t ξ + φ' ξ * G t ξ) ^ 2 :=
      mul_nonneg hρ.le (sq_nonneg _)
    have hφ'2 : φ' ξ ^ 2 ≤ 1 / L ^ 2 := by
      simp only [hφ']
      rw [neg_sq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : ξ ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hξ.1 hξ.2 2
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg L)]
    have hQ := mul_le_mul_of_nonneg_left hφ'2 (mul_nonneg hρ.le (sq_nonneg (G t ξ)))
    simp only [hu', hv]
    have e : 2 / L ^ 2 = 2 * (1 / L ^ 2) := by ring
    rw [e]
    nlinarith [hP, hQ]
  have e1 : ∫ ξ in (0 : ℝ)..(2 * L), -2 * (u' ξ * v ξ) =
      -2 * ∫ ξ in (0 : ℝ)..(2 * L), u' ξ * v ξ := intervalIntegral.integral_const_mul _ _
  rw [e1, intervalIntegral.integral_const_mul] at hmono
  rw [cutE]
  linarith

/-- **Uniqueness on the half-line, general drift.** Let `G` be a classical solution of
`G_t = G'' + εFG' + εμG` on `(0, ∞) × [0, ∞)` with `G(t, 0) = 0`. Suppose `∫₀ᴸ ρ G(t)² → 0` as
`t → 0⁺` for every `L`, and `G(t)` is bounded in `L²_ρ(0, ∞)` on bounded time intervals. Then
`G = 0`. -/
theorem halfline_unique (hFc : ContinuousOn F (Ici 0)) {G Gx Gxx Gt : ℝ → ℝ → ℝ}
    (hG : IsHalfSol F ε μ G Gx Gxx Gt) (hbc : ∀ t, 0 < t → G t 0 = 0)
    (hinit : ∀ L, 0 ≤ L →
      Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * G t ξ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ T, 0 < T → ∃ M, ∀ t ∈ Ioc 0 T, ∀ L, 0 ≤ L →
      ∫ ξ in (0 : ℝ)..L, rho F ε ξ * G t ξ ^ 2 ≤ M) :
    ∀ t, 0 < t → ∀ ξ, 0 ≤ ξ → G t ξ = 0 := by
  intro t ht ξ₀ hξ₀
  rcases hξ₀.eq_or_lt with h0 | hξ₀
  · rw [← h0]; exact hbc t ht
  obtain ⟨M, hM⟩ := hbdd t ht
  have hρc : Continuous (rho F ε) := continuous_rho hFc
  set q := ε * μ with hq
  have hcut_le : ∀ L, 0 < L → ∀ s, 0 < s →
      0 ≤ cutE F ε L G s ∧ cutE F ε L G s ≤ ∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * G s ξ ^ 2 := by
    intro L hL s hs
    have hL2 : (0 : ℝ) ≤ 2 * L := by positivity
    have hGc : ContinuousOn (G s) (Icc 0 (2 * L)) := (hG.contG hs).mono Icc_subset_Ici_self
    refine ⟨intervalIntegral.integral_nonneg hL2 fun ξ _ =>
      mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) (sq_nonneg _), ?_⟩
    refine intervalIntegral.integral_mono_on hL2
      (((hρc.continuousOn.mul ((continuous_phi L).continuousOn.pow 2)).mul
        (hGc.pow 2)).intervalIntegrable_of_Icc hL2)
      ((hρc.continuousOn.mul (hGc.pow 2)).intervalIntegrable_of_Icc hL2) fun ξ hξ => ?_
    have hb := phi_bounds hL hξ
    have hφ2 : phi L ξ ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    have hρ := exp_pos (ε * FastMode.Phi F ξ)
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hφ2 (exp_pos (ε * FastMode.Phi F ξ)).le)
      (sq_nonneg (G s ξ))
    simpa [rho] using this
  -- step 1: `E_L(t) ≤ e^{2qt} c_L t`
  have hstep : ∀ L, 0 < L → cutE F ε L G t ≤
      exp (2 * q * t) * (exp (2 * |q| * t) * (2 / L ^ 2 * M) * t) := by
    intro L hL
    set c := exp (2 * |q| * t) * (2 / L ^ 2 * M) with hc
    set Φ : ℝ → ℝ := fun s => exp (-(2 * q) * s) * cutE F ε L G s - c * s with hΦ
    have hexpd : ∀ s, HasDerivAt (fun s => exp (-(2 * q) * s)) (exp (-(2 * q) * s) * (-(2 * q)))
        s := fun s => by
      have := ((hasDerivAt_id s).const_mul (-(2 * q))).exp
      exact this.congr_deriv (by simp)
    have hΦd : ∀ s, 0 < s → HasDerivAt Φ (exp (-(2 * q) * s) * (-(2 * q)) * cutE F ε L G s +
        exp (-(2 * q) * s) *
          (∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * phi L ξ ^ 2 * (2 * G s ξ * Gt s ξ)) - c) s :=
      fun s hs => (((hexpd s).mul (hasDerivAt_cutE hFc hG hL hs)).sub
        ((hasDerivAt_id s).const_mul c)).congr_deriv (by simp)
    have hneg : ∀ s ∈ Ioo 0 t, exp (-(2 * q) * s) * (-(2 * q)) * cutE F ε L G s +
        exp (-(2 * q) * s) *
          (∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * phi L ξ ^ 2 * (2 * G s ξ * Gt s ξ)) - c ≤ 0 := by
      intro s hs
      have h1 := cutE_deriv_le hFc hG hL hs.1 (hbc s hs.1)
      have h2 := hM s ⟨hs.1, hs.2.le⟩ (2 * L) (by positivity)
      have he := exp_pos (-(2 * q) * s)
      have h3 : exp (-(2 * q) * s) ≤ exp (2 * |q| * t) := by
        refine exp_le_exp.mpr ?_
        have := neg_abs_le q
        nlinarith [abs_nonneg q, hs.1, hs.2]
      have hML : 0 ≤ 2 / L ^ 2 * M := by
        have := (hcut_le L hL s hs.1)
        exact mul_nonneg (by positivity) (this.1.trans (this.2.trans h2))
      have h4 : exp (-(2 * q) * s) * (2 / L ^ 2 *
          ∫ ξ in (0 : ℝ)..(2 * L), rho F ε ξ * G s ξ ^ 2) ≤ c := by
        rw [hc]
        exact mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_nonneg (by positivity) ((hcut_le L hL s hs.1).1.trans (hcut_le L hL s hs.1).2))
          (exp_pos _).le
      have h5 := mul_le_mul_of_nonneg_left h1 he.le
      nlinarith
    have hanti : ∀ s₀ ∈ Ioo 0 t, Φ t ≤ Φ s₀ := by
      intro s₀ hs₀
      have hA : AntitoneOn Φ (Icc s₀ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
          (fun s hs => (hΦd s (by linarith [hs.1, hs₀.1])).continuousAt.continuousWithinAt)
          ?_ ?_
        · rw [interior_Icc]
          exact fun s hs => (hΦd s (by linarith [hs.1, hs₀.1])).differentiableAt
            |>.differentiableWithinAt
        · rw [interior_Icc]
          intro s hs
          rw [(hΦd s (by linarith [hs.1, hs₀.1])).deriv]
          exact hneg s ⟨by linarith [hs.1, hs₀.1], hs.2⟩
      exact hA ⟨le_rfl, hs₀.2.le⟩ ⟨hs₀.2.le, le_rfl⟩ hs₀.2.le
    have hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
      have hE : Tendsto (cutE F ε L G) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (hinit (2 * L) (by positivity))
        · filter_upwards [self_mem_nhdsWithin] with s hs using (hcut_le L hL s hs).1
        · filter_upwards [self_mem_nhdsWithin] with s hs using (hcut_le L hL s hs).2
      have he : Tendsto (fun s => exp (-(2 * q) * s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hcont : Continuous fun s : ℝ => exp (-(2 * q) * s) := by fun_prop
        have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have hcs : Tendsto (fun s : ℝ => c * s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ((continuous_const.mul continuous_id : Continuous fun s : ℝ => c * s).tendsto' 0 0 (by
            simp)).mono_left nhdsWithin_le_nhds
      have h := (he.mul hE).sub hcs
      rw [one_mul, sub_zero] at h
      exact h
    have hΦt : Φ t ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs using hanti s hs
    simp only [hΦ] at hΦt
    have he := exp_pos (2 * q * t)
    have hmul : exp (2 * q * t) * exp (-(2 * q) * t) = 1 := by rw [← exp_add]; ring_nf; simp
    calc cutE F ε L G t = exp (2 * q * t) * (exp (-(2 * q) * t) * cutE F ε L G t) := by
          rw [← mul_assoc, hmul, one_mul]
      _ ≤ exp (2 * q * t) * (c * t) := mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = _ := by ring
  -- step 2: `∫₀^{ξ₀+1} ρ G(t)² = 0`
  set L' := ξ₀ + 1 with hL'
  have hL'pos : 0 < L' := by linarith
  have hGc : ∀ L, ContinuousOn (G t) (Icc 0 L) := fun L => (hG.contG ht).mono Icc_subset_Ici_self
  have hI0 : ∫ ξ in (0 : ℝ)..L', rho F ε ξ * G t ξ ^ 2 ≤ 0 := by
    have hlimL : Tendsto (fun L : ℝ => 16 / 9 * (exp (2 * q * t) *
        (exp (2 * |q| * t) * (2 / L ^ 2 * M) * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => 2 / L ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      have := ((((h1.mul_const M).const_mul (exp (2 * |q| * t))).mul_const t).const_mul
        (exp (2 * q * t))).const_mul (16 / 9)
      simpa using this
    refine ge_of_tendsto hlimL ?_
    filter_upwards [eventually_ge_atTop L'] with L hL
    have hLpos : 0 < L := by linarith
    have hL2 : L ≤ 2 * L := by linarith
    have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun ξ => rho F ε ξ * G t ξ ^ 2) volume a b := fun a b ha hab =>
      ((hρc.continuousOn.mul ((hGc b).pow 2)).mono (Icc_subset_Icc ha le_rfl)
        |>.intervalIntegrable_of_Icc hab)
    have s1 : ∫ ξ in (0 : ℝ)..L', rho F ε ξ * G t ξ ^ 2 ≤
        ∫ ξ in (0 : ℝ)..L, rho F ε ξ * G t ξ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hL'pos.le hL
        (Eventually.of_forall fun ξ => mul_nonneg (exp_pos _).le (sq_nonneg _))
        (hint 0 L le_rfl hLpos.le)
    have hwG : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable
        (fun ξ => rho F ε ξ * phi L ξ ^ 2 * G t ξ ^ 2) volume a b := fun a b ha hab =>
      (((hρc.continuousOn.mul ((continuous_phi L).continuousOn.pow 2)).mul ((hGc b).pow 2)).mono
        (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
    have s2 : ∫ ξ in (0 : ℝ)..L, rho F ε ξ * G t ξ ^ 2 ≤
        16 / 9 * ∫ ξ in (0 : ℝ)..L, rho F ε ξ * phi L ξ ^ 2 * G t ξ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hLpos.le (hint 0 L le_rfl hLpos.le)
        ((hwG 0 L le_rfl hLpos.le).const_mul _) fun ξ hξ => ?_
      have hφ := phi_ge hLpos hξ
      have hφ2 : 9 / 16 ≤ phi L ξ ^ 2 := by nlinarith
      have hρG : 0 ≤ rho F ε ξ * G t ξ ^ 2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
      nlinarith
    have s3 : ∫ ξ in (0 : ℝ)..L, rho F ε ξ * phi L ξ ^ 2 * G t ξ ^ 2 ≤ cutE F ε L G t :=
      intervalIntegral.integral_mono_interval le_rfl hLpos.le hL2
        (Eventually.of_forall fun ξ =>
          mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) (sq_nonneg _))
        (hwG 0 (2 * L) le_rfl (by linarith))
    have s4 := hstep L hLpos
    calc ∫ ξ in (0 : ℝ)..L', rho F ε ξ * G t ξ ^ 2 ≤ 16 / 9 * cutE F ε L G t := by
          nlinarith [s1, s2, s3]
      _ ≤ _ := mul_le_mul_of_nonneg_left s4 (by norm_num)
  -- step 3: positivity
  by_contra hne
  have hpos : 0 < ∫ ξ in (0 : ℝ)..L', rho F ε ξ * G t ξ ^ 2 :=
    ODE.intervalIntegral_pos_of_pos_at (hρc.continuousOn.mul ((hGc L').pow 2))
      (fun ξ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) ⟨hξ₀, by linarith⟩
      (mul_pos (exp_pos _) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))))
  linarith

end General

/-! ### The explicit start-up solution for `F = ξ` lies in the uniqueness class -/

section Explicit

open Nanofluid.Heat Nanofluid.Explicit Nanofluid.SelectedGeneral

variable {Hs Hs' : ℝ → ℝ}

lemma A_four {τ : ℝ} (hτ : 0 < τ) : A τ = 2 * A (4 * τ) := by
  have h4 : √(4 * π * (4 * τ)) = 2 * √(4 * π * τ) := by
    rw [show 4 * π * (4 * τ) = 2 ^ 2 * (4 * π * τ) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  have : 0 < √(4 * π * τ) := sqrt_pos.mpr (by positivity)
  simp only [A, h4]
  field_simp

/-- **Gaussian decay, uniform in time.** If `|g(y)| ≤ B e^{-ay²}` on `[0, ∞)`, then
`|heatDir g τ x| ≤ 2B e^{-(3/4) a x²/(1 + 4aτ)}` for `x ≥ 0` and every `τ > 0`. -/
theorem abs_heatDir_le_unif {g : ℝ → ℝ} {a B : ℝ} (ha : 0 < a)
    (hB : ∀ y, 0 ≤ y → |g y| ≤ B * exp (-(a * y ^ 2))) {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    |heatDir g τ x| ≤ 2 * B * exp (-(3 / 4 * (a * x ^ 2 / (1 + 4 * a * τ)))) := by
  have hB0 : 0 ≤ B := by
    have := hB 0 le_rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      exp_zero, mul_one] at this
    linarith [abs_nonneg (g 0)]
  have h4τ : 0 < 4 * τ := by positivity
  set E := exp (-(3 / 4 * (a * x ^ 2 / (1 + 4 * a * τ)))) with hE
  have hE0 : 0 < E := exp_pos _
  have hKi := integrable_K (4 * τ) h4τ x
  have hKone : ∫ y, K (4 * τ) (x - y) = 1 := by
    have := integral_K_mul h4τ x (fun _ => 1)
    simp only [mul_one] at this
    rw [this, integral_K_one]
  rw [heatDir, ← Real.norm_eq_abs]
  calc ‖∫ y in Ioi 0, D τ x y * g y‖ ≤ ∫ y in Ioi 0, 2 * B * E * K (4 * τ) (x - y) := by
        refine norm_integral_le_of_norm_le (hKi.const_mul _).integrableOn ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
        have hy' : (0 : ℝ) < y := hy
        have hD0 := D_nonneg hτ hx hy'.le
        have hDK : D τ x y ≤ K τ (x - y) := by have := K_pos hτ (x + y); rw [D]; linarith
        have hcomb := gauss_combine (x := x) (y := y) hτ ha.le
        have hexp : K τ (x - y) * exp (-(a * y ^ 2)) ≤ E * (2 * K (4 * τ) (x - y)) := by
          rw [K, K, A_four hτ]
          have hA := A_pos h4τ
          have h1 : exp (-(x - y) ^ 2 / (4 * τ)) * exp (-(a * y ^ 2)) ≤
              E * exp (-(x - y) ^ 2 / (4 * (4 * τ))) := by
            rw [← exp_add, hE, ← exp_add]
            refine exp_le_exp.mpr ?_
            have e1 : -(x - y) ^ 2 / (4 * τ) = -((x - y) ^ 2 / (4 * τ)) := by ring
            have e2 : -(x - y) ^ 2 / (4 * (4 * τ)) = -((x - y) ^ 2 / (4 * τ)) / 4 := by
              field_simp
            rw [e1, e2]
            have hs : 0 ≤ (x - y) ^ 2 / (4 * τ) := by positivity
            nlinarith [hcomb, mul_nonneg ha.le (sq_nonneg y)]
          calc 2 * A (4 * τ) * exp (-(x - y) ^ 2 / (4 * τ)) * exp (-(a * y ^ 2))
              = 2 * A (4 * τ) * (exp (-(x - y) ^ 2 / (4 * τ)) * exp (-(a * y ^ 2))) := by ring
            _ ≤ 2 * A (4 * τ) * (E * exp (-(x - y) ^ 2 / (4 * (4 * τ)))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hD0]
        calc D τ x y * |g y| ≤ K τ (x - y) * (B * exp (-(a * y ^ 2))) :=
              mul_le_mul hDK (hB y hy'.le) (abs_nonneg _) (K_pos hτ _).le
          _ = B * (K τ (x - y) * exp (-(a * y ^ 2))) := by ring
          _ ≤ B * (E * (2 * K (4 * τ) (x - y))) := mul_le_mul_of_nonneg_left hexp hB0
          _ = 2 * B * E * K (4 * τ) (x - y) := by ring
    _ ≤ ∫ y, 2 * B * E * K (4 * τ) (x - y) :=
        setIntegral_le_integral (hKi.const_mul _) (Eventually.of_forall fun y =>
          mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hB0) hE0.le) (K_pos h4τ _).le)
    _ = 2 * B * E := by rw [integral_const_mul, hKone, mul_one]

lemma abs_integral_kernel_le {k g Bd : ℝ → ℝ} {M : ℝ}
    (hBd : Integrable Bd) (hkB : ∀ y, |k y| ≤ Bd y)
    (hM : ∀ y, 0 ≤ y → |g y| ≤ M) : |∫ y in Ioi 0, k y * g y| ≤ M * ∫ y, Bd y := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  rw [← Real.norm_eq_abs]
  calc ‖∫ y in Ioi 0, k y * g y‖ ≤ ∫ y in Ioi 0, Bd y * M :=
        norm_integral_le_of_norm_le (hBd.mul_const M).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hkB y) (hM y (le_of_lt hy)) (abs_nonneg _)
              ((abs_nonneg _).trans (hkB y)))
    _ ≤ ∫ y, Bd y * M := setIntegral_le_integral (hBd.mul_const M)
        (Eventually.of_forall fun y => mul_nonneg ((abs_nonneg _).trans (hkB y)) hM0)
    _ = M * ∫ y, Bd y := by rw [integral_mul_const, mul_comm]

/-- `∂_ξ` of the explicit solution. -/
noncomputable def HxE (ε μ : ℝ) (Hs Hs' : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  Hs' ξ + exp (ε * μ * t) * Ux ε (gsel Hs) t ξ

/-- `∂_ξ²` of the explicit solution. -/
noncomputable def HxxE (ε μ : ℝ) (Hs Hs' : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  -(ε * (ξ + 0) * Hs' ξ) - ε * μ * Hs ξ + exp (ε * μ * t) * Uxx ε (gsel Hs) t ξ

/-- `∂_t` of the explicit solution. -/
noncomputable def HtE (ε μ : ℝ) (Hs : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  ε * μ * exp (ε * μ * t) * U ε (gsel Hs) t ξ +
    exp (ε * μ * t) * (Uxx ε (gsel Hs) t ξ + ε * ξ * Ux ε (gsel Hs) t ξ)

/-- The explicit start-up solution is a classical solution in the sense of `IsHalfSol`. -/
theorem Hst_isHalfSol (hε : 0 < ε) (hμ : 0 ≤ μ) (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs')
    (hs0 : Hs 0 = 1) (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) :
    IsHalfSol (fun ξ => ξ + 0) ε μ (Hst ε μ Hs) (HxE ε μ Hs Hs') (HxxE ε μ Hs Hs')
      (HtE ε μ Hs) := by
  obtain ⟨hpde, -, -, -⟩ := startup_exists hε hμ hHs hs0 hso
  have hgc := continuous_gsel hHs
  obtain ⟨M, hM⟩ := gsel_bounded hHs hμ hso
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  refine ⟨fun t ht ξ hξ => ⟨(hpde t ht ξ hξ).1, (hpde t ht ξ hξ).2.1⟩,
    fun ξ hξ t ht => (hpde t ht ξ hξ).2.2.1, fun t ht ξ hξ => (hpde t ht ξ hξ).2.2.2,
    fun t ht => ?_, fun t₀ ht₀ L => ?_⟩
  · have hU : Continuous (U ε (gsel Hs) t) := continuous_iff_continuousAt.mpr fun ξ =>
      (hasDerivAt_U_x hε hgc hM ht ξ).continuousAt
    have hUx : Continuous (Ux ε (gsel Hs) t) := continuous_iff_continuousAt.mpr fun ξ =>
      (hasDerivAt_U_xx hε hgc hM ht ξ).continuousAt
    have hUxx : Measurable (Uxx ε (gsel Hs) t) := by
      have : Uxx ε (gsel Hs) t = deriv (Ux ε (gsel Hs) t) :=
        funext fun ξ => (hasDerivAt_U_xx hε hgc hM ht ξ).deriv.symm
      rw [this]; exact measurable_deriv _
    have h1 := hU.measurable
    have h2 := hUx.measurable
    unfold HtE
    fun_prop
  · -- local bounds on `[t₀/2, 2t₀] × [0, L]`
    set a := tau ε (t₀ / 2) with ha
    set b := tau ε (2 * t₀) with hb
    have ha0 : 0 < a := tau_pos hε (by linarith)
    set R := |L| * exp (ε * (2 * t₀)) with hR
    set I := ∫ y, Bnd a b R y with hI
    have hI0 : 0 ≤ I := integral_nonneg fun y => Bnd_nonneg ha0 y
    set E1 := exp (|ε * μ| * (2 * t₀)) with hE1
    set E2 := exp (ε * (2 * t₀)) with hE2
    refine ⟨(M + E1 * M) + (|ε * μ| * E1 * M + E1 * (E2 ^ 2 * (M * I) + ε * |L| * (E2 * (M * I)))),
      fun t ht ξ hξ => ?_⟩
    have ht0 : 0 < t := by linarith [ht.1]
    have hτ := tau_pos hε ht0
    have hτa : a ≤ tau ε t := tau_mono hε ht.1
    have hτb : tau ε t ≤ b := tau_mono hε ht.2
    have he : exp (ε * t) ≤ E2 := exp_le_exp.mpr (by nlinarith [ht.2])
    have he0 := exp_pos (ε * t)
    have hξ0 : 0 ≤ ξ := hξ.1
    have hξL : |ξ| ≤ |L| := by
      rw [abs_of_nonneg hξ0]; exact hξ.2.trans (le_abs_self L)
    have hX : |ξ * exp (ε * t)| ≤ R := by
      rw [abs_mul, abs_of_pos he0]; exact mul_le_mul hξL he he0.le (abs_nonneg _)
    have hE1t : exp (ε * μ * t) ≤ E1 := by
      refine exp_le_exp.mpr ?_
      have := le_abs_self (ε * μ)
      nlinarith [abs_nonneg (ε * μ), ht.2]
    have hE1p := exp_pos (ε * μ * t)
    have hHs : |Hs ξ| ≤ M := by
      have := hM ξ hξ0; rwa [gsel, abs_neg, max_eq_left hξ0] at this
    have hU : |U ε (gsel Hs) t ξ| ≤ M :=
      abs_heatDir_le_sup hM hτ (mul_nonneg hξ0 he0.le)
    have hUx : |Ux ε (gsel Hs) t ξ| ≤ E2 * (M * I) := by
      rw [Ux, abs_mul, abs_of_pos he0]
      refine mul_le_mul he (abs_integral_kernel_le (integrable_Bnd
        (ha0.trans_le (hτa.trans hτb))) (fun y => (D_bound ha0 hτa hτb hX y).2.1) hM)
        (abs_nonneg _) (exp_pos _).le
    have hUxx : |Uxx ε (gsel Hs) t ξ| ≤ E2 ^ 2 * (M * I) := by
      rw [Uxx, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul (pow_le_pow_left₀ he0.le he 2) (abs_integral_kernel_le
        (integrable_Bnd (ha0.trans_le (hτa.trans hτb)))
        (fun y => (D_bound ha0 hτa hτb hX y).2.2) hM) (abs_nonneg _) (by positivity)
    have hE10 : 0 ≤ E1 := (exp_pos _).le
    have hMI : 0 ≤ M * I := mul_nonneg hM0 hI0
    have hb1 : |Hst ε μ Hs t ξ| ≤ M + E1 * M := by
      rw [Hst]
      refine (abs_add_le _ _).trans (add_le_add hHs ?_)
      rw [abs_mul, abs_of_pos hE1p]
      exact mul_le_mul hE1t hU (abs_nonneg _) hE10
    have hb2 : |HtE ε μ Hs t ξ| ≤
        |ε * μ| * E1 * M + E1 * (E2 ^ 2 * (M * I) + ε * |L| * (E2 * (M * I))) := by
      rw [HtE]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hE1p]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE1t (abs_nonneg _)) hU (abs_nonneg _)
          (by positivity)
      · rw [abs_mul, abs_of_pos hE1p]
        refine mul_le_mul hE1t ((abs_add_le _ _).trans (add_le_add hUxx ?_)) (abs_nonneg _)
          hE10
        rw [abs_mul, abs_mul, abs_of_pos hε]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hξL hε.le) hUx (abs_nonneg _)
          (by positivity)
    have hpos1 : 0 ≤ M + E1 * M := by positivity
    have hpos2 : 0 ≤ |ε * μ| * E1 * M + E1 * (E2 ^ 2 * (M * I) + ε * |L| * (E2 * (M * I))) := by
      positivity
    exact ⟨hb1.trans (le_add_of_nonneg_right hpos2), hb2.trans (le_add_of_nonneg_left hpos1)⟩

/-- The explicit start-up solution is bounded in `L²_ρ(0, ∞)` on bounded time intervals. -/
theorem Hst_bdd (hε : 0 < ε) (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs') (hs0 : Hs 0 = 1)
    (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) :
    ∀ T, 0 < T → ∃ Mb, ∀ t ∈ Ioc 0 T, ∀ L, 0 ≤ L →
      ∫ ξ in (0 : ℝ)..L, rho (fun ξ => ξ + 0) ε ξ * Hst ε μ Hs t ξ ^ 2 ≤ Mb := by
  intro T hT
  obtain ⟨B, hB0, hB⟩ := gsel_gauss hε hHs hs0 hso
  have hMB : ∀ y, 0 ≤ y → |gsel Hs y| ≤ B := fun y hy => (hB y hy).trans
    (mul_le_of_le_one_right hB0 (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  set K₀ := B * (1 + 2 * exp (|ε * μ| * T)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hgi : IntegrableOn (fun ξ : ℝ => (1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))) (Ioi 0) :=
    (Nanofluid.Heat.integrable_poly_gauss (by positivity)).integrableOn
  refine ⟨∫ ξ in Ioi 0, K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))), fun t ht L hL => ?_⟩
  have ht0 := ht.1
  have hρc : Continuous (rho (fun ξ => ξ + 0) ε) :=
    continuous_rho (Nanofluid.Shifted.drift_linear 0).cont
  have hpt : ∀ ξ, 0 ≤ ξ → |Hst ε μ Hs t ξ| ≤ K₀ * exp (-(9 * ε / 32 * ξ ^ 2)) := by
    intro ξ hξ
    set a := 3 * ε / 8 with ha
    have hdec : exp (-(3 / 4 * (a * (ξ * exp (ε * t)) ^ 2 / (1 + 4 * a * tau ε t)))) ≤
        exp (-(9 * ε / 32 * ξ ^ 2)) := by
      refine exp_le_exp.mpr ?_
      rw [mul_div_assoc]
      have hX := sq_le_X_ratio hε (a := a) (by positivity) (by rw [ha]; linarith) ht0.le ξ
      have := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ a)
      rw [ha] at this ⊢
      nlinarith
    have hU := abs_heatDir_le_unif (g := gsel Hs) (by positivity : (0 : ℝ) < a) hB
      (tau_pos hε ht0) (mul_nonneg hξ (exp_pos (ε * t)).le)
    have hHs : |Hs ξ| ≤ B * exp (-(9 * ε / 32 * ξ ^ 2)) := by
      have := hB ξ hξ
      rw [gsel, abs_neg, max_eq_left hξ] at this
      refine this.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB0)
      nlinarith [sq_nonneg ξ]
    have hE1 : exp (ε * μ * t) ≤ exp (|ε * μ| * T) := by
      refine exp_le_exp.mpr ?_
      have := le_abs_self (ε * μ)
      nlinarith [abs_nonneg (ε * μ), ht.2]
    rw [Hst]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have hU' : |U ε (gsel Hs) t ξ| ≤ 2 * B * exp (-(9 * ε / 32 * ξ ^ 2)) :=
      hU.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
    calc |Hs ξ| + exp (ε * μ * t) * |U ε (gsel Hs) t ξ|
        ≤ B * exp (-(9 * ε / 32 * ξ ^ 2)) +
            exp (|ε * μ| * T) * (2 * B * exp (-(9 * ε / 32 * ξ ^ 2))) :=
          add_le_add hHs (mul_le_mul hE1 hU' (abs_nonneg _) (exp_pos _).le)
      _ = K₀ * exp (-(9 * ε / 32 * ξ ^ 2)) := by rw [hK₀]; ring
  have hbound : ∀ ξ, 0 ≤ ξ → rho (fun ξ => ξ + 0) ε ξ * Hst ε μ Hs t ξ ^ 2 ≤
      K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))) := by
    intro ξ hξ
    rw [rho_lin hξ]
    have hsq : Hst ε μ Hs t ξ ^ 2 ≤ (K₀ * exp (-(9 * ε / 32 * ξ ^ 2))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt ξ hξ) 2
    have e1 : exp (-(9 * ε / 32 * ξ ^ 2)) ^ 2 = exp (-(9 * ε / 16 * ξ ^ 2)) := by
      rw [← exp_nat_mul]; ring_nf
    have e2 : exp (ε / 2 * ξ ^ 2) * exp (-(9 * ε / 16 * ξ ^ 2)) = exp (-ξ ^ 2 / (16 / ε)) := by
      rw [← exp_add]; congr 1; field_simp; ring
    calc exp (ε / 2 * ξ ^ 2) * Hst ε μ Hs t ξ ^ 2
        ≤ exp (ε / 2 * ξ ^ 2) * (K₀ * exp (-(9 * ε / 32 * ξ ^ 2))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (exp_pos _).le
      _ = K₀ ^ 2 * (exp (ε / 2 * ξ ^ 2) * exp (-(9 * ε / 32 * ξ ^ 2)) ^ 2) := by ring
      _ = K₀ ^ 2 * exp (-ξ ^ 2 / (16 / ε)) := by rw [e1, e2]
      _ ≤ K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [exp_pos (-ξ ^ 2 / (16 / ε)), sq_nonneg ξ]
  have hcont : ContinuousOn (Hst ε μ Hs t) (Ici 0) := continuousOn_Hst hε hHs hMB ht0
  have hgL : IntervalIntegrable (fun ξ : ℝ => K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))))
      volume 0 L := (by fun_prop : Continuous fun ξ : ℝ =>
        K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε)))).intervalIntegrable _ _
  calc ∫ ξ in (0 : ℝ)..L, rho (fun ξ => ξ + 0) ε ξ * Hst ε μ Hs t ξ ^ 2
      ≤ ∫ ξ in (0 : ℝ)..L, K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))) :=
        intervalIntegral.integral_mono_on hL
          ((hρc.continuousOn.mul ((hcont.mono Icc_subset_Ici_self).pow 2)).intervalIntegrable_of_Icc
            hL) hgL fun ξ hξ => hbound ξ hξ.1
    _ = ∫ ξ in Ioc 0 L, K₀ ^ 2 * ((1 + ξ ^ 2) * exp (-ξ ^ 2 / (16 / ε))) :=
        intervalIntegral.integral_of_le hL
    _ ≤ _ := setIntegral_mono_set (hgi.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ _ => by positivity)
        (Eventually.of_forall fun x (hx : x ∈ Ioc (0 : ℝ) L) => Ioc_subset_Ioi_self hx)

end Explicit

/-! ### Well-posedness of the cold start-up problem -/

section Wellposed

/-- **The start-up class.** Classical solutions of `H_t = H'' + εFH' + εμH` on
`(0, ∞) × [0, ∞)` with `H(t, 0) = 1`, starting from the cold state in `L²_ρ(0, L)` for every `L`
and bounded in `L²_ρ(0, ∞)` on bounded time intervals. This is the classical counterpart of the
paper's problem (4.4) posed in `L²_ρ`. -/
def StartupClass (F : ℝ → ℝ) (ε μ : ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  (∃ Hx Hxx Ht : ℝ → ℝ → ℝ, IsHalfSol F ε μ H Hx Hxx Ht) ∧
  (∀ t, 0 < t → H t 0 = 1) ∧
  (∀ L, 0 ≤ L →
    Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ T, 0 < T → ∃ M, ∀ t ∈ Ioc 0 T, ∀ L, 0 ≤ L → ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2 ≤ M)

lemma integral_sub_sq_le (hFc : ContinuousOn F (Ici 0)) {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L)) :
    0 ≤ ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (f ξ - g ξ) ^ 2 ∧
    ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (f ξ - g ξ) ^ 2 ≤
      2 * (∫ ξ in (0 : ℝ)..L, rho F ε ξ * f ξ ^ 2) + 2 * ∫ ξ in (0 : ℝ)..L, rho F ε ξ * g ξ ^ 2 :=
          by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  have i1 : IntervalIntegrable (fun ξ => rho F ε ξ * f ξ ^ 2) volume 0 L :=
    (hρc.mul (hf.pow 2)).intervalIntegrable_of_Icc hL
  have i2 : IntervalIntegrable (fun ξ => rho F ε ξ * g ξ ^ 2) volume 0 L :=
    (hρc.mul (hg.pow 2)).intervalIntegrable_of_Icc hL
  refine ⟨intervalIntegral.integral_nonneg hL fun ξ _ => mul_nonneg (exp_pos _).le (sq_nonneg _),
    ?_⟩
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine intervalIntegral.integral_mono_on hL
    ((hρc.mul ((hf.sub hg).pow 2)).intervalIntegrable_of_Icc hL)
    ((i1.const_mul 2).add (i2.const_mul 2)) fun ξ _ => ?_
  have hρ : 0 < rho F ε ξ := exp_pos _
  nlinarith [mul_nonneg hρ.le (sq_nonneg (f ξ + g ξ))]

/-- **Uniqueness of the start-up solution, general drift.** Two members of the start-up class
coincide on `(0, ∞) × [0, ∞)`. -/
theorem startup_class_unique (hFc : ContinuousOn F (Ici 0)) {H₁ H₂ : ℝ → ℝ → ℝ}
    (h₁ : StartupClass F ε μ H₁) (h₂ : StartupClass F ε μ H₂) :
    ∀ t, 0 < t → ∀ ξ, 0 ≤ ξ → H₁ t ξ = H₂ t ξ := by
  obtain ⟨⟨Hx₁, Hxx₁, Ht₁, hs₁⟩, hb₁, hi₁, hd₁⟩ := h₁
  obtain ⟨⟨Hx₂, Hxx₂, Ht₂, hs₂⟩, hb₂, hi₂, hd₂⟩ := h₂
  have hG := hs₁.sub hs₂
  have hcont : ∀ t, 0 < t → ∀ L, ContinuousOn (H₁ t) (Icc 0 L) ∧ ContinuousOn (H₂ t) (Icc 0 L) :=
    fun t ht L => ⟨(hs₁.contG ht).mono Icc_subset_Ici_self, (hs₂.contG ht).mono Icc_subset_Ici_self⟩
  intro t ht ξ hξ
  have h := halfline_unique hFc hG (fun t ht => by simp [hb₁ t ht, hb₂ t ht]) ?_ ?_ t ht ξ hξ
  · exact sub_eq_zero.mp h
  · intro L hL
    have hlim := ((hi₁ L hL).const_mul 2).add ((hi₂ L hL).const_mul 2)
    rw [mul_zero, add_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (integral_sub_sq_le (ε := ε) hFc hL (hcont s hs L).1 (hcont s hs L).2).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (integral_sub_sq_le (ε := ε) hFc hL (hcont s hs L).1 (hcont s hs L).2).2
  · intro T hT
    obtain ⟨M₁, hM₁⟩ := hd₁ T hT
    obtain ⟨M₂, hM₂⟩ := hd₂ T hT
    refine ⟨2 * M₁ + 2 * M₂, fun s hs L hL => ?_⟩
    have := (integral_sub_sq_le (ε := ε) hFc hL (hcont s hs.1 L).1 (hcont s hs.1 L).2).2
    linarith [hM₁ s hs L hL, hM₂ s hs L hL]

open Nanofluid.Heat Nanofluid.Explicit Nanofluid.SelectedGeneral

/-- The explicit solution belongs to the start-up class. -/
theorem Hst_mem (hε : 0 < ε) (hμ : 0 ≤ μ) {Hs Hs' : ℝ → ℝ}
    (hHs : IsSol (fun ξ => ξ + 0) ε μ Hs Hs') (hs0 : Hs 0 = 1)
    (hso : Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) :
    StartupClass (fun ξ => ξ + 0) ε μ (Hst ε μ Hs) := by
  obtain ⟨-, hbc, -, hL2⟩ := startup_exists hε hμ hHs hs0 hso
  exact ⟨⟨_, _, _, Hst_isHalfSol hε hμ hHs hs0 hso⟩, hbc, hL2, Hst_bdd hε hHs hs0 hso⟩

/-- **Proposition 4 for `F = ξ`: well-posedness and long-time behaviour.** Let `ε > 0` and
`q = εμ`, with `μ ≥ 0` not a resonance, and let `q₁ = 2ε`. Then the selected solution `H_sel`
exists, and the start-up class contains a solution. Every solution `H` in the class (they all
coincide) satisfies:
* `|H(t, ξ) - H_sel(ξ)| ≤ C ξ e^{-(q₁ - q)t}` for `t ≥ ln 2/(2ε)`;
* `H(t) - H_sel ∈ L²_ρ(0, ∞)` and `c e^{-2(q₁-q)t} ≤ ‖H(t) - H_sel‖²_ρ ≤ C' e^{-2(q₁-q)t}` for
  large `t`;
* `e^{(q₁ - q)t}(H(t, ξ) - H_sel(ξ)) → κ ξ e^{-εξ²/2}` with `κ ≠ 0`.
In particular, for `q < q₁` the solution of (4.4) converges to `H_sel` exactly at the rate
`e^{-(q₁-q)t}`. For `q > q₁` its distance to `H_sel` grows like `e^{(q-q₁)t}`. -/
theorem prop4_S0_wellposed (hε : 0 < ε) (hμ : 0 ≤ μ) (hres : ∀ k : ℕ, μ ≠ 2 * (k + 1)) :
    ∃ Hs Hs' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε μ Hs Hs' ∧ Hs 0 = 1 ∧
      (Hs =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) ∧
      (∃ H, StartupClass (fun ξ => ξ + 0) ε μ H) ∧
      (∀ H₁ H₂, StartupClass (fun ξ => ξ + 0) ε μ H₁ → StartupClass (fun ξ => ξ + 0) ε μ H₂ →
        ∀ t, 0 < t → ∀ ξ, 0 ≤ ξ → H₁ t ξ = H₂ t ξ) ∧
      ∃ C C' c κ : ℝ, 0 < c ∧ κ ≠ 0 ∧ ∀ H, StartupClass (fun ξ => ξ + 0) ε μ H →
        (∀ t, log 2 / (2 * ε) ≤ t → ∀ ξ, 0 ≤ ξ →
          |H t ξ - Hs ξ| ≤ C * ξ * exp (-(2 * ε - ε * μ) * t)) ∧
        (∀ t, log 2 / (2 * ε) ≤ t →
          IntegrableOn (fun ξ => rho (fun ξ => ξ + 0) ε ξ * (H t ξ - Hs ξ) ^ 2) (Ioi 0) ∧
          ∫ ξ in Ioi 0, rho (fun ξ => ξ + 0) ε ξ * (H t ξ - Hs ξ) ^ 2 ≤
            C' * exp (-(2 * (2 * ε - ε * μ)) * t)) ∧
        (∀ᶠ t in atTop, c * exp (-(2 * (2 * ε - ε * μ)) * t) ≤
          ∫ ξ in Ioi 0, rho (fun ξ => ξ + 0) ε ξ * (H t ξ - Hs ξ) ^ 2) ∧
        (∀ ξ, 0 < ξ → Tendsto (fun t => exp ((2 * ε - ε * μ) * t) * (H t ξ - Hs ξ)) atTop
          (𝓝 (κ * (ξ * exp (-(ε / 2 * ξ ^ 2)))))) := by
  have hsel := (Nanofluid.HermiteAll.prop5_S0_all (c := ε) (D := 1) hε one_pos hμ).2 hres
  simp only [div_one] at hsel
  obtain ⟨Hs, Hs', hHs, hs0, hso, -, -⟩ := hsel
  have hμ2 : μ ≠ 2 := by have := hres 0; norm_num at this; exact this
  have hFc := (Nanofluid.Shifted.drift_linear 0).cont
  have hmem := Hst_mem hε hμ hHs hs0 hso
  obtain ⟨C, hC⟩ := startup_rate hε hHs hs0 hso
  obtain ⟨C', hC'⟩ := startup_L2 hε hHs hs0 hso
  obtain ⟨c, hc, hlow⟩ := startup_L2_lower hε hμ2 hHs hs0 hso
  refine ⟨Hs, Hs', hHs, hs0, hso, ⟨_, hmem⟩,
    fun H₁ H₂ h₁ h₂ => startup_class_unique hFc h₁ h₂,
    C, C', c, -(A 1 * √(2 * ε) ^ 3 / (ε * (2 - μ))), hc, ?_, fun H hH => ?_⟩
  · have h1 := A_pos one_pos
    have h2 : 0 < √(2 * ε) := sqrt_pos.mpr (by positivity)
    have h3 : ε * (2 - μ) ≠ 0 := mul_ne_zero hε.ne' (sub_ne_zero.mpr (Ne.symm hμ2))
    rw [neg_ne_zero]
    exact div_ne_zero (by positivity) h3
  have heq := startup_class_unique hFc hH hmem
  have ht₁ : 0 < log 2 / (2 * ε) := by have := log_pos one_lt_two; positivity
  have hint_eq : ∀ t, 0 < t → ∫ ξ in Ioi 0, rho (fun ξ => ξ + 0) ε ξ * (H t ξ - Hs ξ) ^ 2 =
      ∫ ξ in Ioi 0, rho (fun ξ => ξ + 0) ε ξ * (Hst ε μ Hs t ξ - Hs ξ) ^ 2 := fun t ht =>
    setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => by rw [heq t ht ξ (le_of_lt hξ)]
  refine ⟨fun t ht ξ hξ => ?_, fun t ht => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [heq t (ht₁.trans_le ht) ξ hξ]; exact hC t ht ξ hξ
  · have ht0 := ht₁.trans_le ht
    obtain ⟨hi, hb⟩ := hC' t ht
    refine ⟨hi.congr_fun (fun ξ hξ => by rw [heq t ht0 ξ (le_of_lt hξ)]) measurableSet_Ioi, ?_⟩
    rw [hint_eq t ht0]; exact hb
  · filter_upwards [hlow, eventually_gt_atTop 0] with t h1 h2
    rw [hint_eq t h2]; exact h1
  · refine (startup_asymp hε hμ2 hHs hs0 hso hξ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [heq t ht ξ hξ.le]

end Wellposed

end Nanofluid.Uniqueness
