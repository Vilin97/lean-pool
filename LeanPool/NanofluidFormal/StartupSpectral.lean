/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.HermiteAll
public import LeanPool.NanofluidFormal.FastMode

/-!
Proposition 4 of the paper (start-up selection): the stationary (Sturm–Liouville) part, for a
general drift `F = ξ + δ + r` (hypotheses `SlowMode.Drift`).

The paper works with `T = -d²/dξ² + V` on `L²(0, ∞)`, unitarily equivalent to
`-(∂²_ξ + εF∂_ξ)` on `L²_ρ`, `ρ = e^{εΦ}`, `Φ = ∫₀^ξ F`. Here eigenvalues are defined directly:
`q = εμ` is a Dirichlet eigenvalue (`IsEigen`) if the stationary equation has a nontrivial solution
with `φ(0) = 0` and `∫ ρφ² < ∞`. We prove:
* `prop4_eigen`: `q` is an eigenvalue if and only if the fast solution vanishes at the wall,
  `H_f(0) = 0`, and every eigenfunction is a multiple of `H_f` (simple eigenvalues). The key facts
  are `fast_mem` (`H_f ∈ L²_ρ`) and `slow_not_mem` (a solution with nonzero slow amplitude is not
  in `L²_ρ`), from the growth `Φ ≥ ξ²/2 + O(ξ)` (`Phi_lower`, `decay`);
* `prop4_ground`: if the eigenvalue `q₁ = εμ₁` has a positive eigenfunction `φ₁` (a ground state,
  `GroundState`), then `q₁` is the lowest eigenvalue; for `q < q₁` the selected problem is
  solvable and `H_sel > 0` (Prop. 4(2)); for `q > q₁` every selected solution changes sign
  (Prop. 4(3), stationary part); and `⟨H_sel, φ₁⟩_ρ = φ₁'(0)/(q₁ - q)`. The proofs use the
  paper's identity `(ρ(φ₁'H - φ₁H'))' = (q - q₁) ρ φ₁ H`;
* `prop4_S0`: for `F = ξ` the eigenvalues are exactly `q_k = 2kε` (`μ ∈ {2, 4, …}`), the ground
  state is `ξ e^{-εξ²/2}` (`q₁ = 2ε`), and for every `μ > 2` the selected solution changes sign.
  This completes Proposition 5(2) on the ODE side.

Not formalized: that `T` is self-adjoint with purely discrete spectrum (in particular, existence of
a ground state for a general drift), and the parabolic statements (convergence of the start-up
solution, growth for `q > q₁`), which need semigroup theory. See `FORMALIZATION.md`.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory

namespace Nanofluid.Spectral

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.FastMode

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-! ### Growth of `Φ = ∫₀^ξ F` -/

lemma continuous_Phi (hFc : ContinuousOn F (Ici 0)) : Continuous (Phi F) :=
  continuous_iff_continuousAt.mpr fun ξ =>
    ((continuous_ext hFc).integral_hasStrictDerivAt 0 ξ).hasDerivAt.continuousAt

/-- `Φ(ξ) ≥ ξ²/2 + (δ - 1)ξ + C` for large `ξ`. -/
lemma Phi_lower (hF : Drift F F' δ) :
    ∃ X C : ℝ, 0 ≤ X ∧ ∀ ξ, X ≤ ξ → ξ ^ 2 / 2 + (δ - 1) * ξ + C ≤ Phi F ξ := by
  have hr : Tendsto (fun ξ => F ξ - ξ - δ) atTop (𝓝 0) :=
    hF.rem.trans_tendsto tendsto_inv_atTop_zero
  obtain ⟨X₀, hX₀⟩ :=
    eventually_atTop.mp (hr.eventually (Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)))
  set X := max X₀ 0 with hXdef
  set G : ℝ → ℝ := fun ξ => Phi F ξ - (ξ * ξ / 2 + (δ - 1) * ξ) with hG
  have hGd : ∀ ξ, 0 ≤ ξ → HasDerivAt G (F ξ - (ξ + (δ - 1))) ξ := fun ξ hξ => by
    have h2 : HasDerivAt (fun x : ℝ => x * x / 2 + (δ - 1) * x) (ξ + (δ - 1)) ξ :=
      ((((hasDerivAt_id' ξ).fun_mul (hasDerivAt_id' ξ)).div_const 2).fun_add
        ((hasDerivAt_id' ξ).const_mul (δ - 1))).congr_deriv (by ring)
    exact (hasDerivAt_Phi hF.cont hξ).fun_sub h2
  have hX0 : ∀ ξ, X ≤ ξ → 0 ≤ ξ := fun ξ h => le_trans (le_max_right _ _) h
  have hmono : MonotoneOn G (Ici X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici X)
      (fun x hx => (hGd x (hX0 x hx)).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun x hx => (hGd x (hX0 x (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hGd x (hX0 x (le_of_lt hx))).deriv]
      have : -1 < F x - x - δ := hX₀ x (le_trans (le_max_left _ _) (le_of_lt hx))
      linarith
  refine ⟨X, G X, le_max_right _ _, fun ξ hξ => ?_⟩
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ) hξ
  simp only [hG] at h ⊢
  have := sq ξ
  linarith

/-- `(ξ+δ)^a e^{-εΦ(ξ)} ≤ e^{-ξ}` for large `ξ`, for every `a`. -/
lemma decay (hF : Drift F F' δ) (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ ξ in atTop, 0 ≤ (ξ + δ) ^ a * exp (-(ε * Phi F ξ)) ∧
      (ξ + δ) ^ a * exp (-(ε * Phi F ξ)) ≤ exp (-ξ) := by
  obtain ⟨X, C, -, hΦ⟩ := Phi_lower hF
  have hlim : Tendsto (fun ξ => (ξ + δ) ^ a * exp (-1 * (ξ + δ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos).comp
      (tendsto_atTop_add_const_right _ δ tendsto_id)
  set K := ε * |δ - 1| + ε * |C| + 2 with hK
  filter_upwards [hlim.eventually (gt_mem_nhds (exp_pos (-δ))),
    eventually_ge_atTop (max (max X 1) (max (2 * K / ε) (1 - δ)))] with ξ h1 h2
  have hξX : X ≤ ξ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h2
  have hξ1 : 1 ≤ ξ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h2
  have hξK : 2 * K / ε ≤ ξ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h2
  have hξδ : 1 - δ ≤ ξ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h2
  have hx : 0 < ξ + δ := by linarith
  have hxa : 0 ≤ (ξ + δ) ^ a := rpow_nonneg hx.le a
  refine ⟨mul_nonneg hxa (exp_pos _).le, ?_⟩
  have hK2 : 2 * K ≤ ξ * ε := (div_le_iff₀ hε).mp hξK
  have hd1 : -|δ - 1| * ξ ≤ (δ - 1) * ξ := by nlinarith [neg_abs_le (δ - 1)]
  have hd2 : -|C| * ξ ≤ C := by nlinarith [neg_abs_le C, abs_nonneg C]
  have hΦ2 : 2 * ξ ≤ ε * Phi F ξ := by
    have := hΦ ξ hξX
    have hprod : 0 ≤ ξ * (ε * ξ / 2 - K) :=
      mul_nonneg (by linarith) (by linarith)
    calc 2 * ξ ≤ ξ * (ε * ξ / 2 - ε * |δ - 1| - ε * |C|) := by nlinarith
      _ = ε * (ξ ^ 2 / 2 - |δ - 1| * ξ - |C| * ξ) := by ring
      _ ≤ ε * Phi F ξ := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hsplit : exp (-(2 * ξ)) = exp (-1 * (ξ + δ)) * exp δ * exp (-ξ) := by
    rw [← exp_add, ← exp_add]; ring_nf
  calc (ξ + δ) ^ a * exp (-(ε * Phi F ξ)) ≤ (ξ + δ) ^ a * exp (-(2 * ξ)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hxa
    _ = (ξ + δ) ^ a * exp (-1 * (ξ + δ)) * exp δ * exp (-ξ) := by rw [hsplit]; ring
    _ ≤ exp (-δ) * exp δ * exp (-ξ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le (exp_pos _).le)
          (exp_pos _).le
    _ = exp (-ξ) := by rw [← exp_add, neg_add_cancel, exp_zero, one_mul]

/-! ### The weighted space `L²_ρ` -/

/-- The weight `ρ = e^{εΦ}`. -/
noncomputable def rho (F : ℝ → ℝ) (ε ξ : ℝ) : ℝ := exp (ε * Phi F ξ)

lemma continuous_rho (hFc : ContinuousOn F (Ici 0)) : Continuous (rho F ε) :=
  continuous_exp.comp (continuous_const.mul (continuous_Phi hFc))

lemma rho_mul (F : ℝ → ℝ) (ε ξ : ℝ) : rho F ε ξ * exp (-(ε * Phi F ξ)) = 1 := by
  rw [rho, ← exp_add, add_neg_cancel, exp_zero]

lemma hasDerivAt_rho (hFc : ContinuousOn F (Ici 0)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (rho F ε) (ε * F ξ * rho F ε ξ) ξ :=
  (((hasDerivAt_Phi hFc hξ).const_mul ε).exp).congr_deriv (by simp only [rho]; ring)

/-- `H ∈ L²_ρ((0, ∞))`. -/
def InL2 (F : ℝ → ℝ) (ε : ℝ) (H : ℝ → ℝ) : Prop :=
  IntegrableOn (fun ξ => rho F ε ξ * H ξ ^ 2) (Ioi 0)

/-- The fast asymptotics in terms of `Φ`. -/
lemma fast_form (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ∃ C : ℝ, C ≠ 0 ∧
      Tendsto (fun ξ => Hf ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) atTop (𝓝 C) ∧
      Tendsto (fun ξ => Hf' ξ / ((ξ + δ) * Hf ξ)) atTop (𝓝 (-ε)) := by
  obtain ⟨C, hC, h1, h2⟩ := fast_asymptotics hF hε hf hfn hfo
  refine ⟨C, hC, h1.congr' (eventually_atTop.mpr ⟨0, fun ξ hξ => ?_⟩), h2⟩
  change _ = Hf ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))
  rw [Phi_eq hξ]

/-- Bounds `|H_f| ≤ B x^{μ-1}e^{-εΦ}`, `|H_f'| ≤ B x · x^{μ-1}e^{-εΦ}` (`x = ξ + δ`), and the sign
of `H_f`, for large `ξ`. -/
lemma fast_bound (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ∃ B C : ℝ, 0 < B ∧ C ≠ 0 ∧ ∀ᶠ ξ in atTop, 0 < ξ + δ ∧
      |Hf ξ| ≤ B * ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ))) ∧
      |Hf' ξ| ≤ B * ((ξ + δ) * ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) ∧
      0 < C * Hf ξ := by
  obtain ⟨C, hC, hA, hp⟩ := fast_form hF hε hf hfn hfo
  refine ⟨(|C| + 1) * (ε + 1), C, by positivity, hC, ?_⟩
  have hAabs : ∀ᶠ ξ in atTop, |Hf ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))| < |C| + 1 :=
    hA.abs.eventually (gt_mem_nhds (lt_add_one _))
  have hpabs : ∀ᶠ ξ in atTop, |Hf' ξ / ((ξ + δ) * Hf ξ)| < ε + 1 :=
    hp.abs.eventually (gt_mem_nhds (by rw [abs_neg, abs_of_pos hε]; exact lt_add_one _))
  have hsign : ∀ᶠ ξ in atTop, 0 < C * (Hf ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) :=
    (hA.const_mul C).eventually (lt_mem_nhds (by nlinarith [mul_self_pos.mpr hC]))
  filter_upwards [hAabs, hpabs, hsign, eventually_gt_atTop (-δ)] with ξ h1 h2 h3 h4
  have hx : 0 < ξ + δ := by linarith
  have hden : 0 < (ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)) :=
    mul_pos (rpow_pos_of_pos hx _) (exp_pos _)
  set d := (ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)) with hd
  have hHf : Hf ξ = Hf ξ / d * d := (div_mul_cancel₀ _ hden.ne').symm
  have hsg : 0 < C * Hf ξ := by
    rw [hHf, ← mul_assoc]; exact mul_pos h3 hden
  have hHf0 : Hf ξ ≠ 0 := fun h => by rw [h, mul_zero] at hsg; exact lt_irrefl _ hsg
  have hb1 : |Hf ξ| ≤ (|C| + 1) * d := by
    rw [hHf, abs_mul, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right h1.le hden.le
  refine ⟨hx, ?_, ?_, hsg⟩
  · calc |Hf ξ| ≤ (|C| + 1) * d := hb1
      _ ≤ (|C| + 1) * (ε + 1) * d := by
        have : 0 ≤ (|C| + 1) * d := by positivity
        nlinarith
  · have hxH : (ξ + δ) * Hf ξ ≠ 0 := mul_ne_zero hx.ne' hHf0
    have hH' : Hf' ξ = Hf' ξ / ((ξ + δ) * Hf ξ) * ((ξ + δ) * Hf ξ) :=
      (div_mul_cancel₀ _ hxH).symm
    rw [hH', abs_mul, abs_mul, abs_of_pos hx]
    calc |Hf' ξ / ((ξ + δ) * Hf ξ)| * ((ξ + δ) * |Hf ξ|) ≤ (ε + 1) * ((ξ + δ) * ((|C| + 1) * d)) :=
          mul_le_mul h2.le (mul_le_mul_of_nonneg_left hb1 hx.le) (by positivity) (by positivity)
      _ = (|C| + 1) * (ε + 1) * ((ξ + δ) * d) := by ring

/-- **The fast solution lies in `L²_ρ`.** -/
theorem fast_mem (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) : InL2 F ε Hf := by
  obtain ⟨B, C₀, hB, -, hb⟩ := fast_bound hF hε hf hfn hfo
  have hcont : ContinuousOn (fun ξ => rho F ε ξ * Hf ξ ^ 2) (Ici 0) :=
    (continuous_rho hF.cont).continuousOn.mul (hf.continuousOn.1.pow 2)
  refine integrable_of_isBigO_exp_neg one_pos hcont (IsBigO.of_bound (B ^ 2) ?_)
  filter_upwards [hb, decay hF hε ((μ - 1) * 2)] with ξ h1 h2
  obtain ⟨hx, hb1, -, -⟩ := h1
  have hsq : ((ξ + δ) ^ (μ - 1)) ^ 2 = (ξ + δ) ^ ((μ - 1) * 2) := by
    rw [Real.rpow_mul hx.le, Real.rpow_two]
  have hρ := rho_mul F ε ξ
  have hHf2 : Hf ξ ^ 2 ≤ (B * ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) ^ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hb1
    exact sq_le_sq' h₁ h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ rho F ε ξ * Hf ξ ^ 2 from mul_nonneg (exp_pos _).le (sq_nonneg
        _)),
    abs_of_pos (exp_pos _), neg_one_mul]
  calc rho F ε ξ * Hf ξ ^ 2
      ≤ rho F ε ξ * (B * ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) ^ 2 :=
        mul_le_mul_of_nonneg_left hHf2 (exp_pos _).le
    _ = B ^ 2 * ((ξ + δ) ^ ((μ - 1) * 2) * exp (-(ε * Phi F ξ))) := by
        rw [← hsq]
        linear_combination
          (B ^ 2 * ((ξ + δ) ^ (μ - 1)) ^ 2 * exp (-(ε * Phi F ξ))) * hρ
    _ ≤ B ^ 2 * exp (-ξ) := mul_le_mul_of_nonneg_left h2.2 (sq_nonneg B)

/-- **A solution with nonzero slow amplitude is not in `L²_ρ`.** -/
theorem slow_not_mem (hF : Drift F F' δ) (hε : 0 < ε) {μ ℓ : ℝ} {H : ℝ → ℝ}
    (hℓ : Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 ℓ)) (hℓ0 : ℓ ≠ 0) :
    ¬ InL2 F ε H := by
  intro hint
  have hint' : IntegrableOn (fun ξ => rho F ε ξ * H ξ ^ 2) (Ioi 0) := hint
  have hl2 : 0 < ℓ ^ 2 := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp (((hℓ.pow 2).eventually
    (Ioi_mem_nhds (half_lt_self hl2))).and ((decay hF hε (μ * 2)).and
      (eventually_ge_atTop (max 0 (1 - δ)))))
  set X₁ := max X 0 with hX₁
  have hb : ∀ ξ ∈ Ioi X₁, ℓ ^ 2 / 2 ≤ rho F ε ξ * H ξ ^ 2 := by
    intro ξ hξ
    have hξX : X ≤ ξ := le_trans (le_max_left _ _) (le_of_lt hξ)
    obtain ⟨h1, ⟨-, h2⟩, h3⟩ := hX ξ hξX
    have hξ0 : 0 ≤ ξ := le_trans (le_max_left _ _) h3
    have hx : 0 < ξ + δ := by linarith [le_max_right 0 (1 - δ)]
    have hsq : ((ξ + δ) ^ μ) ^ 2 = (ξ + δ) ^ (μ * 2) := by
      rw [Real.rpow_mul hx.le, Real.rpow_two]
    have hP : ((ξ + δ) ^ μ) ^ 2 * exp (-(ε * Phi F ξ)) ≤ 1 := by
      rw [hsq]; exact h2.trans (exp_le_one_iff.mpr (by linarith))
    have hρ : ((ξ + δ) ^ μ) ^ 2 ≤ rho F ε ξ := by
      have hρ' : rho F ε ξ = 1 / exp (-(ε * Phi F ξ)) := by
        rw [eq_div_iff (exp_pos _).ne']; exact rho_mul F ε ξ
      rw [hρ', le_div_iff₀ (exp_pos _)]; exact hP
    calc ℓ ^ 2 / 2 ≤ ((ξ + δ) ^ μ * H ξ) ^ 2 := (mem_Ioi.mp h1).le
      _ = ((ξ + δ) ^ μ) ^ 2 * H ξ ^ 2 := by ring
      _ ≤ rho F ε ξ * H ξ ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg _)
  have hc : IntegrableOn (fun _ : ℝ => ℓ ^ 2 / 2) (Ioi X₁) :=
    (hint'.mono_set (Ioi_subset_Ioi (le_max_right _ _))).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hb ξ hξ)
  rw [integrableOn_const_iff, Real.volume_Ioi] at hc
  rcases hc with h | h
  · rw [enorm_eq_zero] at h; linarith
  · exact lt_irrefl _ h

/-! ### Eigenvalues -/

/-- `φ` is a Dirichlet eigenfunction for the parameter `q = εμ`: a solution of the stationary
equation `φ'' + εFφ' + εμφ = 0` with `φ(0) = 0`, `φ'(0) ≠ 0` and `φ ∈ L²_ρ`. -/
def IsEigen (F : ℝ → ℝ) (ε μ : ℝ) (φ φ' : ℝ → ℝ) : Prop :=
  IsSol F ε μ φ φ' ∧ φ 0 = 0 ∧ φ' 0 ≠ 0 ∧ InL2 F ε φ

/-- An eigenfunction has zero slow amplitude. -/
lemma IsEigen.fast (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {φ φ' : ℝ → ℝ}
    (he : IsEigen F ε μ φ φ') : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ) := by
  obtain ⟨ℓ, hℓ, -⟩ := he.1.limit hF hε
  by_cases hℓ0 : ℓ = 0
  · rw [hℓ0] at hℓ; exact isLittleO_iff_tendsto.mpr hℓ
  · exact absurd he.2.2.2 (slow_not_mem hF hε hℓ hℓ0)

/-- **Proposition 4, eigenvalues.** `q = εμ` is a Dirichlet eigenvalue if and only if the fast
solution vanishes at the wall, `H_f(0) = 0`; every eigenfunction is a multiple of `H_f`, so the
eigenvalue is simple. -/
theorem prop4_eigen (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ((∃ φ φ', IsEigen F ε μ φ φ') ↔ Hf 0 = 0) ∧
    ∀ φ φ', IsEigen F ε μ φ φ' → ∃ c, ∀ t ∈ Ici (0 : ℝ), φ t = c * Hf t ∧ φ' t = c * Hf' t := by
  have hmult : ∀ φ φ', IsEigen F ε μ φ φ' →
      ∃ c, ∀ t ∈ Ici (0 : ℝ), φ t = c * Hf t ∧ φ' t = c * Hf' t :=
    fun φ φ' he => (fast_mode hF hε μ).2 Hf Hf' hf hfn hfo φ φ' he.1 (he.fast hF hε)
  refine ⟨⟨fun ⟨φ, φ', he⟩ => ?_, fun h0 => ⟨Hf, Hf', hf, h0, ?_, fast_mem hF hε hf hfn hfo⟩⟩,
    hmult⟩
  · obtain ⟨c, hc⟩ := hmult φ φ' he
    obtain ⟨h0, h1⟩ := hc 0 (mem_Ici.mpr le_rfl)
    have hc0 : c ≠ 0 := by rintro rfl; exact he.2.2.1 (by rw [h1, zero_mul])
    have : c * Hf 0 = 0 := by rw [← h0, he.2.1]
    exact (mul_eq_zero.mp this).resolve_left hc0
  · rcases hfn with h | h
    · exact absurd h0 h
    · exact h

/-! ### Comparison with a ground state -/

/-- `W = ρ (φ' K - φ K')`. -/
noncomputable def W (F : ℝ → ℝ) (ε : ℝ) (φ φ' K K' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  rho F ε ξ * (φ' ξ * K ξ - φ ξ * K' ξ)

section Comparison

variable {μ₁ μ : ℝ} {φ φ' K K' : ℝ → ℝ}

/-- The identity `(ρ(φ₁'H - φ₁H'))' = (q - q₁) ρ φ₁ H`. -/
lemma hasDerivAt_W (hFc : ContinuousOn F (Ici 0)) (hφ : IsSol F ε μ₁ φ φ')
    (hK : IsSol F ε μ K K') {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (W F ε φ φ' K K') (ε * (μ - μ₁) * (rho F ε ξ * φ ξ * K ξ)) ξ := by
  obtain ⟨h1, h2⟩ := hφ.hasDerivAt hξ
  obtain ⟨h3, h4⟩ := hK.hasDerivAt hξ
  refine ((hasDerivAt_rho hFc hξ.le).fun_mul ((h2.fun_mul h3).fun_sub
    (h1.fun_mul h4))).congr_deriv ?_
  ring

lemma W_continuousOn (hFc : ContinuousOn F (Ici 0)) (hφ : IsSol F ε μ₁ φ φ')
    (hK : IsSol F ε μ K K') : ContinuousOn (W F ε φ φ' K K') (Ici 0) :=
  (continuous_rho hFc).continuousOn.mul ((hφ.continuousOn.2.mul hK.continuousOn.1).sub
    (hφ.continuousOn.1.mul hK.continuousOn.2))

/-- For two nontrivial fast solutions, `W → 0` and `ρ φ K` is integrable. -/
lemma W_tendsto (hF : Drift F F' δ) (hε : 0 < ε)
    (hφ : IsSol F ε μ₁ φ φ') (hφn : φ 0 ≠ 0 ∨ φ' 0 ≠ 0)
    (hφo : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ₁))
    (hK : IsSol F ε μ K K') (hKn : K 0 ≠ 0 ∨ K' 0 ≠ 0)
    (hKo : K =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    Tendsto (W F ε φ φ' K K') atTop (𝓝 0) ∧
      IntegrableOn (fun ξ => rho F ε ξ * φ ξ * K ξ) (Ioi 0) := by
  obtain ⟨B₁, C₁, hB₁, -, hb₁⟩ := fast_bound hF hε hφ hφn hφo
  obtain ⟨B₂, C₂, hB₂, -, hb₂⟩ := fast_bound hF hε hK hKn hKo
  have hdec1 := decay hF hε ((μ₁ - 1) + (μ - 1) + 1)
  have hdec0 := decay hF hε ((μ₁ - 1) + (μ - 1))
  refine ⟨?_, ?_⟩
  · refine squeeze_zero_norm' ?_ ((tendsto_exp_neg_atTop_nhds_zero).const_mul (2 * B₁ * B₂) |>.trans
      (by rw [mul_zero]))
    filter_upwards [hb₁, hb₂, hdec1] with ξ h1 h2 h3
    obtain ⟨hx, hφb, hφ'b, -⟩ := h1
    obtain ⟨-, hKb, hK'b, -⟩ := h2
    set g := exp (-(ε * Phi F ξ)) with hg
    set a := (ξ + δ) ^ (μ₁ - 1) with ha
    set b := (ξ + δ) ^ (μ - 1) with hb
    have hρ : rho F ε ξ * g = 1 := rho_mul F ε ξ
    have hρpos : 0 < rho F ε ξ := exp_pos _
    have hapos : 0 < a := rpow_pos_of_pos hx _
    have hbpos : 0 < b := rpow_pos_of_pos hx _
    have hgpos : 0 < g := exp_pos _
    have hpow : (ξ + δ) ^ ((μ₁ - 1) + (μ - 1) + 1) = a * b * (ξ + δ) := by
      rw [Real.rpow_add_one hx.ne', Real.rpow_add hx]
    rw [hpow] at h3
    rw [Real.norm_eq_abs]
    calc |W F ε φ φ' K K' ξ| = rho F ε ξ * |φ' ξ * K ξ - φ ξ * K' ξ| := by
          rw [W, abs_mul, abs_of_pos hρpos]
      _ ≤ rho F ε ξ * (|φ' ξ| * |K ξ| + |φ ξ| * |K' ξ|) := by
          refine mul_le_mul_of_nonneg_left ?_ hρpos.le
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ rho F ε ξ * ((B₁ * ((ξ + δ) * (a * g))) * (B₂ * (b * g)) +
            (B₁ * (a * g)) * (B₂ * ((ξ + δ) * (b * g)))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hρpos.le
          · exact mul_le_mul hφ'b hKb (abs_nonneg _) (by positivity)
          · exact mul_le_mul hφb hK'b (abs_nonneg _) (by positivity)
      _ = 2 * B₁ * B₂ * (a * b * (ξ + δ) * g) := by
          linear_combination (2 * B₁ * B₂ * a * b * (ξ + δ) * g) * hρ
      _ ≤ 2 * B₁ * B₂ * exp (-ξ) := mul_le_mul_of_nonneg_left h3.2 (by positivity)
  · have hcont : ContinuousOn (fun ξ => rho F ε ξ * φ ξ * K ξ) (Ici 0) :=
      ((continuous_rho hF.cont).continuousOn.mul hφ.continuousOn.1).mul hK.continuousOn.1
    refine integrable_of_isBigO_exp_neg one_pos hcont (IsBigO.of_bound (B₁ * B₂) ?_)
    filter_upwards [hb₁, hb₂, hdec0] with ξ h1 h2 h3
    obtain ⟨hx, hφb, -, -⟩ := h1
    obtain ⟨-, hKb, -, -⟩ := h2
    have hρ := rho_mul F ε ξ
    have hρpos : 0 < rho F ε ξ := exp_pos _
    have hpow : (ξ + δ) ^ ((μ₁ - 1) + (μ - 1)) = (ξ + δ) ^ (μ₁ - 1) * (ξ + δ) ^ (μ - 1) :=
      Real.rpow_add hx _ _
    rw [hpow] at h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), neg_one_mul, abs_mul,
      abs_mul, abs_of_pos hρpos]
    calc rho F ε ξ * |φ ξ| * |K ξ|
        ≤ rho F ε ξ * (B₁ * ((ξ + δ) ^ (μ₁ - 1) * exp (-(ε * Phi F ξ)))) *
          (B₂ * ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφb hρpos.le) hKb (abs_nonneg _)
            (by positivity)
      _ = B₁ * B₂ * ((ξ + δ) ^ (μ₁ - 1) * (ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ))) := by
          linear_combination (B₁ * B₂ * (ξ + δ) ^ (μ₁ - 1) * (ξ + δ) ^ (μ - 1) *
            exp (-(ε * Phi F ξ))) * hρ
      _ ≤ B₁ * B₂ * exp (-ξ) := mul_le_mul_of_nonneg_left h3.2 (by positivity)

/-- A function vanishing at `x` and nonnegative to its right has nonnegative right derivative. -/
lemma deriv_nonneg_of_zero {f : ℝ → ℝ} {f' x : ℝ} (hd : HasDerivWithinAt f f' (Ioi x) x)
    (h0 : f x = 0) (hpos : ∀ t, x < t → 0 ≤ f t) : 0 ≤ f' := by
  have h : Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hd
  refine ge_of_tendsto h (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (hpos t ht) (by linarith [mem_Ioi.mp ht])

/-- **Sturm comparison, `q < q₁`.** A solution with `W → 0` that is eventually positive is
positive on `[0, ∞)`. -/
lemma pos_of_lt (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) (hμ : μ < μ₁)
    (hφ : IsSol F ε μ₁ φ φ') (hφ0 : φ 0 = 0) (hφpos : ∀ ξ, 0 < ξ → 0 < φ ξ)
    (hK : IsSol F ε μ K K') (hW : Tendsto (W F ε φ φ' K K') atTop (𝓝 0))
    (hev : ∃ X, ∀ ξ, X ≤ ξ → 0 < K ξ) : ∀ ξ ∈ Ici (0 : ℝ), 0 < K ξ := by
  obtain ⟨X, hX⟩ := hev
  have hKc := hK.continuousOn.1
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, hKa⟩ := hcon
  set Z := Ici (0 : ℝ) ∩ K ⁻¹' {0} with hZ
  have hZc : IsClosed Z := hKc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hZne : Z.Nonempty := by
    have hb : 0 < K (max a X) := hX _ (le_max_right _ _)
    have hsub : Icc a (max a X) ⊆ Ici 0 := fun t ht => le_trans (mem_Ici.mp ha) ht.1
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (le_max_left a X) (hKc.mono hsub) ⟨hKa, hb.le⟩
    exact ⟨c, hsub hc, hc0⟩
  have hZb : BddAbove Z := ⟨X, fun t ht => by
    by_contra h; push Not at h; exact (hX t h.le).ne' ht.2⟩
  set s := sSup Z with hsdef
  have hs : s ∈ Z := hZc.csSup_mem hZne hZb
  have hs0 : 0 ≤ s := hs.1
  have hKs : K s = 0 := hs.2
  have hpos : ∀ t, s < t → 0 < K t := by
    intro t ht
    by_contra h
    push Not at h
    have hb : 0 < K (max t X) := hX _ (le_max_right _ _)
    have hsub : Icc t (max t X) ⊆ Ici 0 := fun u hu => le_trans (by linarith) hu.1
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (le_max_left t X) (hKc.mono hsub) ⟨h, hb.le⟩
    have : c ≤ s := le_csSup hZb ⟨hsub hc, hc0⟩
    linarith [hc.1]
  have hanti : StrictAntiOn (W F ε φ φ' K K') (Ici s) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici s)
      ((W_continuousOn hFc hφ hK).mono (Ici_subset_Ici.mpr hs0)) ?_
    rw [interior_Ici]
    intro t ht
    have ht' : s < t := ht
    rw [(hasDerivAt_W hFc hφ hK (by linarith)).deriv]
    have h1 : 0 < rho F ε t * φ t * K t :=
      mul_pos (mul_pos (exp_pos _) (hφpos t (by linarith))) (hpos t ht')
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε (by linarith)) h1
  have hW1 : 0 ≤ W F ε φ φ' K K' (s + 1) :=
    le_of_tendsto hW (eventually_atTop.mpr ⟨s + 1, fun t ht =>
      hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) ht⟩)
  have hlt := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith : s < s + 1)
  have hWs : W F ε φ φ' K K' s ≤ 0 := by
    simp only [W, hKs, mul_zero, zero_sub]
    rcases hs0.eq_or_lt with h | h
    · rw [← h, hφ0]; simp
    · have hd := ((hK.hasDerivAt h).1).hasDerivWithinAt (s := Ioi s)
      have hK's := deriv_nonneg_of_zero hd hKs fun t ht => (hpos t ht).le
      have := mul_nonneg (mul_nonneg (exp_pos (ε * Phi F s)).le (hφpos s h).le) hK's
      simp only [rho]
      nlinarith
  linarith

/-- **Sturm comparison, `q > q₁`.** A solution with `K(0) > 0` and `W → 0` takes a negative
value on `(0, ∞)`. -/
lemma neg_of_gt (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) (hμ : μ₁ < μ)
    (hφ : IsSol F ε μ₁ φ φ') (hφ0 : φ 0 = 0) (hφpos : ∀ ξ, 0 < ξ → 0 < φ ξ) (hφ1 : 0 < φ' 0)
    (hK : IsSol F ε μ K K') (hK0 : 0 < K 0) (hW : Tendsto (W F ε φ φ' K K') atTop (𝓝 0)) :
    ∃ ξ, 0 < ξ ∧ K ξ < 0 := by
  by_contra hcon
  push Not at hcon
  have hmono : MonotoneOn (W F ε φ φ' K K') (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (W_continuousOn hFc hφ hK) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (hasDerivAt_W hFc hφ hK ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hasDerivAt_W hFc hφ hK ht).deriv]
      exact mul_nonneg (mul_nonneg hε.le (by linarith))
        (mul_nonneg (mul_nonneg (exp_pos _).le (hφpos t ht).le) (hcon t ht))
  have h0 : W F ε φ φ' K K' 0 ≤ 0 :=
    ge_of_tendsto hW (eventually_atTop.mpr ⟨0, fun t ht =>
      hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩)
  have : 0 < W F ε φ φ' K K' 0 := by
    simp only [W, hφ0, zero_mul, sub_zero]
    exact mul_pos (exp_pos _) (mul_pos hφ1 hK0)
  linarith

/-- The inner product `⟨K, φ⟩_ρ = φ'(0) K(0)/(q₁ - q)`. -/
lemma inner_eq (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) (hμ : μ ≠ μ₁)
    (hφ : IsSol F ε μ₁ φ φ') (hφ0 : φ 0 = 0) (hK : IsSol F ε μ K K')
    (hW : Tendsto (W F ε φ φ' K K') atTop (𝓝 0))
    (hint : IntegrableOn (fun ξ => rho F ε ξ * φ ξ * K ξ) (Ioi 0)) :
    ∫ ξ in Ioi 0, rho F ε ξ * φ ξ * K ξ = φ' 0 * K 0 / (ε * (μ₁ - μ)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((W_continuousOn hFc hφ hK) 0 (mem_Ici.mpr le_rfl))
    (fun x hx => hasDerivAt_W hFc hφ hK hx) (hint.const_mul (ε * (μ - μ₁))) hW
  rw [integral_const_mul] at h
  have hW0 : W F ε φ φ' K K' 0 = φ' 0 * K 0 := by simp [W, rho, hφ0, Phi]
  rw [hW0] at h
  have hne : ε * (μ₁ - μ) ≠ 0 := mul_ne_zero hε.ne' (sub_ne_zero.mpr (Ne.symm hμ))
  rw [eq_div_iff hne]
  linear_combination -h

end Comparison

/-- A positive ground state: a fast solution for `μ₁` vanishing at the wall and positive on
`(0, ∞)`. -/
structure GroundState (F : ℝ → ℝ) (ε δ μ₁ : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  sol : IsSol F ε μ₁ φ φ'
  zero : φ 0 = 0
  pos : ∀ ξ, 0 < ξ → 0 < φ ξ
  fast : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ₁)

lemma GroundState.deriv_pos (hFc : ContinuousOn F (Ici 0)) {μ₁ : ℝ} {φ φ' : ℝ → ℝ}
    (hg : GroundState F ε δ μ₁ φ φ') : 0 < φ' 0 := by
  have h0 : 0 ≤ φ' 0 := deriv_nonneg_of_zero ((hg.sol 0 (mem_Ici.mpr le_rfl)).1.mono
    Ioi_subset_Ici_self) hg.zero fun t ht => (hg.pos t ht).le
  refine lt_of_le_of_ne h0 fun h => ?_
  have z := hg.sol.eq_zero hFc hg.zero h.symm
  exact (hg.pos 1 one_pos).ne' (z 1 (mem_Ici.mpr zero_le_one)).1

/-- The sign of a nontrivial fast solution for large `ξ`. -/
lemma fast_sign (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {K K' : ℝ → ℝ}
    (hK : IsSol F ε μ K K') (hKn : K 0 ≠ 0 ∨ K' 0 ≠ 0)
    (hKo : K =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    (∃ X, ∀ ξ, X ≤ ξ → 0 < K ξ) ∨ (∃ X, ∀ ξ, X ≤ ξ → K ξ < 0) := by
  obtain ⟨B, C, -, hC, hb⟩ := fast_bound hF hε hK hKn hKo
  obtain ⟨X, hX⟩ := eventually_atTop.mp hb
  rcases hC.lt_or_gt with h | h
  · exact Or.inr ⟨X, fun ξ hξ => by
      have := (hX ξ hξ).2.2.2
      by_contra h'; push Not at h'; nlinarith⟩
  · exact Or.inl ⟨X, fun ξ hξ => by
      have := (hX ξ hξ).2.2.2
      by_contra h'; push Not at h'; nlinarith⟩

/-- For `q < q₁`, a nontrivial fast solution has no zero on `[0, ∞)`. -/
lemma no_zero_of_lt (hF : Drift F F' δ) (hε : 0 < ε) {μ₁ μ : ℝ} {φ φ' K K' : ℝ → ℝ}
    (hg : GroundState F ε δ μ₁ φ φ') (hμ : μ < μ₁) (hK : IsSol F ε μ K K')
    (hKn : K 0 ≠ 0 ∨ K' 0 ≠ 0) (hKo : K =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    (∀ ξ ∈ Ici (0 : ℝ), 0 < K ξ) ∨ (∀ ξ ∈ Ici (0 : ℝ), K ξ < 0) := by
  have hφn : φ 0 ≠ 0 ∨ φ' 0 ≠ 0 := Or.inr (hg.deriv_pos hF.cont).ne'
  rcases fast_sign hF hε hK hKn hKo with hp | hn
  · exact Or.inl (pos_of_lt hF.cont hε hμ hg.sol hg.zero hg.pos hK
      (W_tendsto hF hε hg.sol hφn hg.fast hK hKn hKo).1 hp)
  · right
    have hK' := hK.smul (-1)
    have hK'n : -1 * K 0 ≠ 0 ∨ -1 * K' 0 ≠ 0 := by
      rcases hKn with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    have hK'o : (fun t => -1 * K t) =o[atTop] fun ξ => (ξ + δ) ^ (-μ) := by
      simpa using hKo.neg_left
    have h := pos_of_lt hF.cont hε hμ hg.sol hg.zero hg.pos hK'
      (W_tendsto hF hε hg.sol hφn hg.fast hK' hK'n hK'o).1
      (by obtain ⟨X, hX⟩ := hn; exact ⟨X, fun ξ hξ => by have := hX ξ hξ; linarith⟩)
    exact fun ξ hξ => by have := h ξ hξ; linarith

/-- **Proposition 4 (stationary part) with a ground state.** Suppose `q₁ = εμ₁` has a positive
eigenfunction `φ₁` (`GroundState`). Then:
1. `φ₁` is an eigenfunction, and no `q < q₁` is an eigenvalue: `q₁` is the lowest eigenvalue;
2. for `q < q₁` the selected problem has a solution, and it is positive on `[0, ∞)`
   (Proposition 4(2));
3. for `q > q₁` every selected solution takes negative values (Proposition 4(3));
4. for `q ≠ q₁`, `⟨H_sel, φ₁⟩_ρ = ∫₀^∞ ρ φ₁ H_sel = φ₁'(0)/(q₁ - q)`. -/
theorem prop4_ground (hF : Drift F F' δ) (hε : 0 < ε) {μ₁ : ℝ} {φ φ' : ℝ → ℝ}
    (hg : GroundState F ε δ μ₁ φ φ') :
    IsEigen F ε μ₁ φ φ' ∧
    (∀ μ, μ < μ₁ → ¬ ∃ ψ ψ', IsEigen F ε μ ψ ψ') ∧
    (∀ μ, μ < μ₁ → ∃ H H' : ℝ → ℝ, IsSol F ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ∧ ∀ ξ ∈ Ici (0 : ℝ), 0 < H ξ) ∧
    (∀ μ, μ₁ < μ → ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) → ∃ ξ, 0 < ξ ∧ H ξ < 0) ∧
    (∀ μ, μ ≠ μ₁ → ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∫ ξ in Ioi 0, rho F ε ξ * φ ξ * H ξ = φ' 0 / (ε * (μ₁ - μ))) := by
  have hφ1 := hg.deriv_pos hF.cont
  have hφn : φ 0 ≠ 0 ∨ φ' 0 ≠ 0 := Or.inr hφ1.ne'
  have hsel1 : ∀ μ, ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 → H 0 ≠ 0 ∨ H' 0 ≠ 0 :=
    fun μ H H' _ h => Or.inl (by rw [h]; exact one_ne_zero)
  refine ⟨⟨hg.sol, hg.zero, hφ1.ne', fast_mem hF hε hg.sol hφn hg.fast⟩, ?_, ?_, ?_, ?_⟩
  · rintro μ hμ ⟨ψ, ψ', he⟩
    have hψn : ψ 0 ≠ 0 ∨ ψ' 0 ≠ 0 := Or.inr he.2.2.1
    rcases no_zero_of_lt hF hε hg hμ he.1 hψn (he.fast hF hε) with h | h
    · exact (h 0 (mem_Ici.mpr le_rfl)).ne' he.2.1
    · exact (h 0 (mem_Ici.mpr le_rfl)).ne he.2.1
  · intro μ hμ
    obtain ⟨⟨Hf, Hf', hf, hfn, hfo⟩, -⟩ := fast_mode hF hε μ
    have hf0 : Hf 0 ≠ 0 := by
      rcases no_zero_of_lt hF hε hg hμ hf hfn hfo with h | h
      · exact (h 0 (mem_Ici.mpr le_rfl)).ne'
      · exact (h 0 (mem_Ici.mpr le_rfl)).ne
    obtain ⟨H, H', hH, hH0, hHo⟩ := (prop3_selected hF hε hf hfn hfo).1.mpr hf0
    refine ⟨H, H', hH, hH0, hHo, ?_⟩
    rcases no_zero_of_lt hF hε hg hμ hH (hsel1 μ H H' hH hH0) hHo with h | h
    · exact h
    · have := h 0 (mem_Ici.mpr le_rfl); rw [hH0] at this; linarith
  · intro μ hμ H H' hH hH0 hHo
    exact neg_of_gt hF.cont hε hμ hg.sol hg.zero hg.pos hφ1 hH (by rw [hH0]; exact one_pos)
      (W_tendsto hF hε hg.sol hφn hg.fast hH (hsel1 μ H H' hH hH0) hHo).1
  · intro μ hμ H H' hH hH0 hHo
    obtain ⟨hW, hint⟩ := W_tendsto hF hε hg.sol hφn hg.fast hH (hsel1 μ H H' hH hH0) hHo
    rw [inner_eq hF.cont hε hμ hg.sol hg.zero hH hW hint, hH0, mul_one]

/-- **Proposition 4 and Proposition 5(2) for `F = ξ`.** The Dirichlet eigenvalues are exactly
`q_k = 2kε`, `k ≥ 1` (i.e. `μ ∈ {2, 4, 6, …}`); `ξ e^{-εξ²/2}` is a positive ground state with
`q₁ = 2ε`; and for every `μ > 2` every selected solution changes sign. -/
theorem prop4_S0 {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ) :
    ((∃ φ φ', IsEigen (fun ξ => ξ + 0) ε μ φ φ') ↔ ∃ k : ℕ, μ = 2 * (k + 1)) ∧
    GroundState (fun ξ => ξ + 0) ε 0 2 (fun ξ => ξ * exp (-(ε / 2 * ξ ^ 2)))
      (fun ξ => (1 - ε * ξ ^ 2) * exp (-(ε / 2 * ξ ^ 2))) ∧
    (2 < μ → ∀ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε μ H H' → H 0 = 1 →
      (H =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) → ∃ ξ, 0 < ξ ∧ H ξ < 0) := by
  have hF := Nanofluid.Shifted.drift_linear 0
  obtain ⟨hf2, hfo2⟩ := Nanofluid.Critical.fast_two hε
  have hg : GroundState (fun ξ => ξ + 0) ε 0 2 (fun ξ => ξ * exp (-(ε / 2 * ξ ^ 2)))
      (fun ξ => (1 - ε * ξ ^ 2) * exp (-(ε / 2 * ξ ^ 2))) :=
    ⟨hf2, by simp, fun ξ hξ => mul_pos hξ (exp_pos _), hfo2⟩
  refine ⟨?_, hg, fun h2 => (prop4_ground hF hε hg).2.2.2.1 μ h2⟩
  obtain ⟨⟨Hf, Hf', hf, hfn, hfo⟩, -⟩ := fast_mode hF hε μ
  have hsel := (prop3_selected hF hε hf hfn hfo).1
  have h5 := (Nanofluid.HermiteAll.prop5_S0_all (c := ε) (D := 1) hε one_pos hμ).1
  simp only [div_one] at h5
  rw [(prop4_eigen hF hε hf hfn hfo).1]
  constructor
  · intro h0
    by_contra hk
    push Not at hk
    exact (hsel.mp (h5.mpr hk)) h0
  · rintro ⟨k, hk⟩
    by_contra h0
    exact h5.mp (hsel.mpr h0) k hk

end Nanofluid.Spectral
