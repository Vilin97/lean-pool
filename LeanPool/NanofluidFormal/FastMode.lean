/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.SelectedGeneral
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
The fast mode of the flat source equation `H'' + εFH' + εμH = 0` for a general drift
(paper, Prop. 2(a)): every nontrivial solution with `H = o((ξ+δ)^{-μ})` satisfies
  `H_f = C x^{μ-1} e^{-εΦ(ξ)} (1 + o(1))`,  `H_f' = -ε x H_f (1 + o(1))`,
with `x = ξ + δ`, `Φ(ξ) = ∫₀^ξ F` and `C ≠ 0` (`fast_asymptotics`). If moreover
`r = F - ξ - δ` is integrable (as under the paper's hypothesis `|r| ≤ Ke^{-cξ}`), then
`H_f = C' x^{μ-1} e^{-εx²/2} (1 + o(1))` (`fast_asymptotics_gauss`), which is the paper's form.

Proof: reduction of order. With the slow solution `H_s` (`SelectedGeneral.exists_slow_mode`),
`W = e^{-εΦ}` and `g = W/H_s²`, the function `G = H_s ∫_ξ^∞ g` solves the equation and is fast. The
tail `∫_ξ^∞ g` is `∼ g/c` with `c = -g'/g = εF + 2H_s'/H_s ∼ εx` (`laplace_tail`, proved with
monotone comparison functions, without l'Hôpital). Every fast solution is a multiple of `G`
(`SelectedGeneral.fast_mode`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory

namespace Nanofluid.FastMode

open Nanofluid.Asymptotic Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.GlobalODE

/-- **Laplace-type tail asymptotics.** If `g > 0` and `g' = -cg` with `c ≥ 1` on `[X, ∞)` and
`c'/c² → 0`, then there is `I` with `I' = -g` on `[X, ∞)` and `I → 0` (so `I(x) = ∫_x^∞ g`), and
`g/(cI) → 1`. -/
lemma laplace_tail {g c c' : ℝ → ℝ} {X : ℝ}
    (hg : ∀ x ∈ Ici X, HasDerivAt g (-(c x * g x)) x) (hgpos : ∀ x ∈ Ici X, 0 < g x)
    (hc : ∀ x ∈ Ici X, HasDerivAt c (c' x) x) (hc1 : ∀ x ∈ Ici X, 1 ≤ c x)
    (hcc : Tendsto (fun x => c' x / c x ^ 2) atTop (𝓝 0)) :
    ∃ I : ℝ → ℝ, (∀ x ∈ Ici X, HasDerivAt I (-g x) x) ∧ Tendsto I atTop (𝓝 0) ∧
      Tendsto (fun x => g x / (c x * I x)) atTop (𝓝 1) := by
  have hIoi : ∀ x ∈ Ioi X, x ∈ Ici X := fun x hx => mem_Ici.mpr (mem_Ioi.mp hx).le
  -- `g(x) ≤ g(X) e^{-(x - X)}`
  have hgdec : ∀ x ∈ Ici X, g x ≤ g X * exp (-(x - X)) := by
    have hmono : MonotoneOn (fun x => -(g x * exp x)) (Ici X) :=
      monotoneOn_Ici_of_hasDerivAt (g' := fun x => -(-(c x * g x) * exp x + g x * exp x))
        (fun x hx => ((hg x hx).fun_mul (hasDerivAt_exp x)).fun_neg.continuousAt.continuousWithinAt)
        (fun x hx => ((hg x (hIoi x hx)).fun_mul (hasDerivAt_exp x)).fun_neg)
        (fun x hx => by
          have := hc1 x (hIoi x hx); have := hgpos x (hIoi x hx); have := exp_pos x
          nlinarith [mul_pos (hgpos x (hIoi x hx)) (exp_pos x)])
    intro x hx
    have h := hmono (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
    have e : exp (-(x - X)) = exp X / exp x := by rw [← exp_sub]; ring_nf
    rw [e, mul_div_assoc', le_div_iff₀ (exp_pos x)]
    linarith
  have hgc : ContinuousOn g (Ici X) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  set ge : ℝ → ℝ := fun x => g (max x X) with hge
  have hgec : Continuous ge :=
    hgc.comp_continuous (continuous_id.max continuous_const) fun x => mem_Ici.mpr (le_max_right _ _)
  set w : ℝ → ℝ := fun x => ∫ t in X..x, ge t with hw
  have hwd : ∀ x ∈ Ici X, HasDerivAt w (g x) x := fun x hx => by
    have h := (hgec.integral_hasStrictDerivAt X x).hasDerivAt
    simpa [hge, max_eq_left (mem_Ici.mp hx)] using h
  set Φ : ℝ → ℝ := fun x => -(g X * exp (-(x - X))) with hΦ
  have hΦd : ∀ x ∈ Ici X, HasDerivAt Φ (g X * exp (-(x - X))) x := fun x _ => by
    have h := ((((hasDerivAt_id x).sub_const X).fun_neg.exp).const_mul (g X)).fun_neg
    refine h.congr_deriv ?_
    simp
  have hexpX : Tendsto (fun x : ℝ => exp (-(x - X))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-X) tendsto_id)
  have hΦlim : Tendsto Φ atTop (𝓝 0) := by
    simpa [hΦ] using (hexpX.const_mul (g X)).neg
  obtain ⟨L, hL, -⟩ := tendsto_of_abs_deriv_le hwd hΦd
    (fun x hx => by rw [abs_of_pos (hgpos x hx)]; exact hgdec x hx) hΦlim
  set I : ℝ → ℝ := fun x => L - w x with hI
  have hId : ∀ x ∈ Ici X, HasDerivAt I (-g x) x := fun x hx => by
    exact ((hasDerivAt_const x L).fun_sub (hwd x hx)).congr_deriv (by ring)
  have hIlim : Tendsto I atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := L)).sub hL
    rwa [sub_self] at this
  refine ⟨I, hId, hIlim, ?_⟩
  -- `g/c → 0`
  have hgc0 : Tendsto (fun x => g x / c x) atTop (𝓝 0) := by
    have h1 := hexpX.const_mul (g X)
    rw [mul_zero] at h1
    refine squeeze_zero' (eventually_atTop.mpr ⟨X, fun x hx => ?_⟩)
      (eventually_atTop.mpr ⟨X, fun x hx => ?_⟩) h1
    · exact (div_pos (hgpos x hx) (by linarith [hc1 x hx])).le
    · have hcx := hc1 x hx
      calc g x / c x ≤ g x := div_le_self (hgpos x hx).le hcx
        _ ≤ _ := hgdec x hx
  -- two-sided bounds `(1 - η) I ≤ g/c ≤ (1 + η) I`
  have hbound : ∀ η > 0, ∀ᶠ x in atTop, 1 - η ≤ g x / (c x * I x) ∧ g x / (c x * I x) ≤ 1 + η := by
    intro η hη
    have hev : ∀ᶠ x in atTop, |c' x / c x ^ 2| ≤ η := by
      have := hcc.abs; rw [abs_zero] at this
      exact (this.eventually (Iic_mem_nhds hη))
    obtain ⟨Xη, hXη⟩ := eventually_atTop.mp hev
    set Y := max Xη X with hY
    have hYX : Ici Y ⊆ Ici X := Ici_subset_Ici.mpr (le_max_right _ _)
    have hYη : ∀ x ∈ Ici Y, |c' x / c x ^ 2| ≤ η :=
      fun x hx => hXη x (le_trans (le_max_left _ _) hx)
    have hcne : ∀ x ∈ Ici X, c x ≠ 0 := fun x hx => by linarith [hc1 x hx]
    have hgcd : ∀ x ∈ Ici X, HasDerivAt (fun x => g x / c x)
        ((-(c x * g x) * c x - g x * c' x) / c x ^ 2) x := fun x hx =>
      (hg x hx).div (hc x hx) (hcne x hx)
    have hkey : ∀ x ∈ Ici X, (-(c x * g x) * c x - g x * c' x) / c x ^ 2 =
        -g x - g x * (c' x / c x ^ 2) := fun x hx => by
      have := hcne x hx; field_simp
    have hYIoi : ∀ x ∈ Ioi Y, x ∈ Ici Y := fun x hx => mem_Ici.mpr (mem_Ioi.mp hx).le
    -- `φ₊ = (1+η) I - g/c` is nonincreasing, `φ₋ = (1-η) I - g/c` nondecreasing
    have hplus : MonotoneOn (fun x => -((1 + η) * I x - g x / c x)) (Ici Y) := by
      refine monotoneOn_Ici_of_hasDerivAt
        (g' := fun x => -((1 + η) * -g x - (-(c x * g x) * c x - g x * c' x) / c x ^ 2))
        (fun x hx => (((hId x (hYX hx)).const_mul (1 + η)).fun_sub
          (hgcd x (hYX hx))).fun_neg.continuousAt.continuousWithinAt)
        (fun x hx => (((hId x (hYX (hYIoi x hx))).const_mul (1 + η)).fun_sub
          (hgcd x (hYX (hYIoi x hx)))).fun_neg)
        (fun x hx => ?_)
      have hx' := hYX (hYIoi x hx)
      rw [hkey x hx']
      have h1 := le_abs_self (c' x / c x ^ 2) |>.trans (hYη x (hYIoi x hx))
      have := hgpos x hx'
      nlinarith
    have hminus : MonotoneOn (fun x => (1 - η) * I x - g x / c x) (Ici Y) := by
      refine monotoneOn_Ici_of_hasDerivAt
        (g' := fun x => (1 - η) * -g x - (-(c x * g x) * c x - g x * c' x) / c x ^ 2)
        (fun x hx => (((hId x (hYX hx)).const_mul (1 - η)).fun_sub
          (hgcd x (hYX hx))).continuousAt.continuousWithinAt)
        (fun x hx => ((hId x (hYX (hYIoi x hx))).const_mul (1 - η)).fun_sub
          (hgcd x (hYX (hYIoi x hx))))
        (fun x hx => ?_)
      have hx' := hYX (hYIoi x hx)
      rw [hkey x hx']
      have h1 := neg_abs_le (c' x / c x ^ 2) |>.trans' (by linarith [hYη x (hYIoi x hx)] :
        -η ≤ -|c' x / c x ^ 2|)
      have := hgpos x hx'
      nlinarith
    have hφ : Tendsto (fun x => (1 + η) * I x - g x / c x) atTop (𝓝 0) := by
      simpa using (hIlim.const_mul (1 + η)).sub hgc0
    have hψ : Tendsto (fun x => (1 - η) * I x - g x / c x) atTop (𝓝 0) := by
      simpa using (hIlim.const_mul (1 - η)).sub hgc0
    refine eventually_atTop.mpr ⟨Y, fun x hx => ?_⟩
    have hxY : x ∈ Ici Y := hx
    have hxX := hYX hxY
    have hp : 0 ≤ (1 + η) * I x - g x / c x := by
      have := ge_of_tendsto hφ.neg (eventually_atTop.mpr ⟨x, fun y hy =>
        hplus hxY (mem_Ici.mpr (le_trans hx hy)) hy⟩)
      simp only [neg_zero] at this; linarith
    have hm : (1 - η) * I x - g x / c x ≤ 0 :=
      ge_of_tendsto hψ (eventually_atTop.mpr ⟨x, fun y hy =>
        hminus hxY (mem_Ici.mpr (le_trans hx hy)) hy⟩)
    have hgcx : 0 < g x / c x := div_pos (hgpos x hxX) (by linarith [hc1 x hxX])
    have hIx : 0 < I x := by
      by_contra h; push Not at h; nlinarith
    rw [← div_div]
    constructor
    · rw [le_div_iff₀ hIx]; linarith
    · rw [div_le_iff₀ hIx]; linarith
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hbound ((1 - a) / 2) (by linarith)] with x hx
    linarith [hx.1]
  · filter_upwards [hbound ((b - 1) / 2) (by linarith)] with x hx
    linarith [hx.2]

variable {F F' : ℝ → ℝ} {δ ε μ : ℝ}

/-- `Φ(ξ) = ∫₀^ξ F`, written with the continuous extension `t ↦ F(max t 0)`. -/
noncomputable def Phi (F : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ t in (0 : ℝ)..ξ, F (max t 0)

lemma continuous_ext (hFc : ContinuousOn F (Ici 0)) : Continuous fun t => F (max t 0) :=
  hFc.comp_continuous (continuous_id.max continuous_const) fun _ => mem_Ici.mpr (le_max_right _ _)

lemma hasDerivAt_Phi (hFc : ContinuousOn F (Ici 0)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (Phi F) (F ξ) ξ := by
  have h := ((continuous_ext hFc).integral_hasStrictDerivAt 0 ξ).hasDerivAt
  rw [max_eq_left hξ] at h
  exact h

lemma Phi_eq {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Phi F ξ = ∫ t in (0 : ℝ)..ξ, F t := by
  unfold Phi
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hξ] at ht
  simp [max_eq_left ht.1]

/-- A solution with prescribed data at any point `X ≥ 0` (basis at `0` and Abel's identity). -/
lemma exists_sol_at (hFc : ContinuousOn F (Ici 0)) {X : ℝ} (hX : 0 ≤ X) (h h' : ℝ) :
    ∃ K K' : ℝ → ℝ, IsSol F ε μ K K' ∧ K X = h ∧ K' X = h' := by
  obtain ⟨H₁, H₁', h₁, h₁0, h₁1⟩ := exists_sol hFc ε μ 1 0
  obtain ⟨H₂, H₂', h₂, h₂0, h₂1⟩ := exists_sol hFc ε μ 0 1
  have hW := wronskian_ne_zero hFc h₁ h₂ (by rw [h₁0, h₁1, h₂0, h₂1]; norm_num) X hX
  set W := H₁ X * H₂' X - H₂ X * H₁' X with hWdef
  set c₁ := (h * H₂' X - h' * H₂ X) / W with hc₁
  set c₂ := (h' * H₁ X - h * H₁' X) / W with hc₂
  refine ⟨_, _, h₁.lincomb h₂ c₁ c₂, ?_, ?_⟩
  · show c₁ * H₁ X + c₂ * H₂ X = h
    rw [hc₁, hc₂]; field_simp; rw [hWdef]; ring
  · show c₁ * H₁' X + c₂ * H₂' X = h'
    rw [hc₁, hc₂]; field_simp; rw [hWdef]; ring

/-- **A model fast solution.** Under `Drift`, there is a nontrivial solution `K` with
`(ξ+δ)^μ K → 0`, `K / ((ξ+δ)^{μ-1} e^{-εΦ}) → 1/ε` and `K'/((ξ+δ)K) → -ε`. -/
theorem fast_model (hF : Drift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    ∃ K K' : ℝ → ℝ, IsSol F ε μ K K' ∧ (K 0 ≠ 0 ∨ K' 0 ≠ 0) ∧
      Tendsto (fun ξ => (ξ + δ) ^ μ * K ξ) atTop (𝓝 0) ∧
      Tendsto (fun ξ => K ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε * Phi F ξ)))) atTop (𝓝 ε⁻¹) ∧
      Tendsto (fun ξ => K' ξ / ((ξ + δ) * K ξ)) atTop (𝓝 (-ε)) := by
  obtain ⟨Hs, Hs', hs, hs1, hs2⟩ := exists_slow_mode hF hε μ
  have hxd : Tendsto (fun ξ : ℝ => ξ + δ) atTop atTop :=
    tendsto_atTop_add_const_right _ δ tendsto_id
  have hxinv : Tendsto (fun ξ : ℝ => (ξ + δ)⁻¹) atTop (𝓝 0) := hxd.inv_tendsto_atTop
  have hP : ∀ᶠ ξ in atTop, 0 < ξ + δ := hxd.eventually (eventually_gt_atTop 0)
  have hHs : ∀ᶠ ξ in atTop, 0 < Hs ξ := by
    filter_upwards [hs1.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)), hP] with ξ h1 h2
    have h1' : 0 < (ξ + δ) ^ μ * Hs ξ := h1
    have hp := Real.rpow_pos_of_pos h2 μ
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hc]
  -- `ρ = H_s'/H_s ∼ -μ/x`
  set ρ : ℝ → ℝ := fun ξ => Hs' ξ / Hs ξ with hρ
  have hxρ : Tendsto (fun ξ => (ξ + δ) * ρ ξ) atTop (𝓝 (-μ)) := by
    have := hs2.div hs1 one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [hP, hHs] with ξ h1 h2
    have := (Real.rpow_pos_of_pos h1 μ).ne'
    change (ξ + δ) ^ (μ + 1) * Hs' ξ / ((ξ + δ) ^ μ * Hs ξ) = _
    rw [Real.rpow_add_one h1.ne']
    simp only [hρ]
    field_simp
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    have := hxρ.mul hxinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hP] with ξ h1
    rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]
  have hr0 : Tendsto (fun ξ => F ξ - ξ - δ) atTop (𝓝 0) :=
    hF.rem.trans_tendsto tendsto_inv_atTop_zero
  have hFx : Tendsto (fun ξ => F ξ / (ξ + δ)) atTop (𝓝 1) := by
    have := (hr0.mul hxinv).const_add 1
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hP] with ξ h1
    field_simp
    ring
  -- `c = εF + 2ρ ∼ εx`
  set c : ℝ → ℝ := fun ξ => ε * F ξ + 2 * ρ ξ with hc
  have hcx : Tendsto (fun ξ => c ξ / (ξ + δ)) atTop (𝓝 ε) := by
    have := (hFx.const_mul ε).add ((hρ0.mul hxinv).const_mul 2)
    rw [mul_one, mul_zero, mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hP] with ξ h1
    simp only [hc]
    field_simp
  have hcatop : Tendsto c atTop atTop := by
    refine (Filter.Tendsto.atTop_mul_pos hε hxd hcx).congr' ?_
    filter_upwards [hP] with ξ h1
    field_simp
  set c' : ℝ → ℝ := fun ξ => ε * F' ξ + 2 * (-(ε * (F ξ * ρ ξ)) - ε * μ - ρ ξ ^ 2) with hc'
  have hFρ : Tendsto (fun ξ => F ξ * ρ ξ) atTop (𝓝 (-μ)) := by
    have := hFx.mul hxρ
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [hP] with ξ h1
    field_simp
  have hc'lim : Tendsto c' atTop (𝓝 ε) := by
    have h := (hF.deriv_tendsto.const_mul ε).add (((((hFρ.const_mul ε).neg).sub
      (tendsto_const_nhds (x := ε * μ))).sub (hρ0.pow 2)).const_mul 2)
    have e : ε * 1 + 2 * (-(ε * -μ) - ε * μ - 0 ^ 2) = ε := by ring
    rw [e] at h
    exact h
  have hcc : Tendsto (fun x => c' x / c x ^ 2) atTop (𝓝 0) :=
    hc'lim.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hcatop)
  -- `W = e^{-εΦ}`, `g = W/H_s²`
  set W : ℝ → ℝ := fun ξ => exp (-(ε * Phi F ξ)) with hW
  set g : ℝ → ℝ := fun ξ => W ξ / (Hs ξ * Hs ξ) with hg
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((((eventually_gt_atTop (0 : ℝ)).and hP).and hHs).and
    (hcatop.eventually_ge_atTop 1))
  set X' := max X 1 with hX'
  have hX'0 : 0 ≤ X' := le_trans zero_le_one (le_max_right _ _)
  have hreg : ∀ ξ ∈ Ici X', 0 < ξ ∧ 0 < ξ + δ ∧ 0 < Hs ξ ∧ 1 ≤ c ξ := fun ξ hξ => by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hX ξ (le_trans (le_max_left _ _) hξ)
    exact ⟨h1, h2, h3, h4⟩
  have hHsd : ∀ ξ ∈ Ici X', HasDerivAt Hs (Hs' ξ) ξ ∧
      HasDerivAt Hs' (-(ε * F ξ * Hs' ξ) - ε * μ * Hs ξ) ξ := fun ξ hξ =>
    hs.hasDerivAt (hreg ξ hξ).1
  have hρd : ∀ ξ ∈ Ici X', HasDerivAt ρ (-(ε * (F ξ * ρ ξ)) - ε * μ - ρ ξ ^ 2) ξ := fun ξ hξ => by
    have hne := (hreg ξ hξ).2.2.1.ne'
    refine ((hHsd ξ hξ).2.fun_div (hHsd ξ hξ).1 hne).congr_deriv ?_
    simp only [hρ]
    field_simp
  have hcd : ∀ ξ ∈ Ici X', HasDerivAt c (c' ξ) ξ := fun ξ hξ =>
    ((hF.hasDeriv ξ (hreg ξ hξ).1).const_mul ε).fun_add ((hρd ξ hξ).const_mul 2)
  have hWd : ∀ ξ ∈ Ici X', HasDerivAt W (W ξ * -(ε * F ξ)) ξ := fun ξ hξ =>
    ((hasDerivAt_Phi hF.cont (hreg ξ hξ).1.le).const_mul ε).fun_neg.exp
  have hgd : ∀ ξ ∈ Ici X', HasDerivAt g (-(c ξ * g ξ)) ξ := fun ξ hξ => by
    have hne := (hreg ξ hξ).2.2.1.ne'
    refine ((hWd ξ hξ).fun_div ((hHsd ξ hξ).1.fun_mul (hHsd ξ hξ).1)
      (mul_ne_zero hne hne)).congr_deriv ?_
    simp only [hc, hg, hρ]
    field_simp
    ring
  have hgpos : ∀ ξ ∈ Ici X', 0 < g ξ := fun ξ hξ =>
    div_pos (exp_pos _) (mul_pos (hreg ξ hξ).2.2.1 (hreg ξ hξ).2.2.1)
  obtain ⟨I, hId, hIlim, hR⟩ := laplace_tail hgd hgpos hcd (fun ξ hξ => (hreg ξ hξ).2.2.2) hcc
  -- `G = H_s I` solves the equation on `[X', ∞)`
  set G : ℝ → ℝ := fun ξ => Hs ξ * I ξ with hG
  set G' : ℝ → ℝ := fun ξ => Hs' ξ * I ξ - W ξ / Hs ξ with hG'
  have hGd : ∀ ξ ∈ Ici X', HasDerivAt G (G' ξ) ξ := fun ξ hξ => by
    have hne := (hreg ξ hξ).2.2.1.ne'
    refine ((hHsd ξ hξ).1.fun_mul (hId ξ hξ)).congr_deriv ?_
    simp only [hG', hg]
    field_simp
    ring
  have hG'd : ∀ ξ ∈ Ici X', HasDerivAt G' (-(ε * F ξ * G' ξ) - ε * μ * G ξ) ξ := fun ξ hξ => by
    have hne := (hreg ξ hξ).2.2.1.ne'
    refine (((hHsd ξ hξ).2.fun_mul (hId ξ hξ)).fun_sub
      ((hWd ξ hξ).fun_div (hHsd ξ hξ).1 hne)).congr_deriv ?_
    simp only [hG, hG', hg]
    field_simp
    ring
  -- a global solution agreeing with `G` on `[X', ∞)`
  obtain ⟨K, K', hK, hKX, hK'X⟩ := exists_sol_at (ε := ε) (μ := μ) hF.cont hX'0 (G X') (G' X')
  have hKG : ∀ t ∈ Ici X', K t = G t ∧ K' t = G' t := fun t ht => by
    have hsub : Icc X' t ⊆ Ici 0 := fun y hy => le_trans hX'0 hy.1
    exact linear_second_order_unique (a := X') (b := t) (p := fun s => ε * F s)
      (q := fun _ => ε * μ)
      ((continuousOn_const.mul hF.cont).mono (Ici_subset_Ici.mpr hX'0)) continuousOn_const
      (fun s hs => ⟨((hK s (hsub hs)).1).mono hsub, ((hK s (hsub hs)).2).mono hsub⟩)
      (fun s hs => ⟨(hGd s hs.1).hasDerivWithinAt, (hG'd s hs.1).hasDerivWithinAt⟩)
      hKX hK'X t ⟨ht, le_rfl⟩
  have hev : ∀ᶠ ξ in atTop, ξ ∈ Ici X' := eventually_atTop.mpr ⟨X', fun ξ hξ => hξ⟩
  have hIpos : ∀ᶠ ξ in atTop, 0 < I ξ := by
    filter_upwards [hR.eventually (Ioi_mem_nhds one_pos), hev] with ξ h1 h2
    have h1' : 0 < g ξ / (c ξ * I ξ) := h1
    have hgξ := hgpos ξ h2
    have hcξ : 0 < c ξ := by linarith [(hreg ξ h2).2.2.2]
    have hcI : 0 < c ξ * I ξ := by
      rcases lt_trichotomy (c ξ * I ξ) 0 with h | h | h
      · exact absurd h1' (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hgξ.le h.le))
      · rw [h, div_zero] at h1'; exact absurd h1' (lt_irrefl 0)
      · exact h
    by_contra hI
    push Not at hI
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hcξ.le hI]
  -- the limits
  have hlim1 : Tendsto (fun ξ => (ξ + δ) ^ μ * K ξ) atTop (𝓝 0) := by
    have := hs1.mul hIlim
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with ξ hξ
    rw [(hKG ξ hξ).1]; simp only [hG]; ring
  have hlim2 : Tendsto (fun ξ => K ξ / ((ξ + δ) ^ (μ - 1) * W ξ)) atTop (𝓝 ε⁻¹) := by
    have := ((hR.mul hcx).mul hs1).inv₀ (by rw [one_mul, mul_one]; exact hε.ne')
    rw [one_mul, mul_one] at this
    refine this.congr' ?_
    filter_upwards [hev, hIpos] with ξ hξ hI
    obtain ⟨h1, h2, h3, h4⟩ := hreg ξ hξ
    have hc0 : c ξ ≠ 0 := by linarith
    have hp := (Real.rpow_pos_of_pos h2 μ).ne'
    have hWp := (exp_pos (-(ε * Phi F ξ))).ne'
    rw [(hKG ξ hξ).1, Real.rpow_sub_one h2.ne']
    simp only [hG, hg, hW]
    field_simp
  have hlim3 : Tendsto (fun ξ => K' ξ / ((ξ + δ) * K ξ)) atTop (𝓝 (-ε)) := by
    have := (hρ0.mul hxinv).sub (hR.mul hcx)
    rw [zero_mul, one_mul, zero_sub] at this
    refine this.congr' ?_
    filter_upwards [hev, hIpos] with ξ hξ hI
    obtain ⟨h1, h2, h3, h4⟩ := hreg ξ hξ
    have hc0 : c ξ ≠ 0 := by linarith
    rw [(hKG ξ hξ).1, (hKG ξ hξ).2]
    simp only [hG, hG', hg, hρ]
    field_simp
  refine ⟨K, K', hK, ?_, hlim1, hlim2, hlim3⟩
  by_contra hcon
  push Not at hcon
  have z := hK.eq_zero hF.cont hcon.1 hcon.2
  have h0 : Tendsto (fun ξ => K ξ / ((ξ + δ) ^ (μ - 1) * W ξ)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun ξ hξ => by
      change 0 = K ξ / _
      rw [(z ξ hξ).1, zero_div]⟩)
  exact inv_ne_zero hε.ne' (tendsto_nhds_unique hlim2 h0)

/-- **Fast mode (paper, Prop. 2(a)).** Under `Drift`, every nontrivial solution `H_f` with
`H_f = o((ξ+δ)^{-μ})` satisfies `H_f = C x^{μ-1} e^{-ε∫₀^ξ F}(1 + o(1))` for some `C ≠ 0`, and
`H_f' = -ε x H_f (1 + o(1))`, where `x = ξ + δ`. -/
theorem fast_asymptotics (hF : Drift F F' δ) (hε : 0 < ε) {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ∃ C : ℝ, C ≠ 0 ∧
      Tendsto (fun ξ => Hf ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε * ∫ t in (0 : ℝ)..ξ, F t))))
        atTop (𝓝 C) ∧
      Tendsto (fun ξ => Hf' ξ / ((ξ + δ) * Hf ξ)) atTop (𝓝 (-ε)) := by
  obtain ⟨K, K', hK, hKn, hKo, hK1, hK2⟩ := fast_model hF hε μ
  obtain ⟨a, ha⟩ :=
    (fast_mode hF hε μ).2 K K' hK hKn (isLittleO_iff_tendsto.mpr hKo) Hf Hf' hf hfo
  have ha0 : a ≠ 0 := by
    rintro rfl
    have z := ha 0 (mem_Ici.mpr le_rfl)
    simp only [zero_mul] at z
    rcases hfn with h | h
    · exact h z.1
    · exact h z.2
  refine ⟨a * ε⁻¹, mul_ne_zero ha0 (inv_ne_zero hε.ne'), ?_, ?_⟩
  · refine (hK1.const_mul a).congr' (eventually_atTop.mpr ⟨0, fun ξ hξ => ?_⟩)
    change _ = Hf ξ / _
    rw [(ha ξ hξ).1, Phi_eq hξ, mul_div_assoc]
  · refine hK2.congr' (eventually_atTop.mpr ⟨0, fun ξ hξ => ?_⟩)
    change _ = Hf' ξ / ((ξ + δ) * Hf ξ)
    rw [(ha ξ hξ).1, (ha ξ hξ).2, show (ξ + δ) * (a * K ξ) = a * ((ξ + δ) * K ξ) by ring,
      mul_div_mul_left _ _ ha0]

/-- The paper's hypothesis `|r| ≤ K e^{-cξ}` makes `r = F - ξ - δ` integrable. -/
lemma integrableOn_rem_of_exp {δ K c : ℝ} (hc : 0 < c) (hcont : ContinuousOn F (Ici 0))
    (hb : ∀ x ∈ Ici (0 : ℝ), |F x - x - δ| ≤ K * exp (-(c * x))) :
    IntegrableOn (fun ξ => F ξ - ξ - δ) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hc).const_mul K).mono' ?_ ?_
  · exact ((hcont.sub continuousOn_id).sub continuousOn_const).mono Ioi_subset_Ici_self
      |>.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [Real.norm_eq_abs, neg_mul]
    exact hb x (mem_Ici.mpr (mem_Ioi.mp hx).le)

/-- **Fast mode, Gaussian form (paper, Prop. 2(a)).** If moreover `r = F - ξ - δ` is integrable on
`(0, ∞)` (e.g. under the paper's hypothesis, `integrableOn_rem_of_exp`), then
`H_f = C' x^{μ-1} e^{-εx²/2}(1 + o(1))` with `C' ≠ 0`, `x = ξ + δ`. -/
theorem fast_asymptotics_gauss (hF : Drift F F' δ) (hε : 0 < ε)
    (hr : IntegrableOn (fun ξ => F ξ - ξ - δ) (Ioi 0)) {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ∃ C : ℝ, C ≠ 0 ∧
      Tendsto (fun ξ => Hf ξ / ((ξ + δ) ^ (μ - 1) * exp (-(ε / 2 * (ξ + δ) ^ 2)))) atTop
        (𝓝 C) := by
  obtain ⟨C, hC, hlim, -⟩ := fast_asymptotics hF hε hf hfn hfo
  set J := ∫ t in Ioi (0 : ℝ), (F t - t - δ) with hJ
  have hsplit : ∀ ξ, 0 ≤ ξ → ∫ t in (0 : ℝ)..ξ, F t =
      ξ ^ 2 / 2 + δ * ξ + ∫ t in (0 : ℝ)..ξ, (F t - t - δ) := by
    intro ξ hξ
    have h1 : IntervalIntegrable (fun t : ℝ => t + δ) MeasureTheory.volume 0 ξ :=
      (continuous_id.add continuous_const).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t => F t - t - δ) MeasureTheory.volume 0 ξ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hξ]
      exact ((hF.cont.sub continuousOn_id).sub continuousOn_const).mono Icc_subset_Ici_self
    have h3 := intervalIntegral.integral_add h1 h2
    have e : (fun t => t + δ + (F t - t - δ)) = F := funext fun t => by ring
    rw [e] at h3
    rw [h3, intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hJlim : Tendsto (fun ξ => ∫ t in (0 : ℝ)..ξ, (F t - t - δ)) atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi 0 hr tendsto_id
  have hE : Tendsto (fun ξ => exp (ε * δ ^ 2 / 2 - ε * ∫ t in (0 : ℝ)..ξ, (F t - t - δ))) atTop
      (𝓝 (exp (ε * δ ^ 2 / 2 - ε * J))) :=
    (continuous_exp.tendsto _).comp ((hJlim.const_mul ε).const_sub _)
  refine ⟨C * exp (ε * δ ^ 2 / 2 - ε * J), mul_ne_zero hC (exp_pos _).ne', ?_⟩
  refine (hlim.mul hE).congr' ?_
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop (-δ)] with ξ hξ hξδ
  have hx : 0 < ξ + δ := by linarith
  have hp := (Real.rpow_pos_of_pos hx (μ - 1)).ne'
  rw [hsplit ξ hξ]
  have e : exp (ε * δ ^ 2 / 2 - ε * ∫ t in (0 : ℝ)..ξ, (F t - t - δ)) =
      exp (-(ε * (ξ ^ 2 / 2 + δ * ξ + ∫ t in (0 : ℝ)..ξ, (F t - t - δ)))) /
        exp (-(ε / 2 * (ξ + δ) ^ 2)) := by
    rw [← Real.exp_sub]; ring_nf
  rw [e]
  have h1 := (exp_pos (-(ε / 2 * (ξ + δ) ^ 2))).ne'
  have h2 := (exp_pos (-(ε * (ξ ^ 2 / 2 + δ * ξ + ∫ t in (0 : ℝ)..ξ, (F t - t - δ))))).ne'
  field_simp

end Nanofluid.FastMode
