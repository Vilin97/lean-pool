/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.FarField

/-!
Formalization of `paper/main.tex`, Proposition 6(b): the curved stagnation formulation with a
uniform free stream has no solution when `M = 0` and `Gr ξ H = o(ln ξ)`.

Proof (as in the paper): with `y = F''` the tangential equation reads `y' + c y = h`, where
`c = (A₂ + A₁κF)/(A₂R) → A₁κ/A₂` and `h ∼ h₀ = 2κA₁ ln ξ/(A₂ ξ)` (using Proposition 6(a)).
Lemma 1 gives `F'' ∼ h₀/c ∼ 2 ln ξ/ξ`, hence `F' ≳ (ln ξ)²/2 → ∞`, contradicting `F' → 1`.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.FarField

open Nanofluid.Asymptotic

/-- A function tending to `0` is `o(ln ξ)`. -/
lemma isLittleO_log_of_tendsto_zero {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    u =o[atTop] log :=
  ((isLittleO_one_iff ℝ).mpr hu).trans (by
    rw [isLittleO_one_left_iff]; exact tendsto_norm_atTop_atTop.comp tendsto_log_atTop)

/-- If `F'' ∼ 2 ln ξ/ξ` (in the sense `F''/(ln ξ/ξ) → 2`), then `F' → ∞`: eventually
`F'' ≥ ln ξ/ξ`, so `F' - (ln ξ)²/2` is nondecreasing. -/
lemma tendsto_atTop_of_ratio_log {F' F'' : ℝ → ℝ}
    (hF' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F' (F'' x) x)
    (hratio : Tendsto (fun x => F'' x / (log x / x)) atTop (𝓝 2)) :
    Tendsto F' atTop atTop := by
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hratio.eventually (lt_mem_nhds one_lt_two))
  set X := max X₂ 2
  have hX2 : 2 ≤ X := le_max_right _ _
  have hF''low : ∀ x, X < x → log x / x ≤ F'' x := fun x hx => by
    have h1 := hX₂ x ((le_max_left _ _).trans hx.le)
    have hpos : 0 < log x / x := div_pos (log_pos (by linarith)) (by linarith)
    rw [lt_div_iff₀ hpos, one_mul] at h1
    exact h1.le
  have hmono : MonotoneOn (fun x => F' x - log x ^ 2 / 2) (Ici X) := by
    have hd : ∀ x ∈ Ioi X, HasDerivAt (fun x => F' x - log x ^ 2 / 2)
        (F'' x - log x / x) x := fun x hx => by
      have hx0 : x ≠ 0 := by simp only [mem_Ioi] at hx; linarith
      have hl : HasDerivAt (fun x => log x ^ 2 / 2) (log x / x) x := by
        have := ((hasDerivAt_log hx0).pow 2).div_const 2
        refine this.congr_deriv ?_
        field_simp
        ring
      exact (hF' x (by simp only [mem_Ioi] at hx ⊢; linarith)).fun_sub hl
    refine monotoneOn_Ici_of_hasDerivAt (fun x hx => ?_) hd (fun x hx => ?_)
    · have hx' : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ici.mp hx])
      have hx0 : x ≠ 0 := ne_of_gt hx'
      exact ((hF' x hx').continuousAt.sub
        (((continuousAt_log hx0).pow 2).div_const 2)).continuousWithinAt
    · have := hF''low x hx
      linarith
  have hlow : ∀ x, X ≤ x → F' X - log X ^ 2 / 2 + log x ^ 2 / 2 ≤ F' x := fun x hx => by
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only at this
    linarith
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨X, hlow⟩) ?_
  exact tendsto_atTop_add_const_left _ _
    (((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop).atTop_div_const two_pos)

/-- **Proposition 6(b).** Let `0 < κ`, `A₁, A₂ > 0`, and let `(F, H, P)` satisfy the radial
equation `P' = A₁F'²/R` and the tangential equation (2.2) on `(0, ∞)`, with `F' → 1`.
If `M = 0` and `Gr ξ H = o(ln ξ)`, this is impossible.
(The paper's hypothesis `F'' → 0` is not needed.) -/
theorem prop6b {F F' F'' F''' H P : ℝ → ℝ} {κ A₁ A₂ A₃ A₄ Gr M : ℝ}
    (hκ : 0 < κ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F' (F'' x) x)
    (hF'' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F'' (F''' x) x)
    (hP : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt P (A₁ * F' x ^ 2 / (x + κ)) x)
    (htan : ∀ x ∈ Ioi (0 : ℝ), 2 * κ * P x / (x + κ) =
      -A₁ * (κ / (x + κ)) * (F' x ^ 2 - F x * F'' x - F x * F' x / (x + κ)) -
        A₃ * M * (F' x - 1) + A₄ * Gr * H x +
        A₂ * (F''' x + F'' x / (x + κ) - F' x / (x + κ) ^ 2))
    (hF'lim : Tendsto F' atTop (𝓝 1))
    (hM : M = 0) (hGr : (fun x => Gr * x * H x) =o[atTop] log) : False := by
  subst hM
  have hFlin := tendsto_div_of_deriv hF hF'lim
  have hFtop := tendsto_atTop_of_div hFlin
  have hFR := tendsto_div_add (κ := κ) hFlin
  have hPeq := (prop6a hκ hA₁ hP hF'lim).1
  have hinvR : Tendsto (fun x : ℝ => (x + κ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ κ tendsto_id)
  -- the coefficients of the comparison equation
  set c : ℝ → ℝ := fun x => (A₂ + A₁ * κ * F x) / (A₂ * (x + κ)) with hcdef
  set h₀ : ℝ → ℝ := fun x => 2 * κ * A₁ * log x / (A₂ * x) with hh₀def
  set ϱ : ℝ → ℝ := fun x => -A₂ * F' x / (x + κ) - A₁ * κ * (F' x ^ 2 - F x * F' x / (x + κ)) +
    A₄ * Gr * ((x + κ) * H x) with hϱdef
  -- the tangential equation as `y' + c y = (2κP - ϱ)/(A₂R)`
  have hyeq_pt : ∀ x ∈ Ioi (0 : ℝ),
      F''' x + c x * F'' x = (2 * κ * P x - ϱ x) / (A₂ * (x + κ)) := by
    intro x hx
    have hR : x + κ ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    have h1 : F''' x = (2 * κ * P x / (x + κ) +
        A₁ * (κ / (x + κ)) * (F' x ^ 2 - F x * F'' x - F x * F' x / (x + κ)) -
        A₄ * Gr * H x - A₂ * (F'' x / (x + κ) - F' x / (x + κ) ^ 2)) / A₂ := by
      rw [eq_div_iff hA₂.ne']
      linear_combination (-1 : ℝ) * htan x hx
    rw [h1]
    simp only [hcdef, hϱdef]
    field_simp
    ring
  -- `c → A₁κ/A₂`
  have hclim : Tendsto c atTop (𝓝 (A₁ * κ / A₂)) := by
    have := ((hinvR.const_mul A₂).add (hFR.const_mul (A₁ * κ))).div_const A₂
    rw [mul_zero, zero_add, mul_one] at this
    refine this.congr' (eventually_gt_atTop (max 0 (-κ)) |>.mono fun x hx => ?_)
    have hR : x + κ ≠ 0 := by linarith [le_max_right 0 (-κ)]
    simp only [hcdef]
    field_simp
  have hclimpos : 0 < A₁ * κ / A₂ := by positivity
  -- numerator `2κP - ϱ ∼ 2κA₁ ln ξ`
  have hϱ : ϱ =o[atTop] log := by
    have p1 : (fun x => -A₂ * F' x / (x + κ)) =o[atTop] log := by
      refine isLittleO_log_of_tendsto_zero ?_
      have := (hF'lim.const_mul (-A₂)).mul hinvR
      rw [mul_zero] at this
      exact this.congr fun x => by ring
    have p2 : (fun x => -(A₁ * κ * (F' x ^ 2 - F x * F' x / (x + κ)))) =o[atTop] log := by
      refine isLittleO_log_of_tendsto_zero ?_
      have := (((hF'lim.pow 2).sub (hFR.mul hF'lim)).const_mul (A₁ * κ)).neg
      simp only [one_pow, mul_one, sub_self, mul_zero, neg_zero] at this
      exact this.congr fun x => by ring
    have p3 : (fun x => A₄ * Gr * ((x + κ) * H x)) =o[atTop] log := by
      have hRx : Tendsto (fun x : ℝ => (x + κ) / x) atTop (𝓝 1) := by
        have := (tendsto_inv_atTop_zero.const_mul κ).const_add 1
        rw [mul_zero, add_zero] at this
        refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
        field_simp
      have := (hGr.mul_isBigO (hRx.isBigO_one ℝ)).const_mul_left A₄
      simp only [mul_one] at this
      refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_) EventuallyEq.rfl
      field_simp
    have := (p1.add p2).add p3
    refine this.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [hϱdef]; ring
  have hnum : IsEquivalent atTop (fun x => 2 * κ * P x - ϱ x) (fun x => 2 * κ * A₁ * log x) := by
    have h1 : IsEquivalent atTop (fun x => 2 * κ * P x) (fun x => 2 * κ * (A₁ * log x)) :=
      (IsEquivalent.refl (u := fun _ => 2 * κ)).mul hPeq
    have h2 : ϱ =o[atTop] (fun x => 2 * κ * (A₁ * log x)) := by
      refine hϱ.trans_isBigO ?_
      have := isBigO_self_const_mul (show 2 * κ * A₁ ≠ 0 by positivity) log atTop
      exact this.congr_right fun x => by ring
    have := h1.add_isLittleO h2.neg_left
    refine (this.congr_left (Eventually.of_forall fun x => ?_)).congr_right
      (Eventually.of_forall fun x => ?_)
    · simp only [Pi.add_apply]; ring
    · ring
  have hden : IsEquivalent atTop (fun x => A₂ * (x + κ)) (fun x => A₂ * x) := by
    have h1 : IsEquivalent atTop (fun x : ℝ => x + κ) (fun x => x) :=
      (isLittleO_const_id_atTop κ).congr_left fun x => by simp
    exact (IsEquivalent.refl (u := fun _ => A₂)).mul h1
  have hyequiv : IsEquivalent atTop (fun x => F''' x + c x * F'' x) h₀ := by
    have := hnum.div hden
    refine (this.congr_left ?_).congr_right (Eventually.of_forall fun x => ?_)
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact (hyeq_pt x hx).symm
    · simp only [hh₀def, Pi.div_apply]
  -- derivatives of `h₀` and `c`
  set h₀' : ℝ → ℝ := fun x =>
    ((2 * κ * A₁) * x⁻¹ * (A₂ * x) - 2 * κ * A₁ * log x * (A₂ * 1)) / (A₂ * x) ^ 2
  set c' : ℝ → ℝ := fun x =>
    ((A₁ * κ) * F' x * (A₂ * (x + κ)) - (A₂ + A₁ * κ * F x) * (A₂ * 1)) / (A₂ * (x + κ)) ^ 2
  have hh₀d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt h₀ (h₀' x) x := fun x hx => by
    have hx0 : x ≠ 0 := ne_of_gt hx
    have := ((hasDerivAt_log hx0).const_mul (2 * κ * A₁)).div
      ((hasDerivAt_id x).const_mul A₂) (by simp [hx0, hA₂.ne'])
    exact this
  have hcd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt c (c' x) x := fun x hx => by
    have hR : x + κ ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    have := ((hasDerivAt_const x A₂).fun_add ((hF x hx).const_mul (A₁ * κ))).div
      (((hasDerivAt_id x).add_const κ).const_mul A₂) (by simp [hR, hA₂.ne'])
    refine this.congr_deriv ?_
    simp only [c', zero_add, id]
  -- base point
  have hcev := hclim.eventually (lt_mem_nhds (half_lt_self hclimpos))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hFtop.eventually_gt_atTop 0).and hcev))
  set ξ₀ := max X₁ 2
  have hpt : ∀ x ∈ Ici ξ₀, 1 < x ∧ 0 < F x ∧ A₁ * κ / A₂ / 2 < c x := fun x hx =>
    hX₁ x ((le_max_left _ _).trans hx)
  have hin : ∀ x ∈ Ici ξ₀, x ∈ Ioi (0 : ℝ) := fun x hx =>
    mem_Ioi.mpr (by linarith [(hpt x hx).1])
  have hcpos : ∀ x ∈ Ici ξ₀, 0 < c x := fun x hx =>
    lt_trans (by positivity) (hpt x hx).2.2
  have hh₀pos : ∀ x ∈ Ici ξ₀, 0 < h₀ x := fun x hx => by
    have h1 := (hpt x hx).1
    have : 0 < log x := log_pos h1
    simp only [hh₀def]
    exact div_pos (by positivity) (by nlinarith)
  -- `k = (h₀/c)'` and `k = o(h₀)`
  set k : ℝ → ℝ := fun x => (h₀' x * c x - h₀ x * c' x) / c x ^ 2 with hkdef
  have hkd : ∀ x ∈ Ici ξ₀, HasDerivAt (fun x => h₀ x / c x) (k x) x := fun x hx =>
    (hh₀d x (hin x hx)).div (hcd x (hin x hx)) (hcpos x hx).ne'
  have hko : k =o[atTop] h₀ := by
    rw [isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨ξ₀, fun x hx h => absurd h
      (hh₀pos x hx).ne'⟩)]
    -- `h₀'/h₀ = 1/(ξ ln ξ) - 1/ξ → 0`
    have hT1 : Tendsto (fun x => h₀' x / h₀ x) atTop (𝓝 0) := by
      have hxl : Tendsto (fun x => (x * log x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)
      have := hxl.sub tendsto_inv_atTop_zero
      rw [sub_zero] at this
      refine this.congr' (eventually_gt_atTop 1 |>.mono fun x hx => ?_)
      have hx0 : x ≠ 0 := by linarith
      have hl : log x ≠ 0 := (log_pos hx).ne'
      simp only [h₀', hh₀def]
      field_simp
    -- `c' = A₁κF'/(A₂R) - c/R → 0`
    have hc' : Tendsto c' atTop (𝓝 0) := by
      have := ((hF'lim.const_mul (A₁ * κ / A₂)).mul hinvR).sub (hclim.mul hinvR)
      rw [mul_zero, mul_zero, sub_zero] at this
      refine this.congr' (eventually_gt_atTop (max 0 (-κ)) |>.mono fun x hx => ?_)
      have hR : x + κ ≠ 0 := by linarith [le_max_right 0 (-κ)]
      simp only [c', hcdef]
      field_simp
    have := (hT1.div hclim hclimpos.ne').sub (hc'.div (hclim.pow 2) (by positivity))
    rw [zero_div, zero_div, sub_zero] at this
    refine this.congr' (eventually_atTop.mpr ⟨ξ₀, fun x hx => ?_⟩)
    have hh := (hh₀pos x hx).ne'
    have hc := (hcpos x hx).ne'
    simp only [hkdef, Pi.div_apply]
    field_simp
  -- Lemma 1
  have hcont_c : ContinuousOn c (Ici ξ₀) := fun x hx =>
    (hcd x (hin x hx)).continuousAt.continuousWithinAt
  have hcomp := asym_comparison (c := c) (h₀ := h₀) (k := k) (y := F'') (y' := F''')
    (ξ₀ := ξ₀) hcont_c hcpos
    (tendsto_integral_of_ge (by positivity) hcont_c fun x hx => (hpt x hx).2.2.le)
    (fun x hx => (hh₀d x (hin x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hh₀pos x hx).ne') hkd hko (fun x hx => hF'' x (hin x hx)) hyequiv
  -- hence `F''/(ln ξ/ξ) → 2`
  have hratio : Tendsto (fun x => F'' x / (log x / x)) atTop (𝓝 2) := by
    have h1 := (isEquivalent_iff_tendsto_one
      (eventually_atTop.mpr ⟨ξ₀, fun x hx => (div_pos (hh₀pos x hx) (hcpos x hx)).ne'⟩)).mp hcomp
    have h2 : Tendsto (fun x => (h₀ x / c x) / (log x / x)) atTop (𝓝 2) := by
      have := (tendsto_const_nhds (x := 2 * κ * A₁ / A₂)).div hclim hclimpos.ne'
      have hv : 2 * κ * A₁ / A₂ / (A₁ * κ / A₂) = 2 := by field_simp
      rw [hv] at this
      refine this.congr' (eventually_atTop.mpr ⟨ξ₀, fun x hx => ?_⟩)
      have h1 := (hpt x hx).1
      have hx0 : x ≠ 0 := by linarith
      have hl : log x ≠ 0 := (log_pos h1).ne'
      have hc := (hcpos x hx).ne'
      simp only [hh₀def, Pi.div_apply]
      field_simp
    have := h1.mul h2
    rw [one_mul] at this
    refine this.congr' (eventually_atTop.mpr ⟨ξ₀, fun x hx => ?_⟩)
    have hh := (div_pos (hh₀pos x hx) (hcpos x hx)).ne'
    have h1 := (hh₀pos x hx).ne'
    have h2 := (hcpos x hx).ne'
    have hl : log x ≠ 0 := (log_pos (hpt x hx).1).ne'
    have hx0 : x ≠ 0 := by linarith [(hpt x hx).1]
    simp only [Pi.div_apply]
    field_simp
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_of_ratio_log hF' hratio) 1 hF'lim

end Nanofluid.FarField
