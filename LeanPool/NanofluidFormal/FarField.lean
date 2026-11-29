/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.AsymptoticComparison

/-!
Formalization of `paper/main.tex`, Section 6: Proposition 6 (curved stagnation flow with a
uniform free stream) and Proposition 7 (free-stream sources).

Notation: `R = ξ + κ`. All hypotheses on solutions are imposed on `(0, ∞)` only, which is weaker
than requiring a classical solution on `[0, ∞)`.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.FarField

open Nanofluid.Asymptotic

/-! ### Auxiliary asymptotic facts -/

/-- Integrated form of an asymptotic equivalence of derivatives: if `f' = g'(1 + o(1))` with
`g' > 0` and `g → ∞`, then `f ∼ g`. -/
theorem isEquivalent_of_hasDerivAt {f f' g g' : ℝ → ℝ} {X₀ : ℝ}
    (hf : ∀ x ∈ Ioi X₀, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Ioi X₀, HasDerivAt g (g' x) x)
    (hg'pos : ∀ x ∈ Ioi X₀, 0 < g' x) (hgtop : Tendsto g atTop atTop)
    (hd : (fun x => f' x - g' x) =o[atTop] g') : IsEquivalent atTop f g := by
  refine IsLittleO.of_bound fun η hη => ?_
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hd.def (half_pos hη))
  set X := max X₁ (X₀ + 1) with hX
  have hXX₀ : X₀ < X := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hin : ∀ x, X ≤ x → x ∈ Ioi X₀ := fun x hx => mem_Ioi.mpr (hXX₀.trans_le hx)
  have hb : ∀ x, X ≤ x → |f' x - g' x| ≤ η / 2 * g' x := fun x hx => by
    have := hX₁ x ((le_max_left _ _).trans hx)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hg'pos x (hin x hx))] at this
  have hcf : ContinuousOn f (Ici X) := fun x hx =>
    (hf x (hin x hx)).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Ici X) := fun x hx =>
    (hg x (hin x hx)).continuousAt.continuousWithinAt
  have hm1 : MonotoneOn (fun x => η / 2 * g x - (f x - g x)) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt ((continuousOn_const.mul hcg).sub (hcf.sub hcg))
      (fun x hx => ((hg x (hin x (le_of_lt hx))).const_mul _).fun_sub
        ((hf x (hin x (le_of_lt hx))).fun_sub (hg x (hin x (le_of_lt hx)))))
      (fun x hx => by
        have := hb x (le_of_lt hx)
        linarith [le_abs_self (f' x - g' x)])
  have hm2 : MonotoneOn (fun x => η / 2 * g x + (f x - g x)) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt ((continuousOn_const.mul hcg).add (hcf.sub hcg))
      (fun x hx => ((hg x (hin x (le_of_lt hx))).const_mul _).fun_add
        ((hf x (hin x (le_of_lt hx))).fun_sub (hg x (hin x (le_of_lt hx)))))
      (fun x hx => by
        have := hb x (le_of_lt hx)
        linarith [neg_abs_le (f' x - g' x)])
  have hev := hgtop.eventually_ge_atTop ((|f X - g X| + η / 2 * |g X|) / (η / 2))
  filter_upwards [hev, eventually_ge_atTop X, hgtop.eventually_ge_atTop 0] with x hx hxX hg0
  have h1 := hm1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxX) hxX
  have h2 := hm2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxX) hxX
  simp only at h1 h2
  rw [div_le_iff₀ (half_pos hη)] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0, Pi.sub_apply, abs_le]
  constructor <;>
    nlinarith [le_abs_self (f X - g X), neg_abs_le (f X - g X), le_abs_self (g X),
      neg_abs_le (g X)]

/-- If `x H'(x) → L ≠ 0` then `H` does not tend to `0` (it diverges logarithmically). -/
theorem not_tendsto_zero_of_mul_deriv {H H' : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hlim : Tendsto (fun x => x * H' x) atTop (𝓝 L)) : ¬ Tendsto H atTop (𝓝 0) := by
  wlog hLpos : 0 < L generalizing H H' L
  · have hneg : 0 < -L := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hLpos) hL)
    intro h0
    refine this (H := fun x => -H x) (H' := fun x => -H' x) (neg_ne_zero.mpr hL)
      (fun x hx => (hH x hx).fun_neg) (by simpa using hlim.neg) hneg (by simpa using h0.neg)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (half_lt_self hLpos)))
  set X := max X₁ 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hmono : MonotoneOn (fun x => H x - L / 2 * log x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt (g' := fun x => H' x - L / 2 * x⁻¹)
      (fun x hx => ((hH x (by simp only [mem_Ioi]; linarith [mem_Ici.mp hx])).fun_sub
        ((hasDerivAt_log (by linarith [mem_Ici.mp hx])).const_mul _)).continuousAt
        |>.continuousWithinAt)
      (fun x hx => (hH x (by simp only [mem_Ioi] at hx ⊢; linarith)).fun_sub
        ((hasDerivAt_log (by simp only [mem_Ioi] at hx; linarith)).const_mul _))
      (fun x hx => ?_)
    simp only [mem_Ioi] at hx
    have hxpos : 0 < x := by linarith
    have := hX₁ x ((le_max_left _ _).trans hx.le)
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hxpos]
    linarith
  have htop : Tendsto H atTop atTop := by
    have hlow : ∀ x, X ≤ x → H X - L / 2 * log X + L / 2 * log x ≤ H x := fun x hx => by
      have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
      simp only at this; linarith
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨X, hlow⟩) ?_
    exact tendsto_atTop_add_const_left _ _
      (Tendsto.const_mul_atTop (half_pos hLpos) tendsto_log_atTop)
  exact not_tendsto_nhds_of_tendsto_atTop htop 0

/-- If `H'(x) → L ≠ 0` then `H` does not tend to `0`. -/
theorem not_tendsto_zero_of_deriv {H H' : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hlim : Tendsto H' atTop (𝓝 L)) : ¬ Tendsto H atTop (𝓝 0) := by
  wlog hLpos : 0 < L generalizing H H' L
  · have hneg : 0 < -L := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hLpos) hL)
    intro h0
    refine this (H := fun x => -H x) (H' := fun x => -H' x) (neg_ne_zero.mpr hL)
      (fun x hx => (hH x hx).fun_neg) (by simpa using hlim.neg) hneg (by simpa using h0.neg)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (half_lt_self hLpos)))
  set X := max X₁ 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hmono : MonotoneOn (fun x => H x - L / 2 * x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt (g' := fun x => H' x - L / 2 * 1)
      (fun x hx => ((hH x (by simp only [mem_Ioi]; linarith [mem_Ici.mp hx])).fun_sub
        ((hasDerivAt_id x).const_mul _)).continuousAt.continuousWithinAt)
      (fun x hx => (hH x (by simp only [mem_Ioi] at hx ⊢; linarith)).fun_sub
        ((hasDerivAt_id x).const_mul _))
      (fun x hx => ?_)
    have := hX₁ x ((le_max_left _ _).trans (le_of_lt hx))
    linarith
  have htop : Tendsto H atTop atTop := by
    have hlow : ∀ x, X ≤ x → H X - L / 2 * X + L / 2 * x ≤ H x := fun x hx => by
      have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
      simp only at this; linarith
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨X, hlow⟩) ?_
    exact tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (half_pos hLpos) tendsto_id)
  exact not_tendsto_nhds_of_tendsto_atTop htop 0

/-- If `F/ξ → 1` then `F → ∞`. -/
lemma tendsto_atTop_of_div {F : ℝ → ℝ} (hF : Tendsto (fun x => F x / x) atTop (𝓝 1)) :
    Tendsto F atTop atTop := by
  have := tendsto_id.atTop_mul_pos one_pos hF
  refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
  simp only [id]; field_simp

/-! ### Proposition 7: free-stream sources -/

/-- **Proposition 7, flat limit.** Let `F' → 1`, `F/ξ → 1` and
`S∞ = A₃ Br M + (A₁A₆/A₂) A ≠ 0`. Then the flat energy equation
`D H'' + A₃ Br M F'² + (A₁A₆/A₂)(A F' + B H) + A₅ Pr F H' = 0`, `D = A₆ + Ra`,
has no solution with `H → 0`. (The paper's hypothesis `B ≥ 0` is not needed.) -/
theorem prop7_flat {F F' H H' H'' : ℝ → ℝ} {A₁ A₂ A₃ A₅ A₆ Br M Pr Ra A B : ℝ}
    (hD : 0 < A₆ + Ra) (hPr : 0 < A₅ * Pr)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hF'lim : Tendsto F' atTop (𝓝 1)) (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1))
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), (A₆ + Ra) * H'' x + A₃ * Br * M * F' x ^ 2 +
      A₁ * A₆ / A₂ * (A * F' x + B * H x) + A₅ * Pr * F x * H' x = 0)
    (hS : A₃ * Br * M + A₁ * A₆ / A₂ * A ≠ 0) :
    ¬ Tendsto H atTop (𝓝 0) := by
  intro hH0
  set D := A₆ + Ra
  set ε := A₅ * Pr / D with hε
  have hεpos : 0 < ε := div_pos hPr hD
  set s := (A₃ * Br * M + A₁ * A₆ / A₂ * A) / D with hs
  have hs0 : s ≠ 0 := div_ne_zero hS hD.ne'
  have hFtop := tendsto_atTop_of_div hFlin
  -- the forcing tends to `-s`
  set g : ℝ → ℝ := fun x => -(A₃ * Br * M * F' x ^ 2 + A₁ * A₆ / A₂ * (A * F' x + B * H x)) / D
  have hg : Tendsto g atTop (𝓝 (-s)) := by
    have := ((hF'lim.pow 2).const_mul (A₃ * Br * M)).add
      (((hF'lim.const_mul A).add (hH0.const_mul B)).const_mul (A₁ * A₆ / A₂))
    have := (this.neg).div_const D
    convert this using 2
    rw [hs]; ring
  have hgeq : ∀ x ∈ Ioi (0 : ℝ), H'' x + ε * F x * H' x = g x := fun x hx => by
    have e : H'' x + ε * F x * H' x = (D * H'' x + A₅ * Pr * F x * H' x) / D := by
      rw [hε]; field_simp
    have h2 : D * H'' x + A₅ * Pr * F x * H' x =
        -(A₃ * Br * M * F' x ^ 2 + A₁ * A₆ / A₂ * (A * F' x + B * H x)) := by
      linarith [hode x hx]
    rw [e, h2]
  -- a base point beyond which `F ≥ ξ/2 ≥ 1/2`
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((hFlin.eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1))).and (eventually_ge_atTop 1))
  set ξ₀ := max X₁ 1
  have hξ₀ : ∀ x ∈ Ici ξ₀, 1 ≤ x ∧ x / 2 ≤ F x := fun x hx => by
    obtain ⟨h1, h2⟩ := hX₁ x ((le_max_left _ _).trans hx)
    have hx0 : 0 < x := by linarith
    refine ⟨h2, ?_⟩
    rw [lt_div_iff₀ hx0] at h1
    linarith
  have hin : ∀ x ∈ Ici ξ₀, x ∈ Ioi (0 : ℝ) := fun x hx =>
    mem_Ioi.mpr (by linarith [(hξ₀ x hx).1])
  have hFpos : ∀ x ∈ Ici ξ₀, 0 < F x := fun x hx => by
    obtain ⟨h1, h2⟩ := hξ₀ x hx; linarith
  -- apply Lemma 1 with `c = εF`, `h₀ = -s`
  have hcomp := asym_comparison (c := fun x => ε * F x) (h₀ := fun _ => -s)
    (k := fun x => (0 * (ε * F x) - (-s) * (ε * F' x)) / (ε * F x) ^ 2)
    (y := H') (y' := H'') (ξ₀ := ξ₀)
    (fun x hx => ((hF x (hin x hx)).continuousAt.const_mul ε).continuousWithinAt)
    (fun x hx => mul_pos hεpos (hFpos x hx))
    (tendsto_integral_of_ge (m := ε * (1 / 2)) (by positivity)
      (fun x hx => ((hF x (hin x hx)).continuousAt.const_mul ε).continuousWithinAt)
      (fun x hx => by
        obtain ⟨h1, h2⟩ := hξ₀ x hx
        exact mul_le_mul_of_nonneg_left (by linarith) hεpos.le))
    continuousOn_const (fun _ _ => neg_ne_zero.mpr hs0)
    (fun x hx => (hasDerivAt_const x (-s)).div ((hF x (hin x hx)).const_mul ε)
      (mul_pos hεpos (hFpos x hx)).ne')
    (by
      rw [isLittleO_const_iff (neg_ne_zero.mpr hs0)]
      have h1 : Tendsto (fun x => ((ε * F x) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop two_ne_zero).comp (hFtop.const_mul_atTop hεpos))
      have := ((hF'lim.const_mul (s * ε)).mul h1)
      simp only [mul_one, mul_zero] at this
      refine this.congr' (Eventually.of_forall fun x => ?_)
      ring)
    (fun x hx => hH' x (hin x hx))
    (by
      have h3 : Tendsto (fun x => H'' x + ε * F x * H' x) atTop (𝓝 (-s)) :=
        hg.congr' (eventually_gt_atTop 0 |>.mono fun x hx => (hgeq x hx).symm)
      exact (isEquivalent_const_iff_tendsto (neg_ne_zero.mpr hs0)).mpr h3)
  -- hence `ξ H' → -s/ε`
  have hlim : Tendsto (fun x => x * H' x) atTop (𝓝 (-s / ε)) := by
    have h1 : IsEquivalent atTop (fun x => x * H' x) (fun x => x * (-s / (ε * F x))) :=
      (IsEquivalent.refl).mul hcomp
    have h2 : Tendsto (fun x => x * (-s / (ε * F x))) atTop (𝓝 (-s / ε)) := by
      have hinv : Tendsto (fun x => (F x / x)⁻¹) atTop (𝓝 1) := by
        simpa using hFlin.inv₀ one_ne_zero
      have := hinv.const_mul (-s / ε)
      rw [mul_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hFtop.eventually_gt_atTop 0] with x hx hFx
      field_simp
    exact h1.symm.tendsto_nhds h2
  exact not_tendsto_zero_of_mul_deriv (div_ne_zero (neg_ne_zero.mpr hs0) hεpos.ne') hH hlim hH0

/-- `F/ξ → 1` implies `F/(ξ+κ) → 1`. -/
lemma tendsto_div_add {F : ℝ → ℝ} {κ : ℝ} (hF : Tendsto (fun x => F x / x) atTop (𝓝 1)) :
    Tendsto (fun x => F x / (x + κ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => x / (x + κ)) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => (1 + κ * x⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_inv_atTop_zero.const_mul κ).const_add 1).inv₀ (by simp)
    refine this.congr' (eventually_gt_atTop (max 0 (-κ)) |>.mono fun x hx => ?_)
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxk : x + κ ≠ 0 := by linarith [le_max_right 0 (-κ)]
    field_simp
  have := hF.mul h1
  rw [mul_one] at this
  refine this.congr' (eventually_gt_atTop (max 0 (-κ)) |>.mono fun x hx => ?_)
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  field_simp

/-- **Proposition 7, finite curvature.** Let `κ > 0`, `F' → 1`, `F/ξ → 1` and
`S∞ = A₃ Br M + (A₁A₆/A₂) A ≠ 0`. Then the curved energy equation (2.3),
`D (H'' + H'/R) + A₃ Br M F'² + (A₁A₆/A₂)(A F' + B H) + A₅ Pr (κ/R) F H' = 0`,
has no solution with `H → 0`. (The paper's hypothesis `B ≥ 0` is not needed.) -/
theorem prop7_curved {F F' H H' H'' : ℝ → ℝ} {κ A₁ A₂ A₃ A₅ A₆ Br M Pr Ra A B : ℝ}
    (hκ : 0 < κ) (hD : 0 < A₆ + Ra) (hPr : 0 < A₅ * Pr)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hF'lim : Tendsto F' atTop (𝓝 1)) (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1))
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), (A₆ + Ra) * (H'' x + H' x / (x + κ)) + A₃ * Br * M * F' x ^ 2 +
      A₁ * A₆ / A₂ * (A * F' x + B * H x) + A₅ * Pr * (κ / (x + κ)) * F x * H' x = 0)
    (hS : A₃ * Br * M + A₁ * A₆ / A₂ * A ≠ 0) :
    ¬ Tendsto H atTop (𝓝 0) := by
  intro hH0
  set D := A₆ + Ra
  set ε := A₅ * Pr / D with hε
  have hεpos : 0 < ε := div_pos hPr hD
  set s := (A₃ * Br * M + A₁ * A₆ / A₂ * A) / D with hs
  have hs0 : s ≠ 0 := div_ne_zero hS hD.ne'
  have hεκ : 0 < ε * κ := mul_pos hεpos hκ
  have hFtop := tendsto_atTop_of_div hFlin
  have hFR := tendsto_div_add (κ := κ) hFlin
  set g : ℝ → ℝ := fun x => -(A₃ * Br * M * F' x ^ 2 + A₁ * A₆ / A₂ * (A * F' x + B * H x)) / D
  have hg : Tendsto g atTop (𝓝 (-s)) := by
    have := ((hF'lim.pow 2).const_mul (A₃ * Br * M)).add
      (((hF'lim.const_mul A).add (hH0.const_mul B)).const_mul (A₁ * A₆ / A₂))
    have := (this.neg).div_const D
    convert this using 2
    rw [hs]; ring
  -- `w = R H'` satisfies `w' + (εκF/R) w = R g`
  set w : ℝ → ℝ := fun x => (x + κ) * H' x
  set w' : ℝ → ℝ := fun x => H' x + (x + κ) * H'' x
  set c : ℝ → ℝ := fun x => ε * κ * F x / (x + κ)
  have hwd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w (w' x) x := fun x hx => by
    have h : HasDerivAt (fun x => (x + κ) * H' x) (1 * H' x + (x + κ) * H'' x) x :=
      ((hasDerivAt_id x).add_const κ).fun_mul (hH' x hx)
    exact h.congr_deriv (by simp [w'])
  have hweq : ∀ x ∈ Ioi (0 : ℝ), w' x + c x * w x = (x + κ) * g x := fun x hx => by
    have hR : x + κ ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    have e : w' x + c x * w x = (x + κ) * ((D * (H'' x + H' x / (x + κ)) +
        A₅ * Pr * (κ / (x + κ)) * F x * H' x) / D) := by
      simp only [w', c, w, hε]; field_simp; ring
    have h2 : D * (H'' x + H' x / (x + κ)) + A₅ * Pr * (κ / (x + κ)) * F x * H' x =
        -(A₃ * Br * M * F' x ^ 2 + A₁ * A₆ / A₂ * (A * F' x + B * H x)) := by
      linarith [hode x hx]
    rw [e, h2]
  -- base point
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hFR.eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1)))
  set ξ₀ := max X₁ 1
  have hin : ∀ x ∈ Ici ξ₀, x ∈ Ioi (0 : ℝ) := fun x hx =>
    mem_Ioi.mpr (by linarith [le_max_right X₁ 1, mem_Ici.mp hx])
  have hRpos : ∀ x ∈ Ici ξ₀, 0 < x + κ := fun x hx => by
    have := mem_Ioi.mp (hin x hx); linarith
  have hc_ge : ∀ x ∈ Ici ξ₀, ε * κ * (1 / 2) ≤ c x := fun x hx => by
    have h1 := hX₁ x ((le_max_left _ _).trans hx)
    have hR := hRpos x hx
    simp only [c, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1.le hεκ.le
  have hccont : ContinuousOn c (Ici ξ₀) := fun x hx =>
    (((hF x (hin x hx)).continuousAt.const_mul (ε * κ)).div
      (continuousAt_id.add continuousAt_const) (hRpos x hx).ne').continuousWithinAt
  -- derivative of `h₀/c` with `h₀ = -sR`
  set c' : ℝ → ℝ := fun x =>
    (ε * κ * F' x * (x + κ) - ε * κ * F x * 1) / (x + κ) ^ 2
  have hcd : ∀ x ∈ Ici ξ₀, HasDerivAt c (c' x) x := fun x hx =>
    ((hF x (hin x hx)).const_mul (ε * κ)).div ((hasDerivAt_id x).add_const κ) (hRpos x hx).ne'
  have hcpos : ∀ x ∈ Ici ξ₀, 0 < c x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hc_ge x hx)
  set k : ℝ → ℝ := fun x => (-s * 1 * c x - -s * (x + κ) * c' x) / c x ^ 2
  have hkd : ∀ x ∈ Ici ξ₀, HasDerivAt (fun x => -s * (x + κ) / c x) (k x) x := fun x hx =>
    (((hasDerivAt_id x).add_const κ).const_mul (-s)).div (hcd x hx) (hcpos x hx).ne'
  have hk : Tendsto k atTop (𝓝 (-s / (ε * κ))) := by
    -- rewrite `k` through `u = F/R`
    have hu := hFR
    have hlim : Tendsto (fun x => (-s * (ε * κ * (F x / (x + κ))) -
        -s * (ε * κ * (F' x - F x / (x + κ)))) / (ε * κ * (F x / (x + κ))) ^ 2) atTop
        (𝓝 ((-s * (ε * κ * 1) - -s * (ε * κ * (1 - 1))) / (ε * κ * 1) ^ 2)) := by
      refine (((hu.const_mul (ε * κ)).const_mul (-s)).sub
        (((hF'lim.sub hu).const_mul (ε * κ)).const_mul (-s))).div
        ((hu.const_mul (ε * κ)).pow 2) (by positivity)
    have hval : (-s * (ε * κ * 1) - -s * (ε * κ * (1 - 1))) / (ε * κ * 1) ^ 2 =
        -s / (ε * κ) := by field_simp; ring
    rw [hval] at hlim
    refine hlim.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
    have hR : x + κ ≠ 0 := by linarith
    simp only [k, c, c']
    field_simp
  have hkO : k =o[atTop] fun x => -s * (x + κ) := by
    have h1 : k =O[atTop] (fun _ => (1 : ℝ)) := hk.isBigO_one ℝ
    refine h1.trans_isLittleO ?_
    rw [isLittleO_one_left_iff]
    have : Tendsto (fun x => -s * (x + κ)) atTop atTop ∨
        Tendsto (fun x => -s * (x + κ)) atTop atBot := by
      rcases lt_or_gt_of_ne (neg_ne_zero.mpr hs0) with h | h
      · exact Or.inr (Tendsto.const_mul_atTop_of_neg h (tendsto_atTop_add_const_right _ κ
          tendsto_id))
      · exact Or.inl (Tendsto.const_mul_atTop h (tendsto_atTop_add_const_right _ κ tendsto_id))
    rcases this with h | h
    · exact tendsto_norm_atTop_atTop.comp h
    · exact (tendsto_abs_atBot_atTop.comp h).congr fun x => by
        simp [Real.norm_eq_abs]
  have hcomp := asym_comparison (c := c) (h₀ := fun x => -s * (x + κ)) (k := k) (y := w)
    (y' := w') (ξ₀ := ξ₀) hccont hcpos
    (tendsto_integral_of_ge (by positivity) hccont hc_ge)
    (by fun_prop) (fun x hx => mul_ne_zero (neg_ne_zero.mpr hs0) (hRpos x hx).ne')
    hkd hkO (fun x hx => hwd x (hin x hx))
    (by
      have h1 : IsEquivalent atTop (fun x => (x + κ) * g x) (fun x => (x + κ) * -s) :=
        IsEquivalent.refl.mul ((isEquivalent_const_iff_tendsto (neg_ne_zero.mpr hs0)).mpr hg)
      refine (h1.congr_left (eventually_gt_atTop 0 |>.mono fun x hx =>
        (hweq x hx).symm)).congr_right (Eventually.of_forall fun x => by ring))
  -- hence `H' = w/R → -s/(εκ)`
  have hlim : Tendsto H' atTop (𝓝 (-s / (ε * κ))) := by
    have h1 : IsEquivalent atTop (fun x => w x / (x + κ))
        (fun x => -s * (x + κ) / c x / (x + κ)) := hcomp.div IsEquivalent.refl
    have h2 : Tendsto (fun x => -s * (x + κ) / c x / (x + κ)) atTop (𝓝 (-s / (ε * κ))) := by
      have := (hFR.const_mul (ε * κ)).inv₀ (by positivity) |>.const_mul (-s)
      rw [mul_one] at this
      refine (this.congr' ?_).trans (by rw [div_eq_mul_inv])
      filter_upwards [eventually_gt_atTop 0, hFtop.eventually_gt_atTop 0] with x hx hFx
      have hR : x + κ ≠ 0 := by linarith
      simp only [c]
      field_simp
    have := h1.symm.tendsto_nhds h2
    refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
    have hR : x + κ ≠ 0 := by linarith
    simp only [w]; field_simp
  exact not_tendsto_zero_of_deriv (div_ne_zero (neg_ne_zero.mpr hs0) hεκ.ne') hH hlim hH0

/-! ### Proposition 6: curved stagnation flow with a uniform free stream -/

/-- `F' → 1` implies `F ∼ ξ`, hence `F/ξ → 1`. -/
theorem tendsto_div_of_deriv {F F' : ℝ → ℝ} (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hF' : Tendsto F' atTop (𝓝 1)) : Tendsto (fun x => F x / x) atTop (𝓝 1) := by
  have h : IsEquivalent atTop F id :=
    isEquivalent_of_hasDerivAt (g' := fun _ => 1) (X₀ := 0) hF (fun x _ => hasDerivAt_id x)
      (fun _ _ => one_pos) tendsto_id
      ((isLittleO_one_iff ℝ).mpr (by simpa using hF'.sub_const 1))
  have := (isEquivalent_iff_tendsto_one (eventually_ne_atTop 0)).mp h
  exact this

/-- **Proposition 6(a).** If `P' = A₁F'²/R` (radial momentum equation) with `A₁ > 0` and
`F' → 1`, then `P(ξ) = A₁ ln ξ (1 + o(1)) → +∞`. -/
theorem prop6a {F' P : ℝ → ℝ} {κ A₁ : ℝ} (hκ : 0 < κ) (hA₁ : 0 < A₁)
    (hP : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt P (A₁ * F' x ^ 2 / (x + κ)) x)
    (hF' : Tendsto F' atTop (𝓝 1)) :
    IsEquivalent atTop P (fun x => A₁ * log x) ∧ Tendsto P atTop atTop := by
  have hlogtop : Tendsto (fun x => A₁ * log x) atTop atTop :=
    Tendsto.const_mul_atTop hA₁ tendsto_log_atTop
  have hequiv : IsEquivalent atTop P (fun x => A₁ * log x) := by
    refine isEquivalent_of_hasDerivAt (g' := fun x => A₁ * x⁻¹) (X₀ := 0) hP
      (fun x hx => (hasDerivAt_log (ne_of_gt hx)).const_mul A₁)
      (fun x hx => mul_pos hA₁ (inv_pos.mpr hx)) hlogtop ?_
    -- `A₁F'²/R - A₁/ξ = (A₁/ξ) (F'² ξ/R - 1)` and the bracket tends to `0`
    have hxR : Tendsto (fun x : ℝ => x / (x + κ)) atTop (𝓝 1) := by
      simpa using tendsto_div_add (F := id) (κ := κ)
        (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun x hx => by
          simp [div_self hx.ne']))
    have hbr : Tendsto (fun x => F' x ^ 2 * (x / (x + κ)) - 1) atTop (𝓝 0) := by
      simpa using ((hF'.pow 2).mul hxR).sub_const 1
    have h1 := (isBigO_refl (fun x => A₁ * x⁻¹) atTop).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr hbr)
    simp only [mul_one] at h1
    refine h1.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_) EventuallyEq.rfl
    have : x + κ ≠ 0 := by linarith
    field_simp
  exact ⟨hequiv, hequiv.symm.tendsto_atTop hlogtop⟩

end Nanofluid.FarField
