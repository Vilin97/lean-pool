/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.HermiteSelected
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LeanPool.NanofluidFormal.AsymptoticComparison

/-!
Uniqueness of the selected solution (Proposition 3(1) for `F = ξ`, `S = 0`, `0 ≤ μ < 1`):
the selected problem `H'' + εξH' + μεH = 0`, `H(0) = 1`, `H = o(ξ^{-μ})` has exactly one solution
on `[0, ∞)`, namely the Hermite-integral solution of `HermiteSelected.lean`.

Proof: two-sided bounds `c z^{μ-1} ≤ K(z) ≤ Γ(1-μ)(2z)^{μ-1}` give
`H ≍ ξ^{μ-1}e^{-εξ²/2}`.  If `G` solves the equation with `G(0) = 0`, the Wronskian
`W = HG' - H'G` equals `W(0)e^{-εξ²/2}`, so `(G/H)' = W(0)e^{-εξ²/2}/H² ≳ W(0)ξ^{2-2μ}e^{εξ²/2}`,
whence `|G| ≳ ξ^{-μ}` unless `W(0) = 0`; and `W(0) = 0` forces `G ≡ 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real Asymptotics

namespace Nanofluid.Exact

open Nanofluid.Asymptotic

/-- Upper bound `K(z) ≤ Γ(1-μ)(2z)^{μ-1}` for `z > 0`. -/
lemma M_le_upper {μ : ℝ} (hμ : μ < 1) {z : ℝ} (hz : 0 < z) :
    M (-μ) z ≤ Gamma (1 - μ) * (2 * z) ^ (μ - 1) := by
  have h2z : 0 < 2 * z := by positivity
  have hint : IntegrableOn (fun t : ℝ => t ^ (-μ) * exp (-(2 * z) * t ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos h2z
  have h1 : M (-μ) z ≤ ∫ t in Ioi (0 : ℝ), t ^ (-μ) * exp (-(2 * z) * t ^ (1 : ℝ)) := by
    refine setIntegral_mono_on (integrableOn_M (by linarith) z) hint measurableSet_Ioi
      fun t ht => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg (le_of_lt ht) _)
    rw [rpow_one]; nlinarith [sq_nonneg t]
  -- scaling `t = u/(2z)`
  have hval : ∫ t in Ioi (0 : ℝ), t ^ (-μ) * exp (-(2 * z) * t ^ (1 : ℝ)) =
      Gamma (1 - μ) * (2 * z) ^ (μ - 1) := by
    have hG := Gamma_eq_integral (show 0 < 1 - μ by linarith)
    have hs := integral_comp_mul_left_Ioi (fun u : ℝ => exp (-u) * u ^ (1 - μ - 1)) 0 h2z
    rw [mul_zero, ← hG] at hs
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (-μ) * exp (-(2 * z) * t ^ (1 : ℝ)) =
        (2 * z) ^ μ * ∫ t in Ioi (0 : ℝ), exp (-(2 * z * t)) * (2 * z * t) ^ (1 - μ - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [rpow_one, show 1 - μ - 1 = -μ by ring, mul_rpow h2z.le ht0.le,
        show -(2 * z) * t = -(2 * z * t) by ring]
      have hcancel : (2 * z) ^ μ * (2 * z) ^ (-μ) = 1 := by
        rw [← rpow_add h2z, show μ + -μ = (0 : ℝ) by ring, rpow_zero]
      linear_combination (-(t ^ (-μ) * exp (-(2 * z * t)))) * hcancel
    rw [hcongr, hs, smul_eq_mul, ← mul_assoc, ← rpow_neg_one, ← rpow_add h2z]
    rw [show μ + -1 = μ - 1 by ring]; ring
  linarith

/-- Lower bound `K(z) ≥ e^{-3} z^{μ-1}/(1-μ)` for `z ≥ 1`. -/
lemma M_ge_lower {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ : μ < 1) {z : ℝ} (hz : 1 ≤ z) :
    exp (-3) * (1 / z) ^ (1 - μ) / (1 - μ) ≤ M (-μ) z := by
  have hz0 : 0 < z := by linarith
  set b := 1 / z with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one hz0]; exact hz
  have hint := integrableOn_M (by linarith : -1 < -μ) z
  have h1 : ∫ t in Ioc 0 b, t ^ (-μ) * exp (-t ^ 2 - 2 * t * z) ≤ M (-μ) z :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
      (Eventually.of_forall fun t ht => (Ioc_subset_Ioi_self ht))
  have hii : IntervalIntegrable (fun t : ℝ => t ^ (-μ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : ∫ t in Ioc 0 b, exp (-3) * t ^ (-μ) ≤ ∫ t in Ioc 0 b, t ^ (-μ) * exp (-t ^ 2 - 2 * t *
      z) := by
    refine setIntegral_mono_on ((hii.const_mul (exp (-3))).1) (hint.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have htb : t ≤ b := ht.2
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg ht0.le _)
    have h3 : t * z ≤ 1 := by rw [hb, le_div_iff₀ hz0] at htb; linarith
    nlinarith
  have h3 : ∫ t in Ioc 0 b, exp (-3) * t ^ (-μ) = exp (-3) * (b ^ (1 - μ) / (1 - μ)) := by
    rw [← intervalIntegral.integral_of_le hb0.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith))]
    rw [show -μ + 1 = 1 - μ by ring, zero_rpow (by linarith), sub_zero]
  rw [h3] at h2
  calc exp (-3) * b ^ (1 - μ) / (1 - μ) = exp (-3) * (b ^ (1 - μ) / (1 - μ)) := by ring
    _ ≤ M (-μ) z := h2.trans h1

/-- Growth of `G = R H` when `R' = w e^{-σ²ξ²}/H²` with `w > 0` and `H ≤ c₂ ξ^{μ-1}e^{-σ²ξ²}`:
then `G ≥ c ξ^{-μ}` eventually, which contradicts `G = o(ξ^{-μ})`. -/
lemma growth_of_pos {R G H : ℝ → ℝ} {σ μ cl cu X w : ℝ} (hσ : 0 < σ) (hμ0 : 0 ≤ μ)
    (_hμ1 : μ < 1) (hcl : 0 < cl) (hcu : 0 < cu) (hX : 0 < X) (hw : 0 < w)
    (hRd : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt R (w * exp (-(σ ^ 2 * ξ ^ 2)) / H ξ ^ 2) ξ)
    (hHpos : ∀ ξ ∈ Ici (0 : ℝ), 0 < H ξ)
    (hbound : ∀ ξ, X ≤ ξ → cl * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) ≤ H ξ ∧
      H ξ ≤ cu * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)))
    (hGR : ∀ ξ ∈ Ici (0 : ℝ), G ξ = R ξ * H ξ) : ∃ c > 0, ∀ᶠ ξ in atTop, c * ξ ^ (-μ) ≤ G ξ := by
  set X1 := max (max X (1 / σ)) 1 with hX1
  have hX1X : X ≤ X1 := (le_max_left _ _).trans (le_max_left _ _)
  have hX1σ : 1 / σ ≤ X1 := (le_max_right _ _).trans (le_max_left _ _)
  have hX11 : 1 ≤ X1 := le_max_right _ _
  have hin : ∀ ξ, X1 ≤ ξ → ξ ∈ Ici (0 : ℝ) := fun ξ hξ => mem_Ici.mpr (by linarith)
  set k := w / cu ^ 2 with hk
  have hkpos : 0 < k := by positivity
  -- `R' ≥ k ξ^{2-2μ} e^{σ²ξ²}`
  have hR'ge : ∀ ξ, X1 ≤ ξ →
      k * ξ ^ (2 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2) ≤ w * exp (-(σ ^ 2 * ξ ^ 2)) / H ξ ^ 2 := by
    intro ξ hξ
    have hξ0 : 0 < ξ := by linarith
    have hH := hHpos ξ (hin ξ hξ)
    have hHle := (hbound ξ (hX1X.trans hξ)).2
    set q := ξ ^ (μ - 1)
    set E := exp (-(σ ^ 2 * ξ ^ 2))
    have hq : 0 < q := rpow_pos_of_pos hξ0 _
    have hE : 0 < E := exp_pos _
    have i1 : ξ ^ (2 - 2 * μ) * (q * q) = 1 := by
      rw [← rpow_add hξ0 (μ - 1) (μ - 1), ← rpow_add hξ0,
        show 2 - 2 * μ + (μ - 1 + (μ - 1)) = 0 by ring, rpow_zero]
    have i2 : exp (σ ^ 2 * ξ ^ 2) * (E * E) = E := by
      simp only [E]; rw [← exp_add, ← exp_add]; congr 1; ring
    rw [le_div_iff₀ (by positivity)]
    have hH2 : H ξ ^ 2 ≤ (cu * q * E) ^ 2 := pow_le_pow_left₀ hH.le hHle 2
    have hp : 0 ≤ k * ξ ^ (2 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2) := by positivity
    calc k * ξ ^ (2 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2) * H ξ ^ 2
        ≤ k * ξ ^ (2 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2) * (cu * q * E) ^ 2 :=
          mul_le_mul_of_nonneg_left hH2 hp
      _ = w * (ξ ^ (2 - 2 * μ) * (q * q)) * (exp (σ ^ 2 * ξ ^ 2) * (E * E)) := by
          simp only [hk]; field_simp
      _ = w * E := by rw [i1, i2, mul_one]
  -- comparison function `Φ = (k/(3σ²)) ξ^{1-2μ} e^{σ²ξ²}`
  set Φ : ℝ → ℝ := fun ξ => k / (3 * σ ^ 2) * (ξ ^ (1 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2)) with hΦ
  have hΦd : ∀ ξ, 0 < ξ → HasDerivAt Φ (k / (3 * σ ^ 2) * ((1 - 2 * μ) * ξ ^ (1 - 2 * μ - 1) *
      exp (σ ^ 2 * ξ ^ 2) + ξ ^ (1 - 2 * μ) * (exp (σ ^ 2 * ξ ^ 2) * (σ ^ 2 * (2 * ξ))))) ξ := by
    intro ξ hξ0
    have hex : HasDerivAt (fun ξ : ℝ => exp (σ ^ 2 * ξ ^ 2))
        (exp (σ ^ 2 * ξ ^ 2) * (σ ^ 2 * (2 * ξ))) ξ := by
      have := ((hasDerivAt_pow 2 ξ).const_mul (σ ^ 2)).exp
      refine this.congr_deriv ?_; push_cast; ring
    exact ((hasDerivAt_rpow_const (Or.inl hξ0.ne')).fun_mul hex).const_mul _
  have hΦ'le : ∀ ξ, X1 ≤ ξ → k / (3 * σ ^ 2) * ((1 - 2 * μ) * ξ ^ (1 - 2 * μ - 1) *
      exp (σ ^ 2 * ξ ^ 2) + ξ ^ (1 - 2 * μ) * (exp (σ ^ 2 * ξ ^ 2) * (σ ^ 2 * (2 * ξ)))) ≤
      k * ξ ^ (2 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := by linarith
    set p := ξ ^ (2 - 2 * μ)
    have hp : 0 < p := rpow_pos_of_pos hξ0 _
    have i3 : ξ ^ (1 - 2 * μ - 1) = p / ξ ^ 2 := by
      rw [eq_div_iff (by positivity), ← rpow_two, ← rpow_add hξ0]; congr 1; ring
    have i4 : ξ ^ (1 - 2 * μ) * ξ = p := by
      rw [← rpow_add_one hξ0.ne']; congr 1; ring
    have hσξ : 1 ≤ σ ^ 2 * ξ ^ 2 := by
      have : 1 ≤ σ * ξ := by
        have := (div_le_iff₀ hσ).mp (hX1σ.trans hξ); linarith
      nlinarith
    have h1 : (1 - 2 * μ) / ξ ^ 2 ≤ σ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [i3]
    have e : k / (3 * σ ^ 2) * ((1 - 2 * μ) * (p / ξ ^ 2) * exp (σ ^ 2 * ξ ^ 2) +
        ξ ^ (1 - 2 * μ) * (exp (σ ^ 2 * ξ ^ 2) * (σ ^ 2 * (2 * ξ)))) =
        k / (3 * σ ^ 2) * (p * exp (σ ^ 2 * ξ ^ 2)) * ((1 - 2 * μ) / ξ ^ 2 + 2 * σ ^ 2) := by
      rw [← i4]; field_simp
    rw [e]
    have hpos : 0 ≤ k / (3 * σ ^ 2) * (p * exp (σ ^ 2 * ξ ^ 2)) := by positivity
    calc k / (3 * σ ^ 2) * (p * exp (σ ^ 2 * ξ ^ 2)) * ((1 - 2 * μ) / ξ ^ 2 + 2 * σ ^ 2)
        ≤ k / (3 * σ ^ 2) * (p * exp (σ ^ 2 * ξ ^ 2)) * (3 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = k * p * exp (σ ^ 2 * ξ ^ 2) := by field_simp
  have hmono : MonotoneOn (fun ξ => R ξ - Φ ξ) (Ici X1) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (fun ξ hξ => ((hRd ξ (hin ξ hξ)).fun_sub
        (hΦd ξ (by linarith [mem_Ici.mp hξ]))).continuousAt.continuousWithinAt)
      (fun ξ hξ => (hRd ξ (hin ξ (mem_Ioi.mp hξ).le)).fun_sub
        (hΦd ξ (by linarith [mem_Ioi.mp hξ]))) (fun ξ hξ => ?_)
    have h1 := hR'ge ξ (mem_Ioi.mp hξ).le
    have h2 := hΦ'le ξ (mem_Ioi.mp hξ).le
    linarith
  set C0 := R X1 - Φ X1 with hC0
  set c1 := k / (3 * σ ^ 2) * cl with hc1
  have hc1pos : 0 < c1 := by positivity
  -- the tail term `ξ^{2μ-1} e^{-σ²ξ²} → 0`
  have htail : Tendsto (fun ξ : ℝ => ξ ^ (2 * μ - 1) * exp (-(σ ^ 2) * ξ)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
  have hev := (htail.const_mul (|C0| * cu)).eventually (gt_mem_nhds (show (|C0| * cu) * 0 < c1 / 2
    by rw [mul_zero]; linarith))
  have hlow : ∀ᶠ ξ in atTop, c1 / 2 * ξ ^ (-μ) ≤ G ξ := by
    filter_upwards [hev, eventually_ge_atTop X1] with ξ h1 hξ
    have hξ0 : 0 < ξ := by linarith
    have hξI := hin ξ hξ
    have hH := hHpos ξ hξI
    obtain ⟨hHl, hHu⟩ := hbound ξ (hX1X.trans hξ)
    have hR := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ) hξ
    simp only at hR
    have hRξ : Φ ξ + C0 ≤ R ξ := by simp only [hC0]; linarith
    have i2 : ξ ^ (1 - 2 * μ) * ξ ^ (μ - 1) = ξ ^ (-μ) := by
      rw [← rpow_add hξ0]; congr 1; ring
    have i5 : ξ ^ (μ - 1) = ξ ^ (2 * μ - 1) * ξ ^ (-μ) := by
      rw [← rpow_add hξ0]; congr 1; ring
    have hee : exp (σ ^ 2 * ξ ^ 2) * exp (-(σ ^ 2 * ξ ^ 2)) = 1 := by rw [← exp_add]; simp
    -- `Φ H ≥ c₁ ξ^{-μ}`
    have hΦH : c1 * ξ ^ (-μ) ≤ Φ ξ * H ξ := by
      have hΦ0 : 0 ≤ Φ ξ := by simp only [hΦ]; positivity
      calc c1 * ξ ^ (-μ) = k / (3 * σ ^ 2) * (ξ ^ (1 - 2 * μ) * exp (σ ^ 2 * ξ ^ 2)) *
            (cl * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2))) := by
            rw [hc1, ← i2]
            have := hee
            calc k / (3 * σ ^ 2) * cl * (ξ ^ (1 - 2 * μ) * ξ ^ (μ - 1)) =
                k / (3 * σ ^ 2) * cl * (ξ ^ (1 - 2 * μ) * ξ ^ (μ - 1)) *
                  (exp (σ ^ 2 * ξ ^ 2) * exp (-(σ ^ 2 * ξ ^ 2))) := by rw [hee, mul_one]
              _ = _ := by ring
        _ ≤ Φ ξ * H ξ := mul_le_mul_of_nonneg_left hHl hΦ0
    -- `|C₀| H ≤ (c₁/2) ξ^{-μ}`
    have hCH : |C0| * H ξ ≤ c1 / 2 * ξ ^ (-μ) := by
      have hexp : exp (-(σ ^ 2 * ξ ^ 2)) ≤ exp (-(σ ^ 2) * ξ) := by
        apply exp_le_exp.mpr
        have : ξ ≤ ξ ^ 2 := by nlinarith
        nlinarith [sq_nonneg σ]
      have hpm : 0 < ξ ^ (-μ) := rpow_pos_of_pos hξ0 _
      calc |C0| * H ξ ≤ |C0| * (cu * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2))) :=
            mul_le_mul_of_nonneg_left hHu (abs_nonneg _)
        _ = |C0| * cu * (ξ ^ (2 * μ - 1) * exp (-(σ ^ 2 * ξ ^ 2))) * ξ ^ (-μ) := by
            rw [i5]; ring
        _ ≤ |C0| * cu * (ξ ^ (2 * μ - 1) * exp (-(σ ^ 2) * ξ)) * ξ ^ (-μ) := by
            gcongr
        _ ≤ c1 / 2 * ξ ^ (-μ) := mul_le_mul_of_nonneg_right h1.le hpm.le
    rw [hGR ξ hξI]
    have : (Φ ξ + C0) * H ξ ≤ R ξ * H ξ := mul_le_mul_of_nonneg_right hRξ hH.le
    nlinarith [neg_abs_le C0, mul_le_mul_of_nonneg_right (neg_abs_le C0) hH.le]
  exact ⟨c1 / 2, by positivity, hlow⟩

lemma contra_of_pos {R G H : ℝ → ℝ} {σ μ cl cu X w : ℝ} (hσ : 0 < σ) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hcl : 0 < cl) (hcu : 0 < cu) (hX : 0 < X) (hw : 0 < w)
    (hRd : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt R (w * exp (-(σ ^ 2 * ξ ^ 2)) / H ξ ^ 2) ξ)
    (hHpos : ∀ ξ ∈ Ici (0 : ℝ), 0 < H ξ)
    (hbound : ∀ ξ, X ≤ ξ → cl * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) ≤ H ξ ∧
      H ξ ≤ cu * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)))
    (hGR : ∀ ξ ∈ Ici (0 : ℝ), G ξ = R ξ * H ξ) (hGo : G =o[atTop] fun ξ => ξ ^ (-μ)) : False := by
  obtain ⟨c, hc, hlow⟩ := growth_of_pos hσ hμ0 hμ1 hcl hcu hX hw hRd hHpos hbound hGR
  have hsmall := hGo.def (show 0 < c / 2 by positivity)
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := ((hlow.and hsmall).and (eventually_gt_atTop 0)).exists
  have hpm : 0 < ξ ^ (-μ) := rpow_pos_of_pos h3 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpm] at h2
  have := le_abs_self (G ξ)
  nlinarith

/-- **Abstract uniqueness.** Let `H > 0` solve `H'' + 2σ²ξH' + 2μσ²H = 0` on `[0, ∞)` with
`c₁ ξ^{μ-1}e^{-σ²ξ²} ≤ H ≤ c₂ ξ^{μ-1}e^{-σ²ξ²}` for large `ξ`. Then every solution `G` with
`G(0) = 0` and `G = o(ξ^{-μ})` vanishes on `[0, ∞)`. -/
theorem selected_unique_abstract {H H' H'' : ℝ → ℝ} {σ μ cl cu X : ℝ} (hσ : 0 < σ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hcl : 0 < cl) (hX : 0 < X)
    (hH : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt H (H' ξ) ξ) (hH' : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt H' (H'' ξ)
        ξ)
    (hHode : ∀ ξ ∈ Ici (0 : ℝ), H'' ξ + 2 * σ ^ 2 * ξ * H' ξ + μ * (2 * σ ^ 2) * H ξ = 0)
    (hHpos : ∀ ξ ∈ Ici (0 : ℝ), 0 < H ξ)
    (hbound : ∀ ξ, X ≤ ξ → cl * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) ≤ H ξ ∧
      H ξ ≤ cu * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)))
    {G G' G'' : ℝ → ℝ}
    (hG : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt G (G' ξ) ξ) (hG' : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt G' (G'' ξ)
        ξ)
    (hGode : ∀ ξ ∈ Ici (0 : ℝ), G'' ξ + 2 * σ ^ 2 * ξ * G' ξ + μ * (2 * σ ^ 2) * G ξ = 0)
    (hG0 : G 0 = 0) (hGo : G =o[atTop] fun ξ => ξ ^ (-μ)) :
    ∀ ξ ∈ Ici (0 : ℝ), G ξ = 0 := by
  have hcu : 0 < cu := by
    have h := hbound X le_rfl
    have hp : 0 < X ^ (μ - 1) * exp (-(σ ^ 2 * X ^ 2)) := by positivity
    by_contra hc; push Not at hc
    have : cl * X ^ (μ - 1) * exp (-(σ ^ 2 * X ^ 2)) ≤ cu * X ^ (μ - 1) * exp (-(σ ^ 2 * X ^ 2)) :=
      h.1.trans h.2
    nlinarith [mul_pos hcl hp]
  -- Wronskian
  set W : ℝ → ℝ := fun ξ => H ξ * G' ξ - H' ξ * G ξ with hW
  have hWd : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt W (-(2 * σ ^ 2 * ξ) * W ξ) ξ := fun ξ hξ => by
    have h := ((hH ξ hξ).fun_mul (hG' ξ hξ)).fun_sub ((hH' ξ hξ).fun_mul (hG ξ hξ))
    refine h.congr_deriv ?_
    have e1 : G'' ξ = -(2 * σ ^ 2 * ξ * G' ξ) - μ * (2 * σ ^ 2) * G ξ := by linarith [hGode ξ hξ]
    have e2 : H'' ξ = -(2 * σ ^ 2 * ξ * H' ξ) - μ * (2 * σ ^ 2) * H ξ := by linarith [hHode ξ hξ]
    rw [e1, e2]; simp only [hW]; ring
  set W0 := W 0 with hW0
  have hWform : ∀ ξ ∈ Ici (0 : ℝ), W ξ = W0 * exp (-(σ ^ 2 * ξ ^ 2)) := by
    set V : ℝ → ℝ := fun ξ => W ξ * exp (σ ^ 2 * ξ ^ 2) with hV
    have hVd : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt V 0 ξ := fun ξ hξ => by
      have hex : HasDerivAt (fun ξ : ℝ => exp (σ ^ 2 * ξ ^ 2)) (exp (σ ^ 2 * ξ ^ 2) * (σ ^ 2 * (2 *
          ξ)))
          ξ := by
        have := ((hasDerivAt_pow 2 ξ).const_mul (σ ^ 2)).exp
        refine this.congr_deriv ?_; push_cast; ring
      have h := (hWd ξ hξ).fun_mul hex
      refine h.congr_deriv ?_; ring
    have hm1 : MonotoneOn V (Ici 0) := monotoneOn_Ici_of_hasDerivAt
      (fun ξ hξ => (hVd ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ => hVd ξ (mem_Ici.mpr (mem_Ioi.mp hξ).le)) (fun _ _ => le_rfl)
    have hm2 : MonotoneOn (fun ξ => -V ξ) (Ici 0) := monotoneOn_Ici_of_hasDerivAt
      (fun ξ hξ => (hVd ξ hξ).fun_neg.continuousAt.continuousWithinAt)
      (fun ξ hξ => (hVd ξ (mem_Ici.mpr (mem_Ioi.mp hξ).le)).fun_neg) (fun _ _ => by simp)
    intro ξ hξ
    have h1 := hm1 (mem_Ici.mpr le_rfl) hξ (mem_Ici.mp hξ)
    have h2 := hm2 (mem_Ici.mpr le_rfl) hξ (mem_Ici.mp hξ)
    simp only [neg_le_neg_iff] at h2
    have hV0 : V 0 = W0 := by simp [hV, hW0]
    have hVξ : V ξ = W0 := by linarith
    simp only [hV] at hVξ
    have he := exp_pos (σ ^ 2 * ξ ^ 2)
    rw [show exp (-(σ ^ 2 * ξ ^ 2)) = (exp (σ ^ 2 * ξ ^ 2))⁻¹ by rw [exp_neg]]
    field_simp
    linarith
  -- the quotient `R = G/H`
  set R : ℝ → ℝ := fun ξ => G ξ / H ξ with hR
  have hRd : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt R (W ξ / H ξ ^ 2) ξ := fun ξ hξ => by
    have h := (hG ξ hξ).div (hH ξ hξ) (hHpos ξ hξ).ne'
    refine h.congr_deriv ?_; simp only [hW]; ring
  have hR0 : R 0 = 0 := by simp [hR, hG0]
  -- case `W0 = 0`
  rcases lt_trichotomy W0 0 with hneg | hzero | hpos
  rotate_left
  · intro ξ hξ
    have hRd0 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt R 0 x := fun x hx => by
      have := hRd x hx; rwa [hWform x hx, hzero, zero_mul, zero_div] at this
    have hm1 : MonotoneOn R (Ici 0) := monotoneOn_Ici_of_hasDerivAt
      (fun x hx => (hRd0 x hx).continuousAt.continuousWithinAt)
      (fun x hx => hRd0 x (mem_Ici.mpr (mem_Ioi.mp hx).le)) (fun _ _ => le_rfl)
    have hm2 : MonotoneOn (fun x => -R x) (Ici 0) := monotoneOn_Ici_of_hasDerivAt
      (fun x hx => (hRd0 x hx).fun_neg.continuousAt.continuousWithinAt)
      (fun x hx => (hRd0 x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_neg) (fun _ _ => by simp)
    have h1 := hm1 (mem_Ici.mpr le_rfl) hξ (mem_Ici.mp hξ)
    have h2 := hm2 (mem_Ici.mpr le_rfl) hξ (mem_Ici.mp hξ)
    simp only [neg_le_neg_iff] at h2
    have : R ξ = 0 := by linarith
    simp only [hR] at this
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h (hHpos ξ hξ).ne'
  · -- `W0 > 0`
    exfalso
    exact contra_of_pos hσ hμ0 hμ1 hcl hcu hX hpos
      (fun ξ hξ => by have := hRd ξ hξ; rwa [hWform ξ hξ] at this) hHpos hbound
      (fun ξ hξ => by simp only [hR]; field_simp [(hHpos ξ hξ).ne']) hGo
  · -- `W0 < 0`: apply the same argument to `-G`
    exfalso
    refine contra_of_pos (R := fun ξ => -R ξ) (G := fun ξ => -G ξ) (w := -W0) hσ hμ0 hμ1 hcl hcu
      hX (by linarith) (fun ξ hξ => ?_) hHpos hbound
      (fun ξ hξ => by simp only [hR]; field_simp [(hHpos ξ hξ).ne']) hGo.neg_left
    have := (hRd ξ hξ).fun_neg
    rw [hWform ξ hξ] at this
    exact this.congr_deriv (by ring)

/-- **Proposition 3(1) and Proposition 5(1) for `F = ξ`, `S = 0`, `0 ≤ μ < 1`.** With
`ε = c/D` (`c = A₅Pr`), the selected problem `H'' + εξH' + μεH = 0`, `H(0) = 1`,
`H = o(ξ^{-μ})` has a solution on `[0, ∞)`, it is unique there, and its Nusselt number is the
closed form `-D H'(0) = √(2cD) Γ(1-μ/2)/Γ((1-μ)/2)`. -/
theorem selected_problem {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ H H' H'' : ℝ → ℝ, H 0 = 1 ∧
      (∀ ξ, HasDerivAt H (H' ξ) ξ ∧ HasDerivAt H' (H'' ξ) ξ ∧
        H'' ξ + c / D * ξ * H' ξ + μ * (c / D) * H ξ = 0) ∧
      H =o[atTop] (fun ξ => ξ ^ (-μ)) ∧ -D * H' 0 = NuStar c D μ ∧
      ∀ G G' G'' : ℝ → ℝ,
        (∀ ξ ∈ Ici (0 : ℝ), HasDerivAt G (G' ξ) ξ ∧ HasDerivAt G' (G'' ξ) ξ ∧
          G'' ξ + c / D * ξ * G' ξ + μ * (c / D) * G ξ = 0) →
        G 0 = 1 → G =o[atTop] (fun ξ => ξ ^ (-μ)) → ∀ ξ ∈ Ici (0 : ℝ), G ξ = H ξ := by
  obtain ⟨H, H', H'', h0, hsol, hpos, -, ho, hnu, hform⟩ := selected_solution hc hD hμ0 hμ1
  refine ⟨H, H', H'', h0, hsol, ho, hnu, fun G G' G'' hG hG0 hGo => ?_⟩
  set σ := √(c / D / 2) with hσdef
  have hσ : 0 < σ := sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = c / D / 2 := sq_sqrt (by positivity)
  have hcD : c / D = 2 * σ ^ 2 := by rw [hσ2]; ring
  set K0 := M (-μ) 0 with hK0
  have hK0 : 0 < K0 := M_pos (by linarith) 0
  have hs0 : -1 < -μ := by linarith
  -- two-sided bounds `H ≍ ξ^{μ-1} e^{-σ²ξ²}`
  have hbound : ∀ ξ, 1 / σ ≤ ξ →
      (exp (-3) * σ ^ (μ - 1) / ((1 - μ) * K0)) * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) ≤ H ξ ∧
      H ξ ≤ (Gamma (1 - μ) * (2 * σ) ^ (μ - 1) / K0) * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
    have hσξ : 1 ≤ σ * ξ := by have := (div_le_iff₀ hσ).mp hξ; linarith
    rw [hform ξ]
    have hE := exp_pos (-(σ ^ 2 * ξ ^ 2))
    have hup := M_le_upper hμ1 (show 0 < σ * ξ by positivity)
    have hlo := M_ge_lower hμ0 hμ1 hσξ
    have e1 : (2 * (σ * ξ)) ^ (μ - 1) = (2 * σ) ^ (μ - 1) * ξ ^ (μ - 1) := by
      rw [← mul_assoc, mul_rpow (by positivity) hξ0.le]
    have e2 : (1 / (σ * ξ)) ^ (1 - μ) = σ ^ (μ - 1) * ξ ^ (μ - 1) := by
      rw [one_div, inv_rpow (by positivity), ← rpow_neg (by positivity),
        show -(1 - μ) = μ - 1 by ring, mul_rpow hσ.le hξ0.le]
    rw [e1] at hup
    rw [e2] at hlo
    constructor
    · rw [le_div_iff₀ hK0]
      have h1μ : 0 < 1 - μ := by linarith
      calc exp (-3) * σ ^ (μ - 1) / ((1 - μ) * K0) * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) * K0 =
          exp (-(σ ^ 2 * ξ ^ 2)) * (exp (-3) * (σ ^ (μ - 1) * ξ ^ (μ - 1)) / (1 - μ)) := by
            field_simp
        _ ≤ exp (-(σ ^ 2 * ξ ^ 2)) * M (-μ) (σ * ξ) := mul_le_mul_of_nonneg_left hlo hE.le
    · rw [div_le_iff₀ hK0]
      calc exp (-(σ ^ 2 * ξ ^ 2)) * M (-μ) (σ * ξ) ≤
          exp (-(σ ^ 2 * ξ ^ 2)) * (Gamma (1 - μ) * ((2 * σ) ^ (μ - 1) * ξ ^ (μ - 1))) :=
            mul_le_mul_of_nonneg_left hup hE.le
        _ = Gamma (1 - μ) * (2 * σ) ^ (μ - 1) / K0 * ξ ^ (μ - 1) * exp (-(σ ^ 2 * ξ ^ 2)) * K0 := by
            field_simp
  have hcl : 0 < exp (-3) * σ ^ (μ - 1) / ((1 - μ) * K0) := by
    have : 0 < 1 - μ := by linarith
    have := rpow_pos_of_pos hσ (μ - 1)
    positivity
  -- apply the abstract uniqueness lemma to `G - H`
  have hz := selected_unique_abstract (H := H) (H' := H') (H'' := H'') (G := fun ξ => G ξ - H ξ)
    (G' := fun ξ => G' ξ - H' ξ) (G'' := fun ξ => G'' ξ - H'' ξ) (σ := σ) (μ := μ) (X := 1 / σ)
    hσ hμ0 hμ1 hcl (by positivity)
    (fun ξ _ => (hsol ξ).1) (fun ξ _ => (hsol ξ).2.1)
    (fun ξ _ => by have := (hsol ξ).2.2; rw [hcD] at this; linarith)
    (fun ξ _ => hpos ξ) hbound
    (fun ξ hξ => ((hG ξ hξ).1).fun_sub (hsol ξ).1)
    (fun ξ hξ => ((hG ξ hξ).2.1).fun_sub (hsol ξ).2.1)
    (fun ξ hξ => by
      have h1 := (hG ξ hξ).2.2
      have h2 := (hsol ξ).2.2
      rw [hcD] at h1 h2
      linear_combination h1 - h2)
    (by simp [hG0, h0]) (hGo.sub ho)
  intro ξ hξ
  have := hz ξ hξ
  linarith

end Nanofluid.Exact
