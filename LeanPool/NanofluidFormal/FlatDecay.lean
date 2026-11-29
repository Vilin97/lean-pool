/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.PropTwoFamily
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Proposition 2(a), decay part (flat stagnation flow): every solution of
`H'' + εF H' + qH = 0` with `F/ξ → 1`, `F' → 1`, `ε, q > 0` tends to zero; together with global
existence, the solutions with `H(0) = 1`, `H(∞) = 0` realise every value of `Nu = -D H'(0)`.

The paper obtains decay from the Kummer-function asymptotics of the two modes.  We give a direct
proof that needs neither special functions nor the exponential approach `F - ξ - δ = O(e^{-cξ})`:
1. the energy `H'² + qH²` is nonincreasing, so `H` is bounded;
2. `Z = H' + (q/(εF)) H` satisfies `Z' = -aZ - bH`, `a ~ εξ`, `b = O(ξ⁻²)`, hence `Z = O(ξ⁻³)`
   (`decay_forced`, a general comparison lemma);
3. `(H²)' ≤ -(μ₀/ξ) H² + O(ξ⁻³)` forces `H² → 0` (`tendsto_zero_of_diff_ineq`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Modes

open Nanofluid.Asymptotic Nanofluid.FarField Nanofluid.GlobalODE

/-- **Forced linear decay.** If `Z' = -aZ + f` on `[X, ∞)` with `a ≥ 1`, `a² ≥ 4a/x + 2a'` and
`|f| ≤ C/x²`, then `|Z(x)| ≤ |Z(X)| e^{-(x-X)} + 2C/(x² a(x))`. -/
lemma decay_forced {Z Z' a a' f : ℝ → ℝ} {X C : ℝ} (hX : 0 < X) (hC : 0 ≤ C)
    (hZ : ∀ x ∈ Ici X, HasDerivAt Z (Z' x) x) (hZeq : ∀ x ∈ Ici X, Z' x = -(a x * Z x) + f x)
    (ha : ∀ x ∈ Ici X, HasDerivAt a (a' x) x) (ha1 : ∀ x ∈ Ici X, 1 ≤ a x)
    (hcond : ∀ x ∈ Ici X, 4 * a x / x + 2 * a' x ≤ a x ^ 2)
    (hf : ∀ x ∈ Ici X, |f x| ≤ C / x ^ 2) :
    ∀ x ∈ Ici X, |Z x| ≤ |Z X| * exp (-(x - X)) + 2 * C / (x ^ 2 * a x) := by
  have hac : ContinuousOn a (Ici X) := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  set ae : ℝ → ℝ := fun x => a (max x X) with hae
  have haec : Continuous ae :=
    hac.comp_continuous (continuous_id.max continuous_const) (fun x => mem_Ici.mpr (le_max_right _
        _))
  set A : ℝ → ℝ := fun x => ∫ t in X..x, ae t with hA
  have hAd : ∀ x ∈ Ici X, HasDerivAt A (a x) x := fun x hx => by
    have h := (haec.integral_hasStrictDerivAt X x).hasDerivAt
    simpa [hae, max_eq_left (mem_Ici.mp hx)] using h
  set N : ℝ → ℝ := fun x => exp (A x) with hN
  have hNd : ∀ x ∈ Ici X, HasDerivAt N (N x * a x) x := fun x hx => by
    have := (hAd x hx).exp; simpa [hN, mul_comm] using this
  have hNpos : ∀ x, 0 < N x := fun x => exp_pos _
  have hN0 : N X = 1 := by simp [hN, hA]
  -- `N x ≥ e^{x - X}`
  have hNlow : ∀ x ∈ Ici X, exp (x - X) ≤ N x := by
    have hmono : MonotoneOn (fun x => A x - x) (Ici X) :=
      monotoneOn_Ici_of_hasDerivAt (g' := fun x => a x - 1)
        (fun x hx => ((hAd x hx).fun_sub (hasDerivAt_id x)).continuousAt.continuousWithinAt)
        (fun x hx => (hAd x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_sub (hasDerivAt_id x))
        (fun x hx => by linarith [ha1 x (mem_Ici.mpr (mem_Ioi.mp hx).le)])
    intro x hx
    have := hmono (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
    simp only [hA, intervalIntegral.integral_same] at this
    exact exp_le_exp.mpr (by simp only [hA]; linarith)
  -- `W = N Z` and the majorant `Φ = 2 C N/(x² a)`
  set W : ℝ → ℝ := fun x => N x * Z x with hW
  have hWd : ∀ x ∈ Ici X, HasDerivAt W (N x * f x) x := fun x hx => by
    have h := (hNd x hx).fun_mul (hZ x hx)
    refine h.congr_deriv ?_
    rw [hZeq x hx]; ring
  have hxpos : ∀ x ∈ Ici X, 0 < x := fun x hx => lt_of_lt_of_le hX hx
  set Φ : ℝ → ℝ := fun x => 2 * C * N x / (x ^ 2 * a x) with hΦ
  have hden : ∀ x ∈ Ici X, 0 < x ^ 2 * a x := fun x hx => by
    have := hxpos x hx; have := ha1 x hx; positivity
  have hΦd : ∀ x ∈ Ici X, HasDerivAt Φ
      ((2 * C * (N x * a x) * (x ^ 2 * a x) - 2 * C * N x * (2 * x * a x + x ^ 2 * a' x)) /
        (x ^ 2 * a x) ^ 2) x := fun x hx => by
    have h1 := (hNd x hx).const_mul (2 * C)
    have h2 := (hasDerivAt_pow 2 x).fun_mul (ha x hx)
    have h := h1.div h2 (hden x hx).ne'
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hΦ'ge : ∀ x ∈ Ici X, N x * C / x ^ 2 ≤
      (2 * C * (N x * a x) * (x ^ 2 * a x) - 2 * C * N x * (2 * x * a x + x ^ 2 * a' x)) /
        (x ^ 2 * a x) ^ 2 := fun x hx => by
    have hx0 := hxpos x hx
    have hNx := hNpos x
    have hc := hcond x hx
    have ha1x := ha1 x hx
    have hc' : 4 * x * a x + 2 * x ^ 2 * a' x ≤ x ^ 2 * a x ^ 2 := by
      have e : 4 * a x / x * x ^ 2 = 4 * x * a x := by field_simp
      have := mul_le_mul_of_nonneg_right hc (sq_nonneg x)
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hNC : 0 ≤ N x * C := mul_nonneg hNx.le hC
    have key : x ^ 2 * (x ^ 2 * a x ^ 2) ≤
        2 * x ^ 2 * a x ^ 2 * x ^ 2 - 2 * x ^ 2 * (2 * x * a x + x ^ 2 * a' x) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hNC
    nlinarith
  have hΦ0 : ∀ x ∈ Ici X, 0 ≤ Φ x := fun x hx => by
    simp only [hΦ]; exact div_nonneg (by have := hNpos x; positivity) (hden x hx).le
  have hm1 : MonotoneOn (fun x => Φ x - W x) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt
      (fun x hx => ((hΦd x hx).fun_sub (hWd x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hΦd x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_sub (hWd x (mem_Ici.mpr (mem_Ioi.mp
          hx).le)))
      (fun x hx => by
        have hx' := mem_Ici.mpr (mem_Ioi.mp hx).le
        have h1 := hΦ'ge x hx'
        have h2 : N x * f x ≤ N x * C / x ^ 2 := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf x hx')) (hNpos x).le
        linarith)
  have hm2 : MonotoneOn (fun x => Φ x + W x) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt
      (fun x hx => ((hΦd x hx).fun_add (hWd x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hΦd x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_add (hWd x (mem_Ici.mpr (mem_Ioi.mp
          hx).le)))
      (fun x hx => by
        have hx' := mem_Ici.mpr (mem_Ioi.mp hx).le
        have h1 := hΦ'ge x hx'
        have h2 : -(N x * C / x ^ 2) ≤ N x * f x := by
          rw [mul_div_assoc, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (f x), hf x hx']) (hNpos x).le
        linarith)
  intro x hx
  have e1 := hm1 (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
  have e2 := hm2 (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
  simp only at e1 e2
  have hWX : W X = Z X := by simp [hW, hN0]
  have hΦX := hΦ0 X (mem_Ici.mpr le_rfl)
  have hWx : |W x| ≤ |Z X| + Φ x := by
    rw [abs_le]; constructor <;> linarith [le_abs_self (Z X), neg_abs_le (Z X)]
  have hNx := hNpos x
  have hZx : |Z x| = |W x| / N x := by
    simp only [hW]; rw [abs_mul, abs_of_pos hNx]; field_simp
  rw [hZx, div_le_iff₀ hNx]
  have h3 : |Z X| * exp (-(x - X)) * N x ≥ |Z X| := by
    have hle := hNlow x hx
    have h4 : exp (-(x - X)) * exp (x - X) = 1 := by rw [← exp_add]; simp
    calc |Z X| = |Z X| * (exp (-(x - X)) * exp (x - X)) := by rw [h4, mul_one]
      _ ≤ |Z X| * (exp (-(x - X)) * N x) := by gcongr
      _ = |Z X| * exp (-(x - X)) * N x := by ring
  have h5 : 2 * C / (x ^ 2 * a x) * N x = Φ x := by simp only [hΦ]; ring
  nlinarith

/-- **Decay from a differential inequality.** If `u ≥ 0` and `u' ≤ -(μ₀/x) u + B/x³` on
`[X, ∞)` with `0 < μ₀ < 2`, then `u → 0`. -/
lemma tendsto_zero_of_diff_ineq {u u' : ℝ → ℝ} {X μ₀ B : ℝ} (hX : 0 < X) (hμ : 0 < μ₀)
    (hμ2 : μ₀ < 2) (hB : 0 ≤ B) (hu : ∀ x ∈ Ici X, HasDerivAt u (u' x) x)
    (hu0 : ∀ x ∈ Ici X, 0 ≤ u x)
    (hineq : ∀ x ∈ Ici X, u' x ≤ -(μ₀ / x) * u x + B / x ^ 3) : Tendsto u atTop (𝓝 0) := by
  have hxpos : ∀ x ∈ Ici X, 0 < x := fun x hx => lt_of_lt_of_le hX hx
  set φ : ℝ → ℝ := fun x => u x * x ^ μ₀ + B / (2 - μ₀) * x ^ (μ₀ - 2) with hφ
  have hφd : ∀ x ∈ Ici X, HasDerivAt φ (u' x * x ^ μ₀ + u x * (μ₀ * x ^ (μ₀ - 1)) +
      B / (2 - μ₀) * ((μ₀ - 2) * x ^ (μ₀ - 2 - 1))) x := fun x hx => by
    have hx0 := (hxpos x hx).ne'
    exact ((hu x hx).fun_mul (hasDerivAt_rpow_const (Or.inl hx0))).fun_add
      ((hasDerivAt_rpow_const (Or.inl hx0)).const_mul _)
  have hanti : MonotoneOn (fun x => -φ x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt (fun x hx => (hφd x
        hx).fun_neg.continuousAt.continuousWithinAt)
      (fun x hx => (hφd x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_neg) (fun x hx => ?_)
    have hx' := mem_Ici.mpr (mem_Ioi.mp hx).le
    have hx0 := hxpos x hx'
    have hp := rpow_pos_of_pos hx0 μ₀
    have e1 : x ^ (μ₀ - 1) = x ^ μ₀ / x := by rw [rpow_sub_one hx0.ne']
    have e2 : x ^ (μ₀ - 2 - 1) = x ^ μ₀ / x ^ 3 := by
      rw [show μ₀ - 2 - 1 = μ₀ - 3 by ring, rpow_sub hx0, show ((3 : ℝ)) = ((3 : ℕ):ℝ) by norm_num,
        rpow_natCast]
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right (hineq x hx') hp.le
    have e3 : B / (2 - μ₀) * ((μ₀ - 2) * (x ^ μ₀ / x ^ 3)) = -(B * x ^ μ₀ / x ^ 3) := by
      have hne : 2 - μ₀ ≠ 0 := by linarith
      field_simp; ring
    have e4 : u x * (μ₀ * (x ^ μ₀ / x)) = μ₀ / x * u x * x ^ μ₀ := by ring
    have e5 : (-(μ₀ / x) * u x + B / x ^ 3) * x ^ μ₀ = -(μ₀ / x * u x * x ^ μ₀) + B * x ^ μ₀ / x ^
        3 :=
      by ring
    rw [e3, e4]
    rw [e5] at h
    linarith
  have hbound : ∀ x ∈ Ici X, u x ≤ φ X * x ^ (-μ₀) := fun x hx => by
    have h := hanti (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
    simp only [neg_le_neg_iff] at h
    have hx0 := hxpos x hx
    have h1 : u x * x ^ μ₀ ≤ φ X := by
      have : 0 ≤ B / (2 - μ₀) * x ^ (μ₀ - 2) :=
        mul_nonneg (div_nonneg hB (by linarith)) (rpow_pos_of_pos hx0 _).le
      simp only [hφ] at h ⊢; linarith
    rw [rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hx0 _)]
    exact h1
  have hlim : Tendsto (fun x => φ X * x ^ (-μ₀)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hμ).const_mul (φ X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop X] with x hx using hu0 x hx
  · filter_upwards [eventually_ge_atTop X] with x hx using hbound x hx

/-- Pointwise bounds on the coefficients `a = εF - q/(εF)`, `a'` and `b` of the first-order
equation for `Z = H' + (q/(εF))H` (Proposition 2(a)). -/
private lemma flat_coeff_bounds {ε q x Fx F'x : ℝ} (hε : 0 < ε) (hq : 0 < q) (hx0 : 0 < x)
    (h1 : x / 2 < Fx) (h3 : 1 / 2 < F'x) (h4 : F'x < 2)
    (g1 : 8 * q / ε ^ 2 ≤ x ^ 2) (g3 : 4 / ε ≤ x) :
    ε * x / 4 ≤ ε * Fx - q / (ε * Fx) ∧
      ε * F'x + q * (ε * F'x) / (ε * Fx) ^ 2 ≤ 3 * ε ∧ 1 ≤ ε * Fx - q / (ε * Fx) ∧
      0 ≤ q ^ 2 / (ε ^ 2 * Fx ^ 2) + q * F'x / (ε * Fx ^ 2) ∧
      q ^ 2 / (ε ^ 2 * Fx ^ 2) + q * F'x / (ε * Fx ^ 2) ≤
        4 * q ^ 2 / ε ^ 2 / x ^ 2 + 8 * q / ε / x ^ 2 := by
  have hF0 : 0 < Fx := by linarith
  have hF'0 : 0 < F'x := by linarith
  -- `q/(εF) ≤ 2q/(εx) ≤ εx/4`
  have hqF : q / (ε * Fx) ≤ 2 * q / (ε * x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hq hε) (by linarith : 0 < 2 * Fx - x)]
  have hqx : 2 * q / (ε * x) ≤ ε * x / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp g1
    nlinarith
  have ha1 : ε * x / 4 ≤ ε * Fx - q / (ε * Fx) := by nlinarith
  refine ⟨ha1, ?_, ?_, by positivity, ?_⟩
  · -- `a' ≤ 2ε + 8q/(εx²) ≤ 3ε`
    have hF2 : (x / 2) ^ 2 ≤ Fx ^ 2 := by nlinarith
    have e : q * (ε * F'x) / (ε * Fx) ^ 2 = q * F'x / (ε * Fx ^ 2) := by
      field_simp
    rw [e]
    have hb1 : q * F'x / (ε * Fx ^ 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp g1
      nlinarith
    nlinarith
  · have := (div_le_iff₀ hε).mp g3; nlinarith
  · have hF2 : x ^ 2 / 4 ≤ Fx ^ 2 := by nlinarith
    have hb1 : q ^ 2 / (ε ^ 2 * Fx ^ 2) ≤ 4 * q ^ 2 / ε ^ 2 / x ^ 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hF2' : x ^ 2 ≤ 4 * Fx ^ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hF2' (by positivity : (0 : ℝ) ≤ q ^ 2 * ε ^ 2)]
    have hb2 : q * F'x / (ε * Fx ^ 2) ≤ 8 * q / ε / x ^ 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hF2' : x ^ 2 ≤ 4 * Fx ^ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hF2' (by positivity : (0 : ℝ) ≤ q * ε),
        mul_le_mul_of_nonneg_right h4.le (by positivity : (0 : ℝ) ≤ q * ε * x ^ 2)]
    exact add_le_add hb1 hb2

/-- **Proposition 2(a), decay.** If `F/ξ → 1`, `F' → 1` and `ε, q > 0`, every solution of the flat
equation `H'' + εF H' + qH = 0` tends to zero. (The paper's exponential approach
`|r| + |r'| ≤ Ke^{-cξ}` is not needed for this conclusion.) -/
theorem prop2a_tendsto {F F' H H' H'' : ℝ → ℝ} {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1)) (hF'lim : Tendsto F' atTop (𝓝 1))
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), H'' x + ε * F x * H' x + q * H x = 0) :
    Tendsto H atTop (𝓝 0) := by
  -- base point
  set Xc := 1 + 4 / ε + 8 * q / ε ^ 2 + 200 / ε with hXc
  have hXc1 : 1 ≤ Xc := by have : 0 ≤ 4 / ε + 8 * q / ε ^ 2 + 200 / ε := by positivity
                           linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((hFlin.eventually (Ioo_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num))).and
      (hF'lim.eventually (Ioo_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)
        (show (1 : ℝ) < 2 by norm_num))))
  set X := max X₀ Xc with hXdef
  have hXXc : Xc ≤ X := le_max_right _ _
  have hX1 : 1 ≤ X := hXc1.trans hXXc
  have hXpos : 0 < X := by linarith
  have hin : ∀ x ∈ Ici X, x ∈ Ioi (0 : ℝ) := fun x hx => mem_Ioi.mpr (by linarith [mem_Ici.mp hx])
  have hpt : ∀ x ∈ Ici X, x / 2 < F x ∧ F x < 2 * x ∧ 1 / 2 < F' x ∧ F' x < 2 := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hX₀ x ((le_max_left _ _).trans hx)
    have hx0 : 0 < x := hin x hx
    rw [lt_div_iff₀ hx0] at h1
    rw [div_lt_iff₀ hx0] at h2
    exact ⟨by linarith, by linarith, h3, h4⟩
  have hbig : ∀ x ∈ Ici X, 8 * q / ε ^ 2 ≤ x ^ 2 ∧ 200 / ε ≤ x ^ 2 ∧ 4 / ε ≤ x := by
    intro x hx
    have hx := mem_Ici.mp hx
    have hxXc : Xc ≤ x := hXXc.trans hx
    have h1 : 1 ≤ x := hXc1.trans hxXc
    have hxx : x ≤ x ^ 2 := by nlinarith
    have h8 : 0 ≤ 8 * q / ε ^ 2 := by positivity
    have h200 : 0 ≤ 200 / ε := by positivity
    have h4 : 0 ≤ 4 / ε := by positivity
    refine ⟨by linarith, by linarith, by linarith⟩
  -- 1. energy bound
  set E : ℝ → ℝ := fun x => H' x * H' x + q * (H x * H x) with hE
  have hEd : ∀ x ∈ Ici X, HasDerivAt E (-(2 * ε * F x * (H' x * H' x))) x := fun x hx => by
    have h := ((hH' x (hin x hx)).fun_mul (hH' x (hin x hx))).fun_add
      (((hH x (hin x hx)).fun_mul (hH x (hin x hx))).const_mul q)
    refine h.congr_deriv ?_
    have : H'' x = -(ε * F x * H' x) - q * H x := by linarith [hode x (hin x hx)]
    rw [this]; ring
  have hEanti : MonotoneOn (fun x => -E x) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt (fun x hx => (hEd x hx).fun_neg.continuousAt.continuousWithinAt)
      (fun x hx => (hEd x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_neg)
      (fun x hx => by
        have := (hpt x (mem_Ici.mpr (mem_Ioi.mp hx).le)).1
        have hx0 : 0 < x := hin x (mem_Ici.mpr (mem_Ioi.mp hx).le)
        have : 0 ≤ F x := by linarith
        have := mul_self_nonneg (H' x)
        simp only [neg_neg]; positivity)
  set M := √(E X / q) with hM
  have hHM : ∀ x ∈ Ici X, |H x| ≤ M := fun x hx => by
    have h := hEanti (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
    simp only [neg_le_neg_iff] at h
    apply abs_le_sqrt
    rw [le_div_iff₀ hq]
    simp only [hE] at h
    nlinarith [mul_self_nonneg (H' x), sq (H x)]
  have hM0 : 0 ≤ M := sqrt_nonneg _
  -- 2. the combination `Z`
  set c : ℝ → ℝ := fun x => q / (ε * F x) with hc
  set Z : ℝ → ℝ := fun x => H' x + c x * H x with hZ
  set a : ℝ → ℝ := fun x => ε * F x - q / (ε * F x) with ha
  set a' : ℝ → ℝ := fun x => ε * F' x + q * (ε * F' x) / (ε * F x) ^ 2 with ha'
  set b : ℝ → ℝ := fun x => q ^ 2 / (ε ^ 2 * F x ^ 2) + q * F' x / (ε * F x ^ 2) with hb
  have hFpos : ∀ x ∈ Ici X, 0 < F x := fun x hx => by
    have := (hpt x hx).1; have := hin x hx; simp only [mem_Ioi] at this; linarith
  have hZd : ∀ x ∈ Ici X, HasDerivAt Z (-(a x * Z x) + -(b x * H x)) x := fun x hx => by
    have hF0 := (hFpos x hx).ne'
    have h := (hH' x (hin x hx)).fun_add (((hasDerivAt_const x q).div
      ((hF x (hin x hx)).const_mul ε) (mul_ne_zero hε.ne' hF0)).fun_mul (hH x (hin x hx)))
    refine h.congr_deriv ?_
    have : H'' x = -(ε * F x * H' x) - q * H x := by linarith [hode x (hin x hx)]
    rw [this]
    simp only [ha, hb, hZ, hc, Pi.div_apply]
    field_simp
    ring
  have had : ∀ x ∈ Ici X, HasDerivAt a (a' x) x := fun x hx => by
    have hF0 := (hFpos x hx).ne'
    have h := ((hF x (hin x hx)).const_mul ε).fun_sub ((hasDerivAt_const x q).div
      ((hF x (hin x hx)).const_mul ε) (mul_ne_zero hε.ne' hF0))
    refine h.congr_deriv ?_
    simp only [ha']; ring
  -- bounds on `a`, `a'`, `b`
  have habnd : ∀ x ∈ Ici X, ε * x / 4 ≤ a x ∧ a' x ≤ 3 * ε ∧ 1 ≤ a x ∧
      |b x * H x| ≤ M * (4 * q ^ 2 / ε ^ 2 + 8 * q / ε) / x ^ 2 := by
    intro x hx
    obtain ⟨h1, -, h3, h4⟩ := hpt x hx
    obtain ⟨g1, -, g3⟩ := hbig x hx
    obtain ⟨k1, k2, k3, hb0, hbb⟩ := flat_coeff_bounds hε hq (hin x hx) h1 h3 h4 g1 g3
    refine ⟨k1, k2, k3, ?_⟩
    have hb0' : 0 ≤ b x := hb0
    rw [abs_mul, abs_of_nonneg hb0']
    calc b x * |H x| ≤ (4 * q ^ 2 / ε ^ 2 / x ^ 2 + 8 * q / ε / x ^ 2) * M :=
          mul_le_mul hbb (hHM x hx) (abs_nonneg _) (by positivity)
      _ = M * (4 * q ^ 2 / ε ^ 2 + 8 * q / ε) / x ^ 2 := by ring
  set C := M * (4 * q ^ 2 / ε ^ 2 + 8 * q / ε) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hZbound := decay_forced (Z := Z) (a := a) (a' := a') (f := fun x => -(b x * H x))
    (C := C) hXpos hC0 hZd (fun _ _ => rfl) had (fun x hx => (habnd x hx).2.2.1)
    (fun x hx => by
      obtain ⟨h1, h2, h3, -⟩ := habnd x hx
      obtain ⟨-, g2, -⟩ := hbig x hx
      have hx0 : 0 < x := hin x hx
      have e : 4 * a x / x ≤ a x * (ε * x / 4) / 2 := by
        rw [div_le_iff₀ hx0]
        have := (div_le_iff₀ hε).mp g2
        nlinarith
      have e2 : 6 * ε ≤ a x * (ε * x / 4) / 2 := by
        have h5 : ε * x / 4 * (ε * x / 4) ≤ a x * (ε * x / 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have := (div_le_iff₀ hε).mp g2
        nlinarith
      have e3 : a x * (ε * x / 4) ≤ a x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith)
    (fun x hx => by rw [abs_neg]; exact (habnd x hx).2.2.2)
  -- `|Z| ≤ K/x³` eventually
  set K := 8 * C / ε + 1 with hKdef
  have hZK : ∀ᶠ x in atTop, |Z x| ≤ K / x ^ 3 := by
    have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul (|Z X| * exp X)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds one_pos), eventually_ge_atTop X] with x hx1 hxX
    have hxI : x ∈ Ici X := mem_Ici.mpr hxX
    have hx0 : 0 < x := hin x hxI
    have h := hZbound x hxI
    obtain ⟨h1, -, h3, -⟩ := habnd x hxI
    have e1 : |Z X| * exp (-(x - X)) ≤ 1 / x ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : |Z X| * exp (-(x - X)) * x ^ 3 = |Z X| * exp X * (x ^ 3 * exp (-x)) := by
        rw [show -(x - X) = X + -x by ring, exp_add]; ring
      linarith
    have e2 : 2 * C / (x ^ 2 * a x) ≤ 8 * C / ε / x ^ 3 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hC0 (pow_pos hx0 3).le]
    calc |Z x| ≤ |Z X| * exp (-(x - X)) + 2 * C / (x ^ 2 * a x) := h
      _ ≤ 1 / x ^ 3 + 8 * C / ε / x ^ 3 := add_le_add e1 e2
      _ = K / x ^ 3 := by rw [hKdef]; ring
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hZK
  set Y := max X₂ X with hY
  have hYX : X ≤ Y := le_max_right _ _
  have hinY : ∀ x ∈ Ici Y, x ∈ Ici X := fun x hx => mem_Ici.mpr (hYX.trans hx)
  -- 3. differential inequality for `H²`
  set μ₀ := min (q / (2 * ε)) (1 / 2) with hμ₀
  have hμ₀pos : 0 < μ₀ := lt_min (by positivity) (by norm_num)
  have hμ₀2 : μ₀ < 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hu := tendsto_zero_of_diff_ineq (u := fun x => H x * H x)
    (u' := fun x => H' x * H x + H x * H' x) (X := Y) (μ₀ := μ₀) (B := 2 * M * K)
    (by linarith) hμ₀pos hμ₀2 (by positivity)
    (fun x hx => (hH x (hin x (hinY x hx))).fun_mul (hH x (hin x (hinY x hx))))
    (fun x _ => mul_self_nonneg _)
    (fun x hx => by
      have hxX := hinY x hx
      have hx0 : 0 < x := hin x hxX
      obtain ⟨h1, h2, -, -⟩ := hpt x hxX
      have hZx := hX₂ x ((le_max_left _ _).trans hx)
      have hHx := hHM x hxX
      have hF0 := hFpos x hxX
      -- `H' = Z - cH`
      have e : H' x * H x + H x * H' x = -(2 * c x) * (H x * H x) + 2 * (H x * Z x) := by
        simp only [hZ]; ring
      rw [e]
      have hcx : μ₀ / x ≤ c x := by
        simp only [hc]
        rw [div_le_div_iff₀ hx0 (by positivity)]
        have := min_le_left (q / (2 * ε)) (1 / 2)
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
      have hHZ : 2 * (H x * Z x) ≤ 2 * M * K / x ^ 3 := by
        have : |H x * Z x| ≤ M * (K / x ^ 3) := by
          rw [abs_mul]; exact mul_le_mul hHx hZx (abs_nonneg _) hM0
        have := (le_abs_self (H x * Z x)).trans this
        rw [mul_div_assoc]; linarith
      have hHH := mul_self_nonneg (H x)
      have : -(2 * c x) * (H x * H x) ≤ -(μ₀ / x) * (H x * H x) := by
        have h2c : μ₀ / x ≤ 2 * c x := by
          have : 0 ≤ c x := by simp only [hc]; positivity
          linarith
        nlinarith
      linarith)
  -- conclude `H → 0`
  have habs : Tendsto (fun x => |H x|) atTop (𝓝 0) := by
    have := (continuous_sqrt.tendsto 0).comp hu
    simp only [sqrt_zero, Function.comp_def] at this
    exact this.congr fun x => by rw [← sq, sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_abs_tendsto_zero H).mpr habs

/-- **Proposition 2(a), non-uniqueness (flat stagnation flow).** If moreover `F` is continuous on
`[0, ∞)`, then for every `N ∈ ℝ` there is a solution with `H(0) = 1`, `H(∞) = 0` and
`-D H'(0) = N`. -/
theorem prop2a_family {F F' : ℝ → ℝ} {ε q D : ℝ} (hε : 0 < ε) (hq : 0 < q) (hD : 0 < D)
    (hFc : ContinuousOn F (Ici 0)) (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1)) (hF'lim : Tendsto F' atTop (𝓝 1)) (N : ℝ) :
    ∃ H H' H'' : ℝ → ℝ, H 0 = 1 ∧ HasDerivWithinAt H (H' 0) (Ici 0) 0 ∧ -D * H' 0 = N ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x ∧ HasDerivAt H' (H'' x) x ∧
        H'' x + ε * F x * H' x + q * H x = 0) ∧
      Tendsto H atTop (𝓝 0) := by
  obtain ⟨H, H', hH0, hH'0, hsol⟩ :=
    exists_linear_second_order (p := fun t => ε * F t) (q := fun _ => q) (a := 0)
      (continuousOn_const.mul hFc) continuousOn_const 1 (-N / D)
  have hsol' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x ∧
      HasDerivAt H' (-(ε * F x * H' x) - q * H x) x ∧
      -(ε * F x * H' x) - q * H x + ε * F x * H' x + q * H x = 0 := fun x hx =>
    ⟨(hsol x (mem_Ici.mpr (mem_Ioi.mp hx).le)).1.hasDerivAt (Ici_mem_nhds hx),
      (hsol x (mem_Ici.mpr (mem_Ioi.mp hx).le)).2.hasDerivAt (Ici_mem_nhds hx), by ring⟩
  refine ⟨H, H', fun x => -(ε * F x * H' x) - q * H x, hH0, (hsol 0 (mem_Ici.mpr le_rfl)).1,
    by rw [hH'0]; field_simp, hsol', ?_⟩
  exact prop2a_tendsto hε hq hF hFlin hF'lim (fun x hx => (hsol' x hx).1)
    (fun x hx => (hsol' x hx).2.1) (fun x hx => (hsol' x hx).2.2)

end Nanofluid.Modes
