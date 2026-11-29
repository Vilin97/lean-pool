/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.FarField

/-!
Formalization of `paper/main.tex`, Appendix A: Lemma 2 (growth bound) and Proposition 2(c)
(curved stagnation flow with a temperature-proportional source: every solution decays).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Modes

open Nanofluid.Asymptotic Nanofluid.FarField

/-- Core estimate: if `w'' = m w` and eventually `|λ² + m| ≤ 2Kλ` (`λ > 0`, `K ≥ 0`), then
`|w| + |w'| = O(e^{Kξ})`. -/
theorem growth_core {w w' w'' m : ℝ → ℝ} {lam K X₀ : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K)
    (hw : ∀ x ∈ Ioi X₀, HasDerivAt w (w' x) x) (hw' : ∀ x ∈ Ioi X₀, HasDerivAt w' (w'' x) x)
    (hode : ∀ x ∈ Ioi X₀, w'' x = m x * w x)
    (hm : ∀ᶠ x in atTop, |lam ^ 2 + m x| ≤ 2 * K * lam) :
    (fun x => |w x| + |w' x|) =O[atTop] fun x => exp (K * x) := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hm
  set X := max X₁ (X₀ + 1) with hXdef
  have hXX₀ : X₀ < X := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hin : ∀ x, X ≤ x → x ∈ Ioi X₀ := fun x hx => mem_Ioi.mpr (hXX₀.trans_le hx)
  set N : ℝ → ℝ := fun x => lam ^ 2 * w x ^ 2 + w' x ^ 2 with hN
  have hNd : ∀ x, X ≤ x → HasDerivAt N (2 * (lam ^ 2 + m x) * (w x * w' x)) x := by
    intro x hx
    have h1 := ((hw x (hin x hx)).pow 2).const_mul (lam ^ 2)
    have h2 := (hw' x (hin x hx)).pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    rw [hode x (hin x hx)]
    push_cast
    ring
  have hN0 : ∀ x, 0 ≤ N x := fun x => by positivity
  -- `N e^{-2Kx}` is nonincreasing beyond `X`
  have hanti : AntitoneOn (fun x => N x * exp (-(2 * K * x))) (Ici X) := by
    have hmono : MonotoneOn (fun x => -(N x * exp (-(2 * K * x)))) (Ici X) := by
      refine monotoneOn_Ici_of_hasDerivAt
        (g' := fun x => -(2 * (lam ^ 2 + m x) * (w x * w' x) * exp (-(2 * K * x)) +
          N x * (exp (-(2 * K * x)) * -(2 * K))))
        (fun x hx => ((hNd x hx).continuousAt.mul (by fun_prop)).neg.continuousWithinAt)
        (fun x hx => by
          have h := (hNd x (le_of_lt hx)).fun_mul
            ((((hasDerivAt_id x).const_mul (2 * K)).fun_neg).exp)
          refine h.fun_neg.congr_deriv ?_
          simp only [id]; ring)
        (fun x hx => ?_)
      have hb := hX₁ x ((le_max_left _ _).trans (le_of_lt hx))
      have hww : 2 * lam * |w x * w' x| ≤ N x := by
        rw [abs_mul]
        nlinarith [sq_nonneg (lam * |w x| - |w' x|), sq_abs (w x), sq_abs (w' x),
          abs_nonneg (w x), abs_nonneg (w' x)]
      have hN'le : 2 * (lam ^ 2 + m x) * (w x * w' x) ≤ 2 * K * N x := by
        have : |2 * (lam ^ 2 + m x) * (w x * w' x)| ≤ 2 * K * N x := by
          rw [abs_mul, abs_mul, abs_two]
          calc 2 * |lam ^ 2 + m x| * |w x * w' x| ≤ 2 * (2 * K * lam) * |w x * w' x| := by
                gcongr
            _ = 2 * K * (2 * lam * |w x * w' x|) := by ring
            _ ≤ 2 * K * N x := by gcongr
        exact (le_abs_self _).trans this
      have he := exp_pos (-(2 * K * x))
      nlinarith
    intro a ha b hb hab
    have := hmono ha hb hab
    simp only at this
    linarith
  -- conclude
  refine IsBigO.of_bound ((1 + 1 / lam) * √(N X * exp (-(2 * K * X)))) ?_
  filter_upwards [eventually_ge_atTop X] with x hx
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only at h1
  have hNx : N x ≤ N X * exp (-(2 * K * X)) * exp (2 * K * x) := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (2 * K * x)).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  have hsq : √(N x) ≤ √(N X * exp (-(2 * K * X))) * exp (K * x) := by
    rw [show exp (K * x) = √(exp (2 * K * x)) by
      rw [show 2 * K * x = 2 * (K * x) by ring, ← sqrt_sq (exp_pos (K * x)).le, ← exp_nat_mul]
      norm_num]
    rw [← sqrt_mul (mul_nonneg (hN0 X) (exp_pos _).le)]
    exact sqrt_le_sqrt hNx
  have hw1 : |w x| ≤ √(N x) / lam := by
    rw [le_div_iff₀ hlam, ← abs_of_pos hlam, ← abs_mul, ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (w' x)])
  have hw2 : |w' x| ≤ √(N x) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (w x), sq_nonneg lam])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (exp_pos _)]
  calc |w x| + |w' x| ≤ √(N x) / lam + √(N x) := add_le_add hw1 hw2
    _ = (1 + 1 / lam) * √(N x) := by ring
    _ ≤ (1 + 1 / lam) * (√(N X * exp (-(2 * K * X))) * exp (K * x)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- **Lemma 2 (growth bound).** If `w'' = m(ξ) w` with `m → m∞ ∈ ℝ` (`mInf` below), then for every
    `η > 0`,
`|w| + |w'| = O(e^{(√(m∞⁺) + η) ξ})`. (Continuity of `m` is not needed.) -/
theorem growth_bound {w w' w'' m : ℝ → ℝ} {mInf X₀ η : ℝ} (hη : 0 < η)
    (hw : ∀ x ∈ Ioi X₀, HasDerivAt w (w' x) x) (hw' : ∀ x ∈ Ioi X₀, HasDerivAt w' (w'' x) x)
    (hode : ∀ x ∈ Ioi X₀, w'' x = m x * w x) (hm : Tendsto m atTop (𝓝 mInf)) :
    (fun x => |w x| + |w' x|) =O[atTop] fun x => exp ((√(max mInf 0) + η) * x) := by
  rcases le_or_gt 0 mInf with h | h
  · -- `λ = √mInf + η`, `K = λ`
    set lam := √mInf + η
    have hlam : 0 < lam := by positivity
    have hsq : √mInf ^ 2 = mInf := sq_sqrt h
    have hlt : lam ^ 2 + mInf < 2 * lam * lam := by
      have : mInf < lam ^ 2 := by nlinarith [sqrt_nonneg mInf]
      nlinarith
    have hev : ∀ᶠ x in atTop, |lam ^ 2 + m x| ≤ 2 * lam * lam := by
      have h1 : ∀ᶠ x in atTop, lam ^ 2 + m x < 2 * lam * lam :=
        ((hm.const_add (lam ^ 2)).eventually (gt_mem_nhds hlt))
      have h2 : ∀ᶠ x in atTop, -(2 * lam * lam) < lam ^ 2 + m x :=
        ((hm.const_add (lam ^ 2)).eventually (lt_mem_nhds (by nlinarith)))
      filter_upwards [h1, h2] with x h1 h2
      exact abs_le.mpr ⟨h2.le, h1.le⟩
    have := growth_core hlam hlam.le hw hw' hode hev
    simpa [max_eq_left h] using this
  · -- `λ = √(-mInf)`, `K = η`
    set lam := √(-mInf)
    have hlam : 0 < lam := sqrt_pos.mpr (by linarith)
    have hsq : lam ^ 2 = -mInf := sq_sqrt (by linarith)
    have hev : ∀ᶠ x in atTop, |lam ^ 2 + m x| ≤ 2 * η * lam := by
      have : Tendsto (fun x => lam ^ 2 + m x) atTop (𝓝 0) := by
        have := hm.const_add (lam ^ 2)
        rwa [show lam ^ 2 + mInf = 0 by rw [hsq]; ring] at this
      filter_upwards [this.eventually (Metric.closedBall_mem_nhds 0
        (show 0 < 2 * η * lam by positivity))] with x hx
      simpa [Real.dist_eq] using hx
    have := growth_core hlam hη.le hw hw' hode hev
    simpa [max_eq_right h.le] using this

/-- `√(max a 0) = √a` (so `√(m∞⁺)` is the real part of the complex square root). -/
lemma sqrt_max_zero (a : ℝ) : √(max a 0) = √a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, sqrt_zero, sqrt_eq_zero'.mpr h]
  · rw [max_eq_left h]

/-- **Proposition 2(c) (curved stagnation flow).** Let `ε, κ, q > 0` and let `F` be
differentiable with `F/ξ → 1`, `F' → 1`. Every solution of `H'' + ((1 + εκF)/R) H' + q H = 0`
satisfies, for every `η > 0`, `|H| + |H'| = O(e^{-(σ-η)ξ})` with
`σ = εκ/2 - Re √(ε²κ²/4 - q) > 0`; in particular every solution tends to zero.
(`Real.sqrt` of a negative number is `0`, the real part of the complex root.) -/
theorem prop2c {F F' H H' H'' : ℝ → ℝ} {ε κ q η : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hq : 0 < q)
    (hη : 0 < η)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hFlin : Tendsto (fun x => F x / x) atTop (𝓝 1)) (hF'lim : Tendsto F' atTop (𝓝 1))
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), H'' x + (1 + ε * κ * F x) / (x + κ) * H' x + q * H x = 0) :
    0 < ε * κ / 2 - √(ε ^ 2 * κ ^ 2 / 4 - q) ∧
    (fun x => |H x| + |H' x|) =O[atTop]
      fun x => exp (-((ε * κ / 2 - √(ε ^ 2 * κ ^ 2 / 4 - q)) - η) * x) := by
  have hεκ : 0 < ε * κ := mul_pos hε hκ
  -- `σ > 0`
  have hσ : 0 < ε * κ / 2 - √(ε ^ 2 * κ ^ 2 / 4 - q) := by
    have : √(ε ^ 2 * κ ^ 2 / 4 - q) < ε * κ / 2 := by
      rcases le_total (ε ^ 2 * κ ^ 2 / 4 - q) 0 with h | h
      · rw [sqrt_eq_zero'.mpr h]; positivity
      · rw [show ε * κ / 2 = √((ε * κ / 2) ^ 2) from (sqrt_sq (by positivity)).symm]
        exact sqrt_lt_sqrt h (by nlinarith)
    linarith
  refine ⟨hσ, ?_⟩
  -- the drift coefficient `p = (1 + εκF)/R` and its derivative
  set p : ℝ → ℝ := fun x => (1 + ε * κ * F x) / (x + κ) with hpdef
  set p' : ℝ → ℝ := fun x =>
    ((0 + ε * κ * F' x) * (x + κ) - (1 + ε * κ * F x) * 1) / (x + κ) ^ 2 with hp'def
  have hRpos : ∀ x ∈ Ioi (0 : ℝ), 0 < x + κ := fun x hx => by
    have := mem_Ioi.mp hx; linarith
  have hpd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt p (p' x) x := fun x hx =>
    ((hasDerivAt_const x (1 : ℝ)).fun_add ((hF x hx).const_mul (ε * κ))).div
      ((hasDerivAt_id x).add_const κ) (hRpos x hx).ne'
  have hFR := tendsto_div_add (κ := κ) hFlin
  have hinvR : Tendsto (fun x : ℝ => (x + κ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ κ tendsto_id)
  have hplim : Tendsto p atTop (𝓝 (ε * κ)) := by
    have := hinvR.add (hFR.const_mul (ε * κ))
    rw [zero_add, mul_one] at this
    refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
    have := (hRpos x hx).ne'
    simp only [hpdef]; field_simp
  have hp'lim : Tendsto p' atTop (𝓝 0) := by
    have := ((hF'lim.const_mul (ε * κ)).mul hinvR).sub (hplim.mul hinvR)
    rw [mul_zero, mul_zero, sub_zero] at this
    refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
    have := (hRpos x hx).ne'
    simp only [hp'def, hpdef]; field_simp; ring
  -- integrating factor `Ψ = ½ ∫₁ˣ p`, built from a continuous extension of `p`
  have hpc : ContinuousOn p (Ici 1) := fun x hx =>
    (hpd x (mem_Ioi.mpr (by linarith [mem_Ici.mp hx]))).continuousAt.continuousWithinAt
  set pe : ℝ → ℝ := fun x => p (max x 1) with hpe
  have hpec : Continuous pe :=
    hpc.comp_continuous (continuous_id.max continuous_const)
      (fun x => mem_Ici.mpr (le_max_right _ _))
  set Ψ : ℝ → ℝ := fun x => (∫ t in (1 : ℝ)..x, pe t) / 2 with hΨdef
  have hΨd : ∀ x, 1 ≤ x → HasDerivAt Ψ (p x / 2) x := fun x hx => by
    have := ((hpec.integral_hasStrictDerivAt 1 x).hasDerivAt).div_const 2
    have e : pe x = p x := by simp only [hpe, max_eq_left hx]
    rw [e] at this
    exact this
  -- the Liouville transform `w = e^Ψ H` solves `w'' = m w`
  set w : ℝ → ℝ := fun x => exp (Ψ x) * H x with hwdef
  set w' : ℝ → ℝ := fun x => exp (Ψ x) * (H' x + p x * H x / 2) with hw'def
  set m : ℝ → ℝ := fun x => p x ^ 2 / 4 + p' x / 2 - q with hmdef
  have hin1 : ∀ x ∈ Ioi (1 : ℝ), x ∈ Ioi (0 : ℝ) := fun x hx =>
    mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
  have hwd : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt w (w' x) x := fun x hx => by
    have h := ((hΨd x (le_of_lt hx)).exp).fun_mul (hH x (hin1 x hx))
    refine h.congr_deriv ?_
    simp only [hw'def]; ring
  have hw'd : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt w' (m x * w x) x := fun x hx => by
    have h1 := (hH' x (hin1 x hx)).fun_add
      (((hpd x (hin1 x hx)).fun_mul (hH x (hin1 x hx))).div_const 2)
    have h := ((hΨd x (le_of_lt hx)).exp).fun_mul h1
    refine h.congr_deriv ?_
    have hH'' : H'' x = -(p x * H' x) - q * H x := by
      have := hode x (hin1 x hx)
      simp only [hpdef]
      linarith
    rw [hH'']
    simp only [hmdef, hwdef]
    ring
  have hmlim : Tendsto m atTop (𝓝 (ε ^ 2 * κ ^ 2 / 4 - q)) := by
    have := (((hplim.pow 2).div_const 4).add (hp'lim.div_const 2)).sub_const q
    rw [zero_div, add_zero, mul_pow] at this
    exact this
  have hgrowth := growth_bound (w := w) (w' := w') (w'' := fun x => m x * w x) (m := m)
    (X₀ := 1) (η := η / 2) (half_pos hη) hwd hw'd (fun _ _ => rfl) hmlim
  rw [sqrt_max_zero] at hgrowth
  -- eventual bounds on `p` and a lower bound on `Ψ`
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (((hplim.eventually (lt_mem_nhds (show ε * κ - η / 2 < ε * κ by linarith))).and
      (hplim.eventually (gt_mem_nhds (show ε * κ < 2 * ε * κ by linarith)))).and
      (hplim.eventually (lt_mem_nhds hεκ)))
  set X := max X₁ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hΨmono : MonotoneOn (fun x => Ψ x - (ε * κ - η / 2) / 2 * x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt (g' := fun x => p x / 2 - (ε * κ - η / 2) / 2 * 1)
      (fun x hx => ((hΨd x (by linarith [mem_Ici.mp hx])).fun_sub
        ((hasDerivAt_id x).const_mul _)).continuousAt.continuousWithinAt)
      (fun x hx => (hΨd x (by linarith [mem_Ioi.mp hx])).fun_sub
        ((hasDerivAt_id x).const_mul _))
      (fun x hx => ?_)
    have := (hX₁ x ((le_max_left _ _).trans (le_of_lt hx))).1.1
    linarith
  obtain ⟨C, hC⟩ := hgrowth.bound
  set a := √(ε ^ 2 * κ ^ 2 / 4 - q) + η / 2 with hadef
  set A := exp (-(Ψ X - (ε * κ - η / 2) / 2 * X)) with hAdef
  refine IsBigO.of_bound ((1 + ε * κ) * A * C) ?_
  filter_upwards [hC, eventually_ge_atTop X] with x hx hxX
  have hΨx : Ψ X - (ε * κ - η / 2) / 2 * X ≤ Ψ x - (ε * κ - η / 2) / 2 * x :=
    hΨmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxX) hxX
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hX₁ x ((le_max_left _ _).trans hxX)
  have hpabs : |p x| ≤ 2 * ε * κ := abs_le.mpr ⟨by linarith, hp2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    abs_of_nonneg (by positivity)] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    abs_of_nonneg (by positivity)]
  -- `H = e^{-Ψ} w`, `H' = e^{-Ψ}(w' - p w/2)`
  have hHw : H x = exp (-Ψ x) * w x := by
    simp only [hwdef]; rw [← mul_assoc, ← exp_add]; simp
  have hH'w : H' x = exp (-Ψ x) * (w' x - p x * w x / 2) := by
    simp only [hwdef, hw'def]
    rw [show exp (Ψ x) * (H' x + p x * H x / 2) - p x * (exp (Ψ x) * H x) / 2 =
      exp (Ψ x) * H' x by ring, ← mul_assoc, ← exp_add]
    simp
  have hE : exp (-Ψ x) ≤ A * exp (-((ε * κ - η / 2) / 2) * x) := by
    rw [hAdef, ← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hsum : |H x| + |H' x| ≤ (1 + ε * κ) * exp (-Ψ x) * (|w x| + |w' x|) := by
    rw [hHw, hH'w, abs_mul (exp (-Ψ x)) (w x), abs_mul (exp (-Ψ x)) (w' x - p x * w x / 2),
      abs_of_pos (exp_pos (-Ψ x))]
    have h3 : |w' x - p x * w x / 2| ≤ |w' x| + ε * κ * |w x| := by
      calc |w' x - p x * w x / 2| ≤ |w' x| + |p x * w x / 2| := abs_sub _ _
        _ = |w' x| + |p x| * |w x| / 2 := by simp [abs_div, abs_mul]
        _ ≤ |w' x| + 2 * ε * κ * |w x| / 2 := by gcongr
        _ = |w' x| + ε * κ * |w x| := by ring
    have he := exp_pos (-Ψ x)
    have h4 := mul_le_mul_of_nonneg_left h3 he.le
    have h5 : 0 ≤ ε * κ * exp (-Ψ x) * |w' x| := by positivity
    calc exp (-Ψ x) * |w x| + exp (-Ψ x) * |w' x - p x * w x / 2|
        ≤ exp (-Ψ x) * |w x| + exp (-Ψ x) * (|w' x| + ε * κ * |w x|) := by linarith
      _ = (1 + ε * κ) * exp (-Ψ x) * (|w x| + |w' x|) - ε * κ * exp (-Ψ x) * |w' x| := by
          ring
      _ ≤ (1 + ε * κ) * exp (-Ψ x) * (|w x| + |w' x|) := by linarith
  have hexp : exp (-((ε * κ - η / 2) / 2) * x) * exp (a * x) ≤
      exp (-((ε * κ / 2 - √(ε ^ 2 * κ ^ 2 / 4 - q)) - η) * x) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    rw [hadef]; nlinarith
  have hC0 : 0 ≤ C := by
    by_contra h; push Not at h
    have := lt_of_le_of_lt hx (mul_neg_of_neg_of_pos h (exp_pos _))
    linarith [abs_nonneg (w x), abs_nonneg (w' x)]
  calc |H x| + |H' x| ≤ (1 + ε * κ) * exp (-Ψ x) * (|w x| + |w' x|) := hsum
    _ ≤ (1 + ε * κ) * (A * exp (-((ε * κ - η / 2) / 2) * x)) * (C * exp (a * x)) := by
        gcongr
    _ = (1 + ε * κ) * A * C * (exp (-((ε * κ - η / 2) / 2) * x) * exp (a * x)) := by ring
    _ ≤ (1 + ε * κ) * A * C * exp (-((ε * κ / 2 - √(ε ^ 2 * κ ^ 2 / 4 - q)) - η) * x) := by
        gcongr

end Nanofluid.Modes
