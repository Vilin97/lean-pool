/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.Upstream.Sturm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov's inequality

* `ODE.lyapunov_inequality` (**Lyapunov's inequality**, 1907): if `u'' + q u = 0` on `[a, b]`, with
  `q` continuous, has a nontrivial solution with `u(a) = u(b) = 0`, then
  `4 / (b - a) < ∫ t in a..b, |q t|`.

The constant `4` is sharp: it cannot be replaced by any larger number. Equivalently, if
`∫ₐᵇ |q| ≤ 4 / (b - a)`, then every nontrivial solution has at most one zero in `[a, b]`
(`ODE.lyapunov_disconjugate`).

## Proof

Let `M = u(c) > 0` be the maximum of `|u|` (replace `u` by `-u` if needed). The mean value
theorem on `[a, c]` and `[c, b]` gives `ξ₁ < c < ξ₂` with `u'(ξ₁) = M / (c - a)` and
`u'(ξ₂) = -M / (b - c)`. Integrating `u'' = -q u` gives
`M / (c - a) + M / (b - c) = ∫_{ξ₁}^{ξ₂} q u ≤ M ∫ₐᵇ |q|`, and `1/x + 1/y ≥ 4/(x + y)`.
Equality would force `q u = M |q|` on `[ξ₁, ξ₂]`. Then `u` is constant near a point where
`q ≠ 0`, so `u'' = 0` there, which contradicts `u'' = -q u ≠ 0`.

## References

* A. M. Lyapunov, *Problème général de la stabilité du mouvement*, Ann. Fac. Sci. Toulouse 9 (1907)
* [P. Hartman, *Ordinary Differential Equations*, Chapter XI, Theorem 5.1][hartman2002]
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace ODE

/-- The integral of a nonnegative continuous function that is positive at an interior point is
positive. -/
theorem intervalIntegral_pos_of_pos_at {g : ℝ → ℝ} {x y t₁ : ℝ}
    (hg : ContinuousOn g (Icc x y)) (hg0 : ∀ t ∈ Icc x y, 0 ≤ g t) (ht₁ : t₁ ∈ Ioo x y)
    (hgt : 0 < g t₁) : 0 < ∫ t in x..y, g t := by
  have hca : ContinuousAt g t₁ := hg.continuousAt (Icc_mem_nhds ht₁.1 ht₁.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hca.eventually (lt_mem_nhds hgt))
  set d := min (δ / 2) (min (t₁ - x) (y - t₁)) with hd
  have hd0 : 0 < d := lt_min (by linarith) (lt_min (by linarith [ht₁.1]) (by linarith [ht₁.2]))
  have hd1 : d ≤ δ / 2 := min_le_left _ _
  have hd2 : d ≤ t₁ - x := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ y - t₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hxy : x ≤ y := (ht₁.1.trans ht₁.2).le
  have hsmall : 0 < ∫ t in (t₁ - d)..(t₁ + d), g t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => hball ?_) (by linarith)
    · exact (hg.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  refine hsmall.trans_le (intervalIntegral.integral_mono_interval (by linarith) (by linarith)
    (by linarith) ?_ (hg.intervalIntegrable_of_Icc hxy))
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun t ht => hg0 t (Ioc_subset_Icc_self ht))

variable {q u U : ℝ → ℝ} {a b : ℝ}

/-- Lyapunov's inequality when `u` attains the maximum of `|u|` at `c` with `u c > 0`. -/
theorem lyapunov_of_max (hqc : ContinuousOn q (Icc a b))
    (hu : IsSturmSolOn (fun _ => 1) q (Icc a b) u U) (hua : u a = 0) (hub : u b = 0) {c : ℝ}
    (hc : c ∈ Icc a b) (hmax : ∀ t ∈ Icc a b, |u t| ≤ u c) (hpos : 0 < u c) :
    4 / (b - a) < ∫ t in a..b, |q t| := by
  set M := u c with hM
  have hac : a < c := lt_of_le_of_ne hc.1 fun h => by
    have h' : u c = 0 := by rw [← h]; exact hua
    linarith
  have hcb : c < b := lt_of_le_of_ne hc.2 fun h => by
    have h' : u c = 0 := by rw [h]; exact hub
    linarith
  have hab : a < b := hac.trans hcb
  have hIcc : ∀ {t}, t ∈ Ioo a b → Icc a b ∈ 𝓝 t := fun ht => Icc_mem_nhds ht.1 ht.2
  have hdu : ∀ t ∈ Ioo a b, HasDerivAt u (U t) t := fun t ht => by
    have := ((hu t (Ioo_subset_Icc_self ht)).1.hasDerivAt (hIcc ht))
    simpa using this
  have hdU : ∀ t ∈ Ioo a b, HasDerivAt U (-(q t * u t)) t := fun t ht =>
    (hu t (Ioo_subset_Icc_self ht)).2.hasDerivAt (hIcc ht)
  have huc := hu.continuousOn
  -- mean value theorem on `[a, c]` and `[c, b]`
  obtain ⟨ξ₁, hξ₁, hU₁⟩ := exists_hasDerivAt_eq_slope u U hac
    (huc.1.mono (Icc_subset_Icc le_rfl hcb.le))
    fun t ht => hdu t ⟨ht.1, ht.2.trans hcb⟩
  obtain ⟨ξ₂, hξ₂, hU₂⟩ := exists_hasDerivAt_eq_slope u U hcb
    (huc.1.mono (Icc_subset_Icc hac.le le_rfl))
    fun t ht => hdu t ⟨hac.trans ht.1, ht.2⟩
  rw [hua, sub_zero] at hU₁
  rw [hub, zero_sub] at hU₂
  have h12 : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hsub : Icc ξ₁ ξ₂ ⊆ Ioo a b := Icc_subset_Ioo hξ₁.1 hξ₂.2
  have hsubI : Icc ξ₁ ξ₂ ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
  -- integrate `U' = -q u` over `[ξ₁, ξ₂]`
  have hqu : ContinuousOn (fun t => q t * u t) (Icc ξ₁ ξ₂) :=
    (hqc.mono hsubI).mul (huc.1.mono hsubI)
  have hftc : ∫ t in ξ₁..ξ₂, -(q t * u t) = U ξ₂ - U ξ₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hdU t (hsub (by rwa [uIcc_of_le h12.le] at ht)))
      (hqu.neg.intervalIntegrable_of_Icc h12.le)
  rw [intervalIntegral.integral_neg] at hftc
  set A := ∫ t in ξ₁..ξ₂, q t * u t with hA
  have hAeq : A = M / (c - a) + M / (b - c) := by
    rw [hU₁, hU₂] at hftc; field_simp at hftc ⊢; linarith
  -- `q u ≤ M |q|`
  have hle : ∀ t ∈ Icc ξ₁ ξ₂, q t * u t ≤ M * |q t| := fun t ht => by
    have h1 := hmax t (hsubI ht)
    calc q t * u t ≤ |q t * u t| := le_abs_self _
      _ = |q t| * |u t| := abs_mul _ _
      _ ≤ |q t| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = M * |q t| := mul_comm _ _
  have hMq : ContinuousOn (fun t => M * |q t|) (Icc ξ₁ ξ₂) :=
    continuousOn_const.mul (hqc.mono hsubI).abs
  have hAB : A ≤ ∫ t in ξ₁..ξ₂, M * |q t| :=
    intervalIntegral.integral_mono_on h12.le (hqu.intervalIntegrable_of_Icc h12.le)
      (hMq.intervalIntegrable_of_Icc h12.le) hle
  set I := ∫ t in a..b, |q t| with hI
  have hBI : ∫ t in ξ₁..ξ₂, M * |q t| ≤ M * I := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hξ₁.1.le h12.le
      hξ₂.2.le ?_ (hqc.abs.intervalIntegrable_of_Icc hab.le)) hpos.le
    exact Eventually.of_forall fun t => abs_nonneg _
  -- `4/(b - a) ≤ 1/(c - a) + 1/(b - c)`
  have hca : 0 < c - a := by linarith
  have hbc : 0 < b - c := by linarith
  have hharm : M * (4 / (b - a)) ≤ M / (c - a) + M / (b - c) := by
    rw [div_add_div _ _ hca.ne' hbc.ne', mul_div_assoc', div_le_div_iff₀ (by linarith)
      (mul_pos hca hbc)]
    nlinarith [sq_nonneg (c - a - (b - c)), hpos]
  -- the non-strict inequality
  rw [← hAeq] at hharm
  have hweak : 4 / (b - a) ≤ I :=
    le_of_mul_le_mul_left (hharm.trans (hAB.trans hBI)) hpos
  -- strictness
  refine lt_of_le_of_ne hweak fun heq => ?_
  rw [← heq] at hBI
  have hAB' : (∫ t in ξ₁..ξ₂, M * |q t|) - A = 0 := by linarith
  have hg : ∫ t in ξ₁..ξ₂, (M * |q t| - q t * u t) = 0 := by
    rw [intervalIntegral.integral_sub (hMq.intervalIntegrable_of_Icc h12.le)
      (hqu.intervalIntegrable_of_Icc h12.le)]
    exact hAB'
  -- hence `M |q| = q u` on `(ξ₁, ξ₂)`
  have hgz : ∀ t ∈ Ioo ξ₁ ξ₂, M * |q t| = q t * u t := by
    intro t ht
    by_contra hne
    have hgt : 0 < M * |q t| - q t * u t :=
      sub_pos.mpr (lt_of_le_of_ne (hle t (Ioo_subset_Icc_self ht)) (Ne.symm hne))
    have : 0 < ∫ t in ξ₁..ξ₂, (M * |q t| - q t * u t) :=
      intervalIntegral_pos_of_pos_at (hMq.sub hqu)
      (fun s hs => sub_nonneg.mpr (hle s hs)) ht hgt
    linarith
  -- `q` does not vanish identically on `(ξ₁, ξ₂)`
  obtain ⟨t₁, ht₁, hqt₁⟩ : ∃ t ∈ Ioo ξ₁ ξ₂, q t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : EqOn (fun t => q t * u t) (fun _ => 0) (Icc ξ₁ ξ₂) :=
      Set.EqOn.of_subset_closure (fun t ht => by simp [hcon t ht]) hqu continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo h12.ne).ge
    have hA0 : A = 0 := by
      rw [hA, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
        (by rwa [uIcc_of_le h12.le])]
      simp
    have : 0 < M / (c - a) + M / (b - c) := by positivity
    linarith
  -- near `t₁`, `u` is the constant `M |q t₁| / q t₁`
  have ht₁I : t₁ ∈ Ioo a b := hsub (Ioo_subset_Icc_self ht₁)
  have hqca : ContinuousAt q t₁ := hqc.continuousAt (hIcc ht₁I)
  have hev : ∀ᶠ t in 𝓝 t₁, t ∈ Ioo ξ₁ ξ₂ ∧ 0 < q t * q t₁ := by
    refine Filter.Eventually.and (Ioo_mem_nhds ht₁.1 ht₁.2) ?_
    exact (hqca.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.mpr hqt₁))
  set C := M * |q t₁| / q t₁ with hC
  have hconst : ∀ᶠ t in 𝓝 t₁, u t = C := by
    filter_upwards [hev] with t ⟨ht, hqq⟩
    have h := hgz t ht
    have hqt : q t ≠ 0 := fun h0 => by rw [h0, zero_mul] at hqq; exact lt_irrefl _ hqq
    rcases lt_or_gt_of_ne hqt₁ with hneg | hpos'
    · have hqtn : q t < 0 := by nlinarith
      rw [abs_of_neg hqtn] at h
      rw [hC, abs_of_neg hneg]
      field_simp
      nlinarith [h]
    · have hqtp : 0 < q t := by nlinarith
      rw [abs_of_pos hqtp] at h
      rw [hC, abs_of_pos hpos']
      field_simp
      nlinarith [h]
  -- so `U = 0` near `t₁`, and `U' = -q u` forces `q t₁ u t₁ = 0`
  have hU0 : ∀ᶠ t in 𝓝 t₁, U t = 0 := by
    filter_upwards [hconst.eventually_nhds, Ioo_mem_nhds ht₁I.1 ht₁I.2] with t ht htI
    exact (hdu t htI).unique ((hasDerivAt_const t C).congr_of_eventuallyEq ht)
  have hd0 : -(q t₁ * u t₁) = 0 :=
    (hdU t₁ ht₁I).unique ((hasDerivAt_const t₁ (0 : ℝ)).congr_of_eventuallyEq hU0)
  have hut₁ : u t₁ ≠ 0 := by
    have h := hgz t₁ ht₁
    intro h0
    rw [h0, mul_zero] at h
    exact (mul_pos hpos (abs_pos.mpr hqt₁)).ne' h
  exact mul_ne_zero hqt₁ hut₁ (neg_eq_zero.mp hd0)

/-- **Lyapunov's inequality.** If `u'' + q u = 0` on `[a, b]` with `q` continuous, and `u` is a
nontrivial solution with `u a = 0` and `u b = 0`, then `4 / (b - a) < ∫ t in a..b, |q t|`. -/
theorem lyapunov_inequality (hqc : ContinuousOn q (Icc a b))
    (hu : IsSturmSolOn (fun _ => 1) q (Icc a b) u U) (hua : u a = 0) (hub : u b = 0)
    (hnt : ∃ t ∈ Icc a b, u t ≠ 0) : 4 / (b - a) < ∫ t in a..b, |q t| := by
  obtain ⟨t, ht, hut⟩ := hnt
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    hu.continuousOn.1.abs
  have hMpos : 0 < |u c| := (abs_pos.mpr hut).trans_le (hmax ht)
  rcases lt_or_gt_of_ne (abs_pos.mp hMpos) with hneg | hpos
  · refine lyapunov_of_max (u := fun t => -u t) (U := fun t => -U t) hqc hu.neg (by simp [hua])
      (by simp [hub]) hc (fun s hs => ?_) (by linarith)
    have : |u s| ≤ |u c| := hmax hs
    simp only [abs_neg]
    rw [abs_of_neg hneg] at this
    exact this
  · refine lyapunov_of_max hqc hu hua hub hc (fun s hs => ?_) hpos
    have : |u s| ≤ |u c| := hmax hs
    rwa [abs_of_pos hpos] at this

/-- **Disconjugacy.** If `∫ₐᵇ |q| ≤ 4 / (b - a)`, a nontrivial solution of `u'' + q u = 0` has at
most one zero in `[a, b]`. -/
theorem lyapunov_disconjugate (hqc : ContinuousOn q (Icc a b))
    (hq : ∫ t in a..b, |q t| ≤ 4 / (b - a))
    (hu : IsSturmSolOn (fun _ => 1) q (Icc a b) u U) (hnt : ∃ t ∈ Icc a b, u t ≠ 0) :
    {t ∈ Icc a b | u t = 0}.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  wlog h : x < y generalizing x y
  · exact this hy hx (fun e => hxy e.symm) (lt_of_le_of_ne (not_lt.mp h) fun e => hxy e.symm)
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1.1 hy.1.2
  -- the solution is nontrivial on `[x, y]` (uniqueness from the zero at `x` would fail)
  have hnt' : ∃ t ∈ Icc x y, u t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hUx : U x = 0 := by
      have hd := (hu x hx.1).1.mono hsub
      have h0 : HasDerivWithinAt u 0 (Icc x y) x := (hasDerivWithinAt_const x _ (0 : ℝ)).congr
        (fun s hs => hcon s hs) (hcon x (left_mem_Icc.mpr h.le))
      have := (uniqueDiffOn_Icc h x (left_mem_Icc.mpr h.le)).eq_deriv _ hd h0
      simpa using this
    obtain ⟨w, hw, huw⟩ := hnt
    exact huw (hu.eq_zero_of_eq_zero (fun _ _ => one_ne_zero) continuousOn_const hqc hx.1 hx.2
      hUx w hw).1
  have hlt := lyapunov_inequality (hqc.mono hsub) (hu.mono hsub) hx.2 hy.2 hnt'
  have hmono : ∫ t in x..y, |q t| ≤ ∫ t in a..b, |q t| :=
    intervalIntegral.integral_mono_interval hx.1.1 h.le hy.1.2
      (Eventually.of_forall fun t => abs_nonneg _)
      (hqc.abs.intervalIntegrable_of_Icc (hx.1.1.trans (h.le.trans hy.1.2)))
  have hfrac : 4 / (b - a) ≤ 4 / (y - x) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hx.1.1, hy.1.2])
  linarith

end ODE
