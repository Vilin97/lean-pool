/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.GroundStateExistence

/-!
Proposition 4(3) of the paper: growth of the start-up solution for `q > q₁`, on truncated domains.

* `exists_zero_of_lt` (Sturm comparison): if `y_μ` vanishes in `(0, ξ]` and `μ < μ'`, so does
  `y_{μ'}`. Hence `zeroSet` is upward closed.
* `truncGround`: the Dirichlet ground state on `[0, L]`. With `μ_L = inf {μ : y_μ` vanishes in
  `(0, L]}`, the solution `φ_L = y_{μ_L}` satisfies `φ_L(L) = 0` and `φ_L > 0` on `(0, L)`.
* `groundState_le_muL`, `tendsto_muL`: `μ₁ ≤ μ_L` and `μ_L → μ₁` as `L → ∞`, where `μ₁` is the
  ground state of the half-line (`GroundStateExistence.groundState_sInf`).
* `pairing_evolution`: for classical solutions of `G_t = G'' + εFG' + εμG` on `[0, L]` with
  `G(t, 0) = G(t, L) = 0`, `⟨G(t), φ_L⟩_ρ = e^{ε(μ - μ_L) t} ⟨G(0⁺), φ_L⟩_ρ`.
* `prop4_growth` (**Proposition 4(3)**): for the cold start-up problem on `[0, L]`,
  `∫₀ᴸ ρ (H(t) - H_L)² ≥ c e^{2ε(μ - μ_L) t}` with `c > 0` (a stationary `H_L` cannot exist at
  `μ = μ_L`). As `μ_L → μ₁`, for
  `q > q₁` the deviation grows at a rate approaching `e^{(q - q₁) t}` when `L` is large.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory
open scoped Interval

namespace Nanofluid.Growth

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Spectral Nanofluid.Evolution
open Nanofluid.GroundStateExistence ODE

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-- **Positivity persists.** If `y_{μ₀} > 0` on `(0, X]`, then `y_μ > 0` on `(0, X]` for all `μ`
near `μ₀`. -/
theorem pos_near (hFc : ContinuousOn F (Ici 0)) (hε : 0 ≤ ε) {μ₀ X : ℝ} (hX : 0 < X)
    (hpos : ∀ ξ ∈ Ioc 0 X, 0 < (dsol F ε μ₀).1 ξ) :
    ∃ ρ > 0, ∀ μ, |μ - μ₀| < ρ → ∀ ξ ∈ Ioc 0 X, 0 < (dsol F ε μ).1 ξ := by
  obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hFc μ₀
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousWithinAt_iff.mp
    (hy 0 (mem_Ici.mpr le_rfl)).2.continuousWithinAt (1 / 4) (by norm_num)
  set τ := min (δ₀ / 2) (X / 2) with hτ
  have hτ0 : 0 < τ := lt_min (by linarith) (by linarith)
  have hτX : τ ≤ X := (min_le_right _ _).trans (by linarith)
  have hy'τ : ∀ s ∈ Icc 0 τ, 3 / 4 < (dsol F ε μ₀).2 s := by
    intro s hs
    have h := hδ₀' (mem_Ici.mpr hs.1) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (δ₀ / 2) (X / 2)])
    rw [Real.dist_eq, hy1, abs_lt] at h
    linarith [h.1]
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hτX)
    (hy.continuousOn.1.mono fun t ht => mem_Ici.mpr (hτ0.le.trans ht.1))
  set m := (dsol F ε μ₀).1 tm with hm
  have hm0 : 0 < m := hpos tm ⟨hτ0.trans_le htm.1, htm.2⟩
  obtain ⟨ρ, hρ, hclose⟩ := dsol_close hFc hε μ₀ hX.le (show 0 < min (m / 2) (1 / 4) by positivity)
  refine ⟨ρ, hρ, fun μ hμ t ht => ?_⟩
  obtain ⟨hys, hys0, -⟩ := dsol_spec (ε := ε) hFc μ
  have hcl := hclose μ hμ
  rcases le_or_gt τ t with h' | h'
  · have h1 := (hcl t ⟨ht.1.le, ht.2⟩).1
    have h2 : m ≤ (dsol F ε μ₀).1 t := hmin ⟨h', ht.2⟩
    rw [abs_le] at h1
    have := min_le_left (m / 2) (1 / 4)
    linarith [h1.1]
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (dsol F ε μ).1 (dsol F ε μ).2 ht.1
      (hys.continuousOn.1.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
      (fun x hx => (hys.hasDerivAt hx.1).1)
    have hcI : c ∈ Icc 0 τ := ⟨hc.1.le, (hc.2.trans h').le⟩
    have h1 := (hcl c ⟨hc.1.le, hcI.2.trans hτX⟩).2
    have h2 := hy'τ c hcI
    rw [abs_le] at h1
    have h3 := min_le_right (m / 2) (1 / 4)
    have hd : 0 < (dsol F ε μ).2 c := by linarith [h1.1]
    rw [hc', hys0, sub_zero, sub_zero] at hd
    exact (div_pos_iff_of_pos_right ht.1).mp hd

/-- **Sturm comparison for the shooting family.** If `y_μ` vanishes at `ξ > 0` and `μ < μ'`, then
`y_{μ'}` vanishes somewhere in `(0, ξ)`. -/
theorem exists_zero_of_lt (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {μ μ' ξ : ℝ}
    (hμ : μ < μ') (hξ : 0 < ξ) (h0 : (dsol F ε μ).1 ξ = 0) :
    ∃ ξ' ∈ Ioo 0 ξ, (dsol F ε μ').1 ξ' = 0 := by
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
  obtain ⟨hy', -, -⟩ := dsol_spec (ε := ε) hFc μ'
  have hρc : ContinuousOn (rho F ε) (Icc 0 ξ) := (continuous_rho hFc).continuousOn
  have hsol := hy.toSturm hFc ξ
  have hnt : ∃ t ∈ Icc 0 ξ, (dsol F ε μ).1 t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hd := (hy 0 (mem_Ici.mpr le_rfl)).1.mono (Icc_subset_Ici_self : Icc (0 : ℝ) ξ ⊆ Ici 0)
    have h0' : HasDerivWithinAt (dsol F ε μ).1 0 (Icc 0 ξ) 0 :=
      (hasDerivWithinAt_const 0 _ (0 : ℝ)).congr (fun s hs => hcon s hs)
        (hcon 0 (left_mem_Icc.mpr hξ.le))
    have := (uniqueDiffOn_Icc hξ 0 (left_mem_Icc.mpr hξ.le)).eq_deriv _ hd h0'
    rw [hy1] at this
    exact one_ne_zero this
  obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero (fun t _ => (exp_pos _).ne') hρc
    (continuousOn_const.mul hρc) hsol hnt (left_mem_Icc.mpr hξ.le) (right_mem_Icc.mpr hξ.le)
    hξ hy0 h0
  have hsub : Icc 0 d ⊆ Icc 0 ξ := Icc_subset_Icc le_rfl hd.2
  rcases sturm_comparison hd.1 (fun t _ => exp_pos _) (hρc.mono hsub)
    ((continuousOn_const.mul hρc).mono hsub) ((continuousOn_const.mul hρc).mono hsub)
    (fun t _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ.le hε.le) (exp_pos _).le)
    (hsol.mono hsub) ((hy'.toSturm hFc ξ).mono hsub) hy0 hvd hvne with
    ⟨c, hc, hvc⟩ | ⟨hQ, -⟩
  · exact ⟨c, ⟨hc.1, hc.2.trans_le hd.2⟩, hvc⟩
  · exfalso
    have h := hQ 0 (left_mem_Icc.mpr hd.1.le)
    have : ε * μ = ε * μ' := mul_right_cancel₀ (show rho F ε 0 ≠ 0 from (exp_pos _).ne') h
    have : μ = μ' := mul_left_cancel₀ hε.ne' this
    linarith


/-! ### The Dirichlet ground state on `[0, L]` -/

/-- The shooting parameters for which `y_μ` vanishes in `(0, L]`. -/
def zeroSetL (F : ℝ → ℝ) (ε L : ℝ) : Set ℝ := {μ | ∃ ξ ∈ Ioc 0 L, (dsol F ε μ).1 ξ = 0}

/-- The lowest Dirichlet eigen-parameter on `[0, L]`. -/
noncomputable def muL (F : ℝ → ℝ) (ε L : ℝ) : ℝ := sInf (zeroSetL F ε L)

lemma zeroSetL_nonempty (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {L : ℝ} (hL : 2 ≤ L) :
    (zeroSetL F ε L).Nonempty := by
  obtain ⟨M, hM⟩ := exists_zero_of_large hFc hε
  obtain ⟨ξ, hξ, h0⟩ := hM (max M 1) (le_max_left _ _)
  exact ⟨max M 1, ξ, ⟨by linarith [hξ.1], hξ.2.trans hL⟩, h0⟩

lemma zeroSetL_pos (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {L : ℝ} :
    ∀ μ ∈ zeroSetL F ε L, 0 < μ := fun μ ⟨ξ, hξ, h0⟩ => by
  by_contra hle; push Not at hle
  exact no_zero_of_nonpos hFc hε hle hξ.1 h0

lemma zeroSet_bddBelow (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) : BddBelow (zeroSet F ε) :=
  ⟨0, fun μ ⟨ξ, hξ, h0⟩ => by
    by_contra hle; push Not at hle
    exact no_zero_of_nonpos hFc hε hle.le hξ h0⟩

lemma zeroSetL_bddBelow (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {L : ℝ} :
    BddBelow (zeroSetL F ε L) := ⟨0, fun μ hμ => (zeroSetL_pos hFc hε μ hμ).le⟩

/-- Outside `zeroSetL`, `y_μ > 0` on `(0, L]`. -/
lemma pos_of_not_memL (hFc : ContinuousOn F (Ici 0)) {L μ : ℝ} (hL : 0 < L)
    (hμ : μ ∉ zeroSetL F ε L) : ∀ ξ ∈ Ioc 0 L, 0 < (dsol F ε μ).1 ξ := by
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
  have hne : ∀ ξ ∈ Ioc 0 L, (dsol F ε μ).1 ξ ≠ 0 := fun ξ hξ h => hμ ⟨ξ, hξ, h⟩
  obtain ⟨ξ₀, hξ₀, hyξ₀⟩ : ∃ ξ₀ ∈ Ioo 0 L, 0 < (dsol F ε μ).1 ξ₀ := by
    have hd := (hy 0 (mem_Ici.mpr le_rfl)).1.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
    have hsl : Tendsto (slope _ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 _) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hd
    rw [hy1] at hsl
    obtain ⟨ξ₀, hξ₀, hmem⟩ := ((hsl.eventually (lt_mem_nhds one_pos)).and
      (Ioo_mem_nhdsGT hL)).exists
    refine ⟨ξ₀, hmem, ?_⟩
    rw [slope_def_field, hy0, sub_zero, sub_zero] at hξ₀
    exact (div_pos_iff_of_pos_right hmem.1).mp hξ₀
  intro ξ hξ
  by_contra hle
  push Not at hle
  have hlt : (dsol F ε μ).1 ξ < 0 := lt_of_le_of_ne hle (hne ξ hξ)
  have hsub : uIcc ξ₀ ξ ⊆ Ioc 0 L := fun t ht => by
    rcases le_total ξ₀ ξ with h | h
    · rw [uIcc_of_le h] at ht; exact ⟨hξ₀.1.trans_le ht.1, ht.2.trans hξ.2⟩
    · rw [uIcc_of_ge h] at ht; exact ⟨hξ.1.trans_le ht.1, ht.2.trans hξ₀.2.le⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc
    (hy.continuousOn.1.mono (hsub.trans fun t ht => mem_Ici.mpr ht.1.le))
    (mem_uIcc.mpr (Or.inr ⟨hlt.le, hyξ₀.le⟩))
  exact hne c (hsub hc) hc0

/-- **The Dirichlet ground state on `[0, L]`.** For `L ≥ 2`, `φ_L = y_{μ_L}` vanishes at `L` and is
positive on `(0, L)`. -/
theorem truncGround (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {L : ℝ} (hL : 2 ≤ L) :
    (dsol F ε (muL F ε L)).1 L = 0 ∧ ∀ ξ ∈ Ioo 0 L, 0 < (dsol F ε (muL F ε L)).1 ξ := by
  have hL0 : 0 < L := by linarith
  set S := zeroSetL F ε L with hS
  have hSne := zeroSetL_nonempty hFc hε hL
  have hSb := zeroSetL_bddBelow (L := L) hFc hε
  set μL := muL F ε L with hμL
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μL
  -- `y ≥ 0` on `(0, L]`
  have hnn : ∀ ξ ∈ Ioc 0 L, 0 ≤ (dsol F ε μL).1 ξ := by
    intro ξ hξ
    by_contra hneg
    push Not at hneg
    obtain ⟨ρ, hρ, hclose⟩ := dsol_close hFc hε.le μL hξ.1.le
      (show 0 < -(dsol F ε μL).1 ξ / 2 by linarith)
    have hμ : μL - ρ / 2 ∉ S := notMem_of_lt_csInf (by rw [hμL, muL]; linarith) hSb
    have h1 := pos_of_not_memL hFc hL0 hμ ξ hξ
    have h2 := (hclose (μL - ρ / 2) (by rw [abs_lt]; constructor <;> linarith) ξ
      (right_mem_Icc.mpr hξ.1.le)).1
    rw [abs_le] at h2
    linarith [h2.2]
  -- `y > 0` on `(0, L)`
  have hpos : ∀ ξ ∈ Ioo 0 L, 0 < (dsol F ε μL).1 ξ := by
    intro ξ₀ hξ₀
    refine lt_of_le_of_ne (hnn ξ₀ ⟨hξ₀.1, hξ₀.2.le⟩) fun h0 => ?_
    have hd := (hy.hasDerivAt hξ₀.1).1
    have hmin : IsLocalMin (dsol F ε μL).1 ξ₀ := by
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2] with t ht
      rw [← h0]; exact hnn t ⟨ht.1, ht.2.le⟩
    have hd0 : (dsol F ε μL).2 ξ₀ = 0 := hmin.hasDerivAt_eq_zero hd
    have hsol := hy.toSturm hFc L
    have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
    have hz := hsol.eq_zero_of_eq_zero (fun t _ => (exp_pos _).ne') hρc
      (continuousOn_const.mul hρc) ⟨hξ₀.1.le, hξ₀.2.le⟩ h0.symm (by rw [hd0, mul_zero]) 0
      ⟨le_rfl, hL0.le⟩
    have := hz.2
    rw [hy1, mul_one] at this
    exact (exp_pos _).ne' this
  refine ⟨?_, hpos⟩
  -- `y(L) = 0`
  by_contra hne
  have hposL : ∀ ξ ∈ Ioc 0 L, 0 < (dsol F ε μL).1 ξ := fun ξ hξ => by
    rcases eq_or_lt_of_le hξ.2 with h | h
    · rw [h]; exact lt_of_le_of_ne (hnn L ⟨hL0, le_rfl⟩) (Ne.symm hne)
    · exact hpos ξ ⟨hξ.1, h⟩
  obtain ⟨ρ, hρ, hnear⟩ := pos_near hFc hε.le hL0 hposL
  obtain ⟨s, hsS, hslt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < μL + ρ by
    rw [hμL, muL]; linarith)
  have hsge : μL ≤ s := csInf_le hSb hsS
  obtain ⟨ξ, hξ, h0⟩ := hsS
  exact (hnear s (by rw [abs_lt]; constructor <;> linarith) ξ hξ).ne' h0

/-- `μ₁ ≤ μ_L`: the half-line ground state lies below every truncated one. -/
theorem groundState_le_muL (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {L : ℝ} (hL : 2 ≤ L) :
    sInf (zeroSet F ε) ≤ muL F ε L :=
  csInf_le_csInf (zeroSet_bddBelow hFc hε) (zeroSetL_nonempty hFc hε hL)
    fun _ ⟨ξ, hξ, h0⟩ => ⟨ξ, hξ.1, h0⟩

/-- `μ_L → μ₁` as `L → ∞`. -/
theorem tendsto_muL (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) (hne : (zeroSet F ε).Nonempty) :
    Tendsto (muL F ε) atTop (𝓝 (sInf (zeroSet F ε))) := by
  refine tendsto_order.mpr ⟨fun a ha => eventually_atTop.mpr ⟨2, fun L hL =>
    ha.trans_le (groundState_le_muL hFc hε hL)⟩, fun b hb => ?_⟩
  set μ₁ := sInf (zeroSet F ε)
  obtain ⟨s, ⟨ξ, hξ, h0⟩, hslt⟩ := exists_lt_of_csInf_lt hne (show μ₁ < (μ₁ + b) / 2 by linarith)
  obtain ⟨ξ', hξ', h0'⟩ := exists_zero_of_lt hFc hε hslt hξ h0
  refine eventually_atTop.mpr ⟨max ξ 2, fun L hL => ?_⟩
  have hmem : (μ₁ + b) / 2 ∈ zeroSetL F ε L :=
    ⟨ξ', ⟨hξ'.1, hξ'.2.le.trans ((le_max_left _ _).trans hL)⟩, h0'⟩
  have := csInf_le (zeroSetL_bddBelow (L := L) hFc hε) hmem
  rw [muL]
  linarith


/-! ### Evolution of the projection on the truncated ground state -/

section Inner

variable {μ μL L : ℝ} {G Gx Gxx Gt : ℝ → ℝ → ℝ} {w : ℝ → ℝ}

/-- The weighted pairing `t ↦ ∫₀ᴸ w G(t)` is continuous on `(0, ∞)`. -/
theorem continuousOn_pairing (hL : 0 ≤ L) (hw : ContinuousOn w (Icc 0 L))
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) :
    ContinuousOn (fun t => ∫ ξ in (0 : ℝ)..L, w ξ * G t ξ) (Ioi 0) :=
  continuousOn_param_integral (Φ := id) hL hw continuous_id hG.cont

/-- The weighted pairing is differentiable for `t > 0`, with derivative `∫₀ᴸ w G_t`. -/
theorem hasDerivAt_pairing (hL : 0 ≤ L) (hw : ContinuousOn w (Icc 0 L))
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => ∫ ξ in (0 : ℝ)..L, w ξ * G t ξ) (∫ ξ in (0 : ℝ)..L, w ξ * Gt t ξ) t := by
  have hIoc : Ι (0 : ℝ) L ⊆ Icc 0 L := by
    rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self
  set K := Icc (t / 2) (2 * t) ×ˢ Icc 0 L with hK
  have hKsub2 : K ⊆ Ioi 0 ×ˢ Icc 0 L := prod_mono (fun x hx => mem_Ioi.mpr (by linarith [hx.1]))
    subset_rfl
  have hKc : ContinuousOn (fun p : ℝ × ℝ => w p.2 * Gt p.1 p.2) K :=
    (hw.comp continuousOn_snd fun p (hp : p ∈ K) => hp.2).mul (hG.cont_t.mono hKsub2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKc
  have hs : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ x, 0 < x → AEStronglyMeasurable (fun ξ => w ξ * G x ξ)
      (volume.restrict (Ι (0 : ℝ) L)) := fun x hx =>
    ((hw.mul (hG.continuousOn_slice hx)).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x ξ => w ξ * G x ξ) (F' := fun x ξ => w ξ * Gt x ξ) (bound := fun _ => C) hs
    (Eventually.mono (Ioi_mem_nhds ht) fun x hx => hmeas x hx)
    ((hw.mul (hG.continuousOn_slice ht)).intervalIntegrable_of_Icc hL)
    (((hw.mul (hG.continuousOn_slice_t ht)).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun ξ hξ x hx => by
      have := hC (x, ξ) ⟨⟨hx.1.le, hx.2.le⟩, hIoc hξ⟩
      simpa using this)
    intervalIntegrable_const
    (Eventually.of_forall fun ξ hξ x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      exact (hG.time ξ (hIoc hξ) x hx0).const_mul (w ξ))
  exact h.2

/-- **Evolution of the projection.** Let `(φ, φ')` solve the stationary equation with parameter
`μ_L`, with `φ(0) = φ(L) = 0`. For a classical solution `G` of `G_t = G'' + εFG' + εμG` on `[0, L]`
with `G(t, 0) = G(t, L) = 0`, the pairing `I(t) = ∫₀ᴸ ρ φ G(t)` satisfies `I' = ε(μ - μ_L) I`. -/
theorem pairing_deriv_eq (hFc : ContinuousOn F (Ici 0)) (hL : 0 < L) {φ φ' : ℝ → ℝ}
    (hφ : IsSol F ε μL φ φ') (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {t : ℝ} (ht : 0 < t) :
    ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * Gt t ξ =
      ε * (μ - μL) * ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * G t ξ := by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  have hFcL : ContinuousOn F (Icc 0 L) := hFc.mono Icc_subset_Ici_self
  have hφc : ContinuousOn φ (Icc 0 L) := hφ.continuousOn.1.mono Icc_subset_Ici_self
  have hφ'c : ContinuousOn φ' (Icc 0 L) := hφ.continuousOn.2.mono Icc_subset_Ici_self
  have hGc := hG.continuousOn_slice ht
  have hGxc := hG.cont_x t ht
  have hGtc := hG.continuousOn_slice_t ht
  have hGxxc : ContinuousOn (Gxx t) (Icc 0 L) := by
    have hc : ContinuousOn (fun ξ => Gt t ξ - ε * F ξ * Gx t ξ - ε * μ * G t ξ) (Icc 0 L) :=
      (hGtc.sub ((continuousOn_const.mul hFcL).mul hGxc)).sub (continuousOn_const.mul hGc)
    refine hc.congr fun ξ hξ => ?_
    change Gxx t ξ = Gt t ξ - ε * F ξ * Gx t ξ - ε * μ * G t ξ
    rw [hG.pde t ht ξ hξ]
    ring
  have hIoo : ∀ {ξ}, ξ ∈ Ioo (min 0 L) (max 0 L) → ξ ∈ Ioo 0 L := fun hξ => by
    rwa [min_eq_left hL.le, max_eq_right hL.le] at hξ
  have hnhds : ∀ {ξ}, ξ ∈ Ioo 0 L → Icc 0 L ∈ 𝓝 ξ := fun hξ => Icc_mem_nhds hξ.1 hξ.2
  -- `(ρ G_ξ)' = ρ (G_ξξ + εF G_ξ)`
  set v' : ℝ → ℝ := fun ξ => ε * F ξ * rho F ε ξ * Gx t ξ + rho F ε ξ * Gxx t ξ with hv'
  have hv'c : ContinuousOn v' (Icc 0 L) :=
    (((continuousOn_const.mul hFcL).mul hρc).mul hGxc).add (hρc.mul hGxxc)
  -- first integration by parts: `∫ φ (ρ G_ξ)' = -∫ φ' ρ G_ξ`
  have hp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (v := fun ξ => rho F ε ξ * Gx t ξ) (u' := φ') (v' := v')
    (by rw [uIcc_of_le hL.le]; exact hφc) (by rw [uIcc_of_le hL.le]; exact hρc.mul hGxc)
    (fun ξ hξ => (hφ.hasDerivAt (hIoo hξ).1).1)
    (fun ξ hξ => ((hasDerivAt_rho (ε := ε) hFc (hIoo hξ).1.le).mul
      (((hG.space t ht ξ (Ioo_subset_Icc_self (hIoo hξ))).2).hasDerivAt
        (hnhds (hIoo hξ)))).congr_deriv (by simp only [hv']))
    (hφ'c.intervalIntegrable_of_Icc hL.le) (hv'c.intervalIntegrable_of_Icc hL.le)
  rw [hφ0, hφL, zero_mul, zero_mul, sub_zero, zero_sub] at hp1
  -- second integration by parts: `∫ G (ρ φ')' = -∫ G_ξ ρ φ'`, with `(ρ φ')' = -εμ_L ρ φ`
  have hp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := G t) (v := fun ξ => rho F ε ξ * φ' ξ) (u' := Gx t)
    (v' := fun ξ => -(ε * μL * rho F ε ξ * φ ξ))
    (by rw [uIcc_of_le hL.le]; exact hGc) (by rw [uIcc_of_le hL.le]; exact hρc.mul hφ'c)
    (fun ξ hξ => ((hG.space t ht ξ (Ioo_subset_Icc_self (hIoo hξ))).1).hasDerivAt
      (hnhds (hIoo hξ)))
    (fun ξ hξ => (((hφ.toSturm hFc L) ξ (Ioo_subset_Icc_self (hIoo hξ))).2.hasDerivAt
      (hnhds (hIoo hξ))).congr_deriv (by ring))
    (hGxc.intervalIntegrable_of_Icc hL.le)
    (((continuousOn_const.mul hρc).mul hφc).neg.intervalIntegrable_of_Icc hL.le)
  rw [(hG.bc t ht).1, (hG.bc t ht).2, zero_mul, zero_mul, sub_zero, zero_sub] at hp2
  -- assemble
  have hcongr : ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * Gt t ξ =
      ∫ ξ in (0 : ℝ)..L, (φ ξ * v' ξ + ε * μ * (rho F ε ξ * φ ξ * G t ξ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [uIcc_of_le hL.le] at hξ
    simp only [hG.pde t ht ξ hξ, hv']
    ring
  have i1 : IntervalIntegrable (fun ξ => φ ξ * v' ξ) volume 0 L :=
    (hφc.mul hv'c).intervalIntegrable_of_Icc hL.le
  have i2 : IntervalIntegrable (fun ξ => ε * μ * (rho F ε ξ * φ ξ * G t ξ)) volume 0 L :=
    (continuousOn_const.mul ((hρc.mul hφc).mul hGc)).intervalIntegrable_of_Icc hL.le
  rw [hcongr, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, hp1]
  have e1 : ∫ ξ in (0 : ℝ)..L, φ' ξ * (rho F ε ξ * Gx t ξ) =
      ∫ ξ in (0 : ℝ)..L, Gx t ξ * (rho F ε ξ * φ' ξ) :=
    intervalIntegral.integral_congr fun ξ _ => by ring
  have e2 : ∫ ξ in (0 : ℝ)..L, G t ξ * -(ε * μL * rho F ε ξ * φ ξ) =
      -(ε * μL) * ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * G t ξ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ => by ring
  rw [e1, ← neg_eq_iff_eq_neg.mpr hp2, e2]
  ring

/-- **Exact growth law.** Under the hypotheses of `pairing_deriv_eq`, if the pairing
`I(t) = ∫₀ᴸ ρ φ G(t)` tends to `I₀` as `t → 0⁺`, then `I(t) = e^{ε(μ - μ_L) t} I₀` for `t > 0`. -/
theorem pairing_evolution (hFc : ContinuousOn F (Ici 0)) (hL : 0 < L) {φ φ' : ℝ → ℝ}
    (hφ : IsSol F ε μL φ φ') (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {I₀ : ℝ}
    (hI₀ : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * G t ξ) (𝓝[>] 0) (𝓝 I₀))
    {t : ℝ} (ht : 0 < t) :
    ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * G t ξ = exp (ε * (μ - μL) * t) * I₀ := by
  set c := ε * (μ - μL) with hc
  set I : ℝ → ℝ := fun s => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * G s ξ with hI
  have hw : ContinuousOn (fun ξ => rho F ε ξ * φ ξ) (Icc 0 L) :=
    (continuous_rho hFc).continuousOn.mul (hφ.continuousOn.1.mono Icc_subset_Ici_self)
  have hIc : ContinuousOn I (Ioi 0) := continuousOn_pairing (w := fun ξ => rho F ε ξ * φ ξ)
    hL.le hw hG
  have hId : ∀ s, 0 < s → HasDerivAt I (c * I s) s := fun s hs => by
    have h := hasDerivAt_pairing (w := fun ξ => rho F ε ξ * φ ξ) hL.le hw hG hs
    rw [pairing_deriv_eq hFc hL hφ hφ0 hφL hG hs] at h
    exact h
  set g : ℝ → ℝ := fun s => I s * exp (-(c * s)) with hg
  have hgd : ∀ s, 0 < s → HasDerivAt g 0 s := fun s hs =>
    ((hId s hs).mul (((hasDerivAt_id s).const_mul c).neg.exp)).congr_deriv (by simp; ring)
  have hec : Continuous fun s : ℝ => exp (-(c * s)) :=
    continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hgc : ContinuousOn g (Ioi 0) := hIc.mul hec.continuousOn
  have hmono : MonotoneOn g (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hgc ?_ ?_
    · rw [interior_Ioi]; exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro s hs; rw [(hgd s hs).deriv]
  have hanti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hgc ?_ ?_
    · rw [interior_Ioi]; exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro s hs; rw [(hgd s hs).deriv]
  have hconst : ∀ s, 0 < s → g s = g t := fun s hs => by
    rcases le_total s t with h | h
    · exact le_antisymm (hmono hs ht h) (hanti hs ht h)
    · exact le_antisymm (hanti ht hs h) (hmono ht hs h)
  have hglim : Tendsto g (𝓝[>] 0) (𝓝 I₀) := by
    have h1 : Tendsto (fun s => exp (-(c * s))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := (hec.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    simpa using hI₀.mul h1
  have hgt : I t * exp (-(c * t)) = I₀ := by
    have h2 : Tendsto g (𝓝[>] 0) (𝓝 (g t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hconst s hs).symm
    exact tendsto_nhds_unique h2 hglim
  calc I t = I t * exp (-(c * t)) * exp (c * t) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = exp (c * t) * I₀ := by rw [← hgt]; ring

end Inner

/-- **Proposition 4(3), growth on `[0, L]`.** Let `L ≥ 2`, let `μ_L` be the lowest Dirichlet
eigen-parameter on `[0, L]`. Let `H` be a classical cold start-up solution on `(0, ∞) × [0, L]`
(`H(t, 0) = 1`, `H(t, L) = 0` for `t > 0`, and `∫₀ᴸ ρ H(t)² → 0` as `t → 0⁺`, as in
`Evolution.prop4_startup`), and let `H_L` be the stationary solution with `H_L(0) = 1`,
`H_L(L) = 0`. Then there is `c > 0` with `c e^{2ε(μ - μ_L) t} ≤ ∫₀ᴸ ρ (H(t) - H_L)²` for all
`t > 0`. Since `μ_L → μ₁` (`tendsto_muL`), for `q > q₁` and large `L` the deviation grows at an
exponential rate approaching `2(q - q₁)`. -/
theorem prop4_growth (hF : Drift F F' δ) (hε : 0 < ε) {μ L : ℝ} (hL : 2 ≤ L)
    {K K' : ℝ → ℝ} (hK : IsSol F ε μ K K') (hK0 : K 0 = 1) (hKL : K L = 0)
    {H Hx Hxx Ht : ℝ → ℝ → ℝ}
    (hspace : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L,
      HasDerivWithinAt (H t) (Hx t ξ) (Icc 0 L) ξ ∧ HasDerivWithinAt (Hx t) (Hxx t ξ) (Icc 0 L) ξ)
    (htime : ∀ ξ ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (fun s => H s ξ) (Ht t ξ) t)
    (hpde : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L, Ht t ξ = Hxx t ξ + ε * F ξ * Hx t ξ + ε * μ * H t ξ)
    (hbc : ∀ t, 0 < t → H t 0 = 1 ∧ H t L = 0)
    (hinit : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hcont : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_t : ContinuousOn (Function.uncurry Ht) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_x : ∀ t, 0 < t → ContinuousOn (Hx t) (Icc 0 L)) :
    ∃ c > 0, ∀ t, 0 < t →
      c * exp (2 * (ε * (μ - muL F ε L)) * t) ≤ ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (H t ξ - K ξ) ^ 2 :=
          by
  have hFc := hF.cont
  have hL0 : 0 < L := by linarith
  set μL := muL F ε L with hμLdef
  obtain ⟨hφ, hφ0, hφ1⟩ := dsol_spec (ε := ε) hFc μL
  obtain ⟨hφL, hφpos⟩ := truncGround hFc hε hL
  set φ := (dsol F ε μL).1 with hφdef
  set φ' := (dsol F ε μL).2 with hφ'def
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  have hφc : ContinuousOn φ (Icc 0 L) := hφ.continuousOn.1.mono Icc_subset_Ici_self
  have hKc := hK.continuousOn
  have hKcL : ContinuousOn K (Icc 0 L) := hKc.1.mono Icc_subset_Ici_self
  have hHc : ∀ t, 0 < t → ContinuousOn (H t) (Icc 0 L) := fun t ht =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ => ⟨mem_Ioi.mpr ht, hξ⟩
  -- the deviation `G = H - H_L`
  have hGsol := isHeatSolOn_sub hK hK0 hKL hspace htime hpde hbc hcont hcont_t hcont_x
  -- the pairing `∫ ρ φ H_L = ρ(0) / (ε (μ_L - μ))` is nonzero, by the Wronskian identity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL0.le
    ((W_continuousOn hFc hφ hK).mono Icc_subset_Ici_self)
    (fun x hx => (hasDerivAt_W hFc hφ hK hx.1).hasDerivWithinAt)
    ((continuousOn_const.mul ((hρc.mul hφc).mul hKcL)).intervalIntegrable_of_Icc hL0.le)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hWL : W F ε φ φ' K K' L = 0 := by simp [W, hKL, hφL]
  have hW0 : W F ε φ φ' K K' 0 = rho F ε 0 := by simp [W, hK0, hφ0, hφ1]
  rw [hWL, hW0, zero_sub] at hftc
  set J := ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * K ξ with hJ
  have hJne : J ≠ 0 := by
    intro h; rw [h, mul_zero] at hftc
    have : (0 : ℝ) < rho F ε 0 := exp_pos _
    linarith
  -- the initial pairing of the deviation is `-J`
  have hI0 : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ * (H t ξ - K ξ)) (𝓝[>] 0)
      (𝓝 (-J)) := by
    have h := (tendsto_pairing_zero hFc hL0.le hHc hφc hinit).sub (tendsto_const_nhds (x := J))
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have iP : IntervalIntegrable (fun ξ => rho F ε ξ * φ ξ * H t ξ) volume 0 L :=
      ((hρc.mul hφc).mul (hHc t ht)).intervalIntegrable_of_Icc hL0.le
    have iJ : IntervalIntegrable (fun ξ => rho F ε ξ * φ ξ * K ξ) volume 0 L :=
      ((hρc.mul hφc).mul hKcL).intervalIntegrable_of_Icc hL0.le
    rw [hJ, ← intervalIntegral.integral_sub iP iJ]
    exact intervalIntegral.integral_congr fun ξ _ => by ring
  -- the weighted norm of `φ` is positive
  have hA : 0 < ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hρc.mul (hφc.pow 2)).intervalIntegrable_of_Icc hL0.le)
      (fun ξ hξ => mul_pos (exp_pos _) (pow_pos (hφpos ξ hξ) 2)) hL0
  set A := ∫ ξ in (0 : ℝ)..L, rho F ε ξ * φ ξ ^ 2 with hAdef
  have hJ2 : 0 < J ^ 2 := lt_of_le_of_ne (sq_nonneg J) (Ne.symm (pow_ne_zero 2 hJne))
  refine ⟨J ^ 2 / A, div_pos hJ2 hA, fun t ht => ?_⟩
  have hev := pairing_evolution hFc hL0 hφ hφ0 hφL hGsol hI0 ht
  have hcs := pairing_sq_le (ρ := rho F ε) (φ := φ) (G := fun ξ => H t ξ - K ξ) hL0.le
    (fun ξ _ => (exp_pos _).le) hρc hφc (hGsol.continuousOn_slice ht)
  beta_reduce at hev hcs
  rw [hev] at hcs
  have he : exp (ε * (μ - μL) * t) ^ 2 = exp (2 * (ε * (μ - μL)) * t) := by
    rw [← exp_nat_mul]; ring_nf
  rw [mul_pow, he, neg_sq] at hcs
  rw [div_mul_eq_mul_div, div_le_iff₀ hA]
  linarith

end Nanofluid.Growth
