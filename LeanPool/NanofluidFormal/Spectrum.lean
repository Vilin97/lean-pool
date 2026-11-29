/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.GroundStateExistence
public import LeanPool.NanofluidFormal.Upstream.SturmPicone

/-!
# Prop. 4: the Dirichlet spectrum is discrete, for a general drift

Prop. 4 asserts that `T` has purely discrete, simple spectrum `q₁ < q₂ < ⋯`. The paper deduces this
from a compact embedding. Here the ordering and discreteness of the eigenvalues are proved by
Sturm oscillation theory, without operator theory.

* `zero_count_bound`: for every `M` there is `N` such that every nontrivial solution with `μ ≤ M`
  has at most `N` zeros in `(0, ∞)`. On `[X, ∞)`, where `εF ≥ 1 + εM`, the positive function
  `e^{-ξ}` solves a comparison equation with a larger potential, so there is at most one zero. On
  `[0, X]` Sturm–Picone comparison with `sin` keeps the zeros `π/m` apart.
* `zeros_card_lt` (**oscillation**): if `μ < μ'` are eigenvalues, the eigenfunction for `μ'` has
  strictly more zeros than the one for `μ`. On each gap between consecutive zeros the Sturm
  comparison theorem applies. On the last, unbounded gap the Wronskian argument applies, since
  `W → 0` for fast solutions.
* `eigen_finite_below`, `prop4_discrete` (**Prop. 4, discreteness**): for every `M` only finitely
  many eigenvalues satisfy `μ ≤ M`. The least one is `μ₁`, with a positive eigenfunction, and all
  eigenvalues are simple. So the eigenvalues form an increasing sequence without finite
  accumulation points.
* `Zc_mono`, `exists_Zc_ge`, `tail_near`, `Zc_locally_const`, `muK_eigen`: the zero count `Z(μ)` of
  `y_μ` is nondecreasing and unbounded, and it is locally constant wherever `y_μ` is not fast.
  Hence each threshold `μ_k = inf {μ : Z(μ) ≥ k}` is an eigenvalue.
* `eigen_infinite`, `prop4_spectrum` (**Prop. 4, the spectrum**): the eigenvalues form an infinite
  sequence `q₁ < q₂ < ⋯ → ∞` of simple eigenvalues.
-/

@[expose] public section

open Filter Topology Set Real Asymptotics

namespace Nanofluid.Spectrum

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Spectral
open Nanofluid.GroundStateExistence ODE

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-- The zeros of `y` in `(0, ∞)`. -/
def zeros (y : ℝ → ℝ) : Set ℝ := {t | 0 < t ∧ y t = 0}

lemma Drift.tendsto_atTop (hF : Drift F F' δ) : Tendsto F atTop atTop := by
  obtain ⟨C, hC⟩ := hF.rem.bound
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (δ - |C|) tendsto_id)
  filter_upwards [hC, eventually_ge_atTop 1] with ξ h1 h2
  have hξ : (0 : ℝ) < ξ := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hξ] at h1
  have h3 : C * ξ⁻¹ ≤ |C| := by
    have hi : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    have hi0 : 0 ≤ ξ⁻¹ := inv_nonneg.mpr hξ.le
    nlinarith [le_abs_self C, abs_nonneg C, neg_abs_le C]
  have := (abs_le.mp (h1.trans h3)).1
  simp only [id]; linarith

/-- A solution with `y'(0) ≠ 0` does not vanish identically on any interval. -/
lemma IsSol.exists_ne (hFc : ContinuousOn F (Ici 0)) {μ : ℝ} {y y' : ℝ → ℝ}
    (hy : IsSol F ε μ y y') (hn : y' 0 ≠ 0) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    ∃ t ∈ Icc c d, y t ≠ 0 := by
  by_contra h
  push Not at h
  have ht₁ : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
  have hd1 := (hy.hasDerivAt (by linarith [ht₁.1] : 0 < (c + d) / 2)).1
  have hz : y =ᶠ[𝓝 ((c + d) / 2)] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds ht₁.1 ht₁.2] with t ht using h t ht
  have h0 : y' ((c + d) / 2) = 0 :=
    hd1.unique ((hasDerivAt_const ((c + d) / 2) (0 : ℝ)).congr_of_eventuallyEq hz)
  have hsol := hy.toSturm hFc d
  have hρc : ContinuousOn (rho F ε) (Icc 0 d) := (continuous_rho hFc).continuousOn
  have hz' := hsol.eq_zero_of_eq_zero (fun t _ => (exp_pos _).ne') hρc
    (continuousOn_const.mul hρc) ⟨by linarith [ht₁.1], ht₁.2.le⟩
    (h _ (Ioo_subset_Icc_self ht₁)) (by rw [h0, mul_zero]) 0 ⟨le_rfl, by linarith⟩
  have := hz'.2
  rcases mul_eq_zero.mp this with h' | h'
  · exact (exp_pos _).ne' h'
  · exact hn h'

/-- **No two zeros in the far field.** If `εμ + 1 ≤ εF` on `[X, ∞)`, a solution with
`y'(0) ≠ 0` has at most one zero in `[X, ∞)`. The comparison function is `e^{-ξ}`, a positive
solution of `(ρv')' + ρ(εF - 1)v = 0`. -/
lemma zeros_tail_subsingleton (hFc : ContinuousOn F (Ici 0)) {μ X : ℝ} (hX : 0 ≤ X)
    (hXF : ∀ ξ, X ≤ ξ → ε * μ + 1 ≤ ε * F ξ) {y y' : ℝ → ℝ} (hy : IsSol F ε μ y y')
    (hn : y' 0 ≠ 0) : {t | X ≤ t ∧ y t = 0}.Subsingleton := by
  have key : ∀ a b, X ≤ a → a < b → y a = 0 → y b = 0 → False := by
    intro a b ha hab hya hyb
    have ha0 : 0 ≤ a := hX.trans ha
    have hρc : ContinuousOn (rho F ε) (Icc 0 b) := (continuous_rho hFc).continuousOn
    have hsol := hy.toSturm hFc b
    obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero (fun t _ => (exp_pos _).ne') hρc
      (continuousOn_const.mul hρc) hsol (IsSol.exists_ne hFc hy hn le_rfl (by linarith))
      ⟨ha0, hab.le⟩ ⟨by linarith, le_rfl⟩ hab hya hyb
    have hsub : Icc a d ⊆ Icc 0 b := Icc_subset_Icc ha0 hd.2
    have hsub' : Icc a d ⊆ Ici 0 := fun t ht => le_trans ha0 ht.1
    -- the comparison function
    set Q₂ : ℝ → ℝ := fun t => rho F ε t * (ε * F t - 1) with hQ₂
    have hv : IsSturmSolOn (rho F ε) Q₂ (Icc a d) (fun t => exp (-t))
        (fun t => -(rho F ε t * exp (-t))) := fun t ht => by
      have ht0 : 0 ≤ t := le_trans ha0 ht.1
      have hρd := hasDerivAt_rho (ε := ε) hFc ht0
      have he := (hasDerivAt_neg t).exp
      constructor
      · refine he.hasDerivWithinAt.congr_deriv ?_
        have : rho F ε t ≠ 0 := (exp_pos _).ne'
        field_simp
      · refine ((hρd.mul he).neg).hasDerivWithinAt.congr_deriv ?_
        simp only [hQ₂]; ring
    have hFc' : ContinuousOn F (Icc a d) := hFc.mono hsub'
    have hρc' : Continuous (rho F ε) := continuous_rho hFc
    have hQ₂c : ContinuousOn Q₂ (Icc a d) := by
      change ContinuousOn (fun t => rho F ε t * (ε * F t - 1)) (Icc a d)
      fun_prop
    rcases sturm_comparison hd.1 (fun t _ => exp_pos _) (hρc.mono hsub)
      ((continuousOn_const.mul hρc).mono hsub) hQ₂c
      (fun t ht => by
        simp only [hQ₂, Pi.mul_apply]
        have h1 := hXF t (ha.trans ht.1)
        have hρ : 0 < rho F ε t := exp_pos _
        nlinarith [mul_le_mul_of_nonneg_left h1 hρ.le])
      (hsol.mono hsub) hv hya hvd hvne with ⟨c, -, hc⟩ | ⟨-, k, hk⟩
    · exact (exp_pos _).ne' hc
    · have h := (hk a (left_mem_Icc.mpr hd.1.le)).1
      rw [hya, mul_zero] at h
      exact (exp_pos _).ne' h
  intro s hs t ht
  rcases lt_trichotomy s t with h | h | h
  · exact (key s t hs.1 h hs.2 ht.2).elim
  · exact h
  · exact (key t s ht.1 h ht.2 hs.2).elim

/-- **Spacing of zeros.** On `[0, X]`, with `ρ_min ≤ ρ`, `εμρ ≤ q` and `m = √(q/ρ_min)`,
distinct zeros of a solution with `y'(0) ≠ 0` are at least `π/m` apart. -/
lemma zeros_spacing (hFc : ContinuousOn F (Ici 0)) {μ X pm q : ℝ} (hpm : 0 < pm) (hq : 0 < q)
    (hρ : ∀ t ∈ Icc 0 X, pm ≤ rho F ε t) (hQ : ∀ t ∈ Icc 0 X, ε * μ * rho F ε t ≤ q)
    {y y' : ℝ → ℝ} (hy : IsSol F ε μ y y') (hn : y' 0 ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbX : b ≤ X) (hya : y a = 0) (hyb : y b = 0) : π / √(q / pm) ≤ b - a := by
  set m := √(q / pm) with hm
  have hm0 : 0 < m := sqrt_pos.mpr (div_pos hq hpm)
  have hm2 : pm * m ^ 2 = q := by rw [hm, sq_sqrt (div_pos hq hpm).le]; field_simp
  have hρc : ContinuousOn (rho F ε) (Icc 0 b) := (continuous_rho hFc).continuousOn
  have hsol := hy.toSturm hFc b
  obtain ⟨d, hd, hvd, hvne⟩ := exists_next_zero (fun t _ => (exp_pos _).ne') hρc
    (continuousOn_const.mul hρc) hsol (IsSol.exists_ne hFc hy hn le_rfl (by linarith))
    ⟨ha, hab.le⟩ ⟨by linarith, le_rfl⟩ hab hya hyb
  have hsub : Icc a d ⊆ Icc 0 b := Icc_subset_Icc ha hd.2
  have hsubX : Icc a d ⊆ Icc 0 X := Icc_subset_Icc ha (hd.2.trans hbX)
  suffices π / m ≤ d - a by linarith [hd.2]
  by_contra hlt
  push Not at hlt
  have hsin : IsSturmSolOn (fun _ => pm) (fun _ => q) (Icc a d) (fun t => sin (m * (t - a)))
      (fun t => pm * (m * cos (m * (t - a)))) := fun t _ => by
    have hlin : HasDerivAt (fun s => m * (s - a)) m t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul m
    constructor
    · refine ((hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv ?_
      field_simp
    · refine ((((hasDerivAt_cos _).comp t hlin).const_mul m).const_mul pm).hasDerivWithinAt
        |>.congr_deriv ?_
      rw [← hm2]; ring
  have hpos : ∀ t ∈ Ioc a d, 0 < sin (m * (t - a)) := fun t ht => by
    refine sin_pos_of_pos_of_lt_pi (mul_pos hm0 (by linarith [ht.1])) ?_
    calc m * (t - a) ≤ m * (d - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hm0.le
      _ < m * (π / m) := mul_lt_mul_of_pos_left hlt hm0
      _ = π := by field_simp
  rcases sturm_picone hd.1 (fun _ _ => hpm) (fun t ht => hρ t (hsubX ht)) continuousOn_const
    continuousOn_const (fun t ht => hQ t (hsubX ht)) (hsol.mono hsub) hsin hya hvd hvne with
    ⟨c, hc, hsc⟩ | ⟨k, hk⟩
  · exact (hpos c (Ioo_subset_Ioc_self hc)).ne' hsc
  · have h := hk d (right_mem_Icc.mpr hd.1.le)
    rw [hvd, mul_zero] at h
    exact (hpos d ⟨hd.1, le_rfl⟩).ne' h

/-- **Uniform bound on the number of zeros.** For every `M` there is `N` such that every solution
with `μ ≤ M` and `y'(0) ≠ 0` has finitely many zeros in `(0, ∞)`, at most `N`. -/
theorem zero_count_bound (hF : Drift F F' δ) (hε : 0 < ε) (M : ℝ) :
    ∃ N : ℕ, ∀ μ, μ ≤ M → ∀ y y' : ℝ → ℝ, IsSol F ε μ y y' → y' 0 ≠ 0 →
      (zeros y).Finite ∧ (zeros y).ncard ≤ N := by
  have hFc := hF.cont
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the far field
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((Drift.tendsto_atTop hF).eventually (eventually_ge_atTop ((ε * M' + 1) / ε)))
  set X₀ := max X 1 with hX₀
  have hX₀0 : 0 < X₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hXF : ∀ μ, μ ≤ M → ∀ ξ, X₀ ≤ ξ → ε * μ + 1 ≤ ε * F ξ := fun μ hμ ξ hξ => by
    have h1 := hX ξ (le_trans (le_max_left _ _) hξ)
    rw [div_le_iff₀ hε] at h1
    have : μ ≤ M' := hμ.trans (le_max_left _ _)
    nlinarith
  -- bounds for `ρ` on `[0, X₀]`
  have hρc : ContinuousOn (rho F ε) (Icc 0 X₀) := (continuous_rho hFc).continuousOn
  obtain ⟨tmin, -, htmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hX₀0.le) hρc
  obtain ⟨tmax, -, htmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX₀0.le) hρc
  set pm := rho F ε tmin with hpm
  set q := ε * M' * rho F ε tmax with hq
  have hpm0 : 0 < pm := exp_pos _
  have hq0 : 0 < q := mul_pos (mul_pos hε hM'0) (exp_pos _)
  set h := π / √(q / pm) with hh
  have hh0 : 0 < h := div_pos pi_pos (sqrt_pos.mpr (div_pos hq0 hpm0))
  set K := ⌊X₀ / h⌋₊ with hK
  refine ⟨K + 2, fun μ hμ y y' hy hn => ?_⟩
  have hρ : ∀ t ∈ Icc 0 X₀, pm ≤ rho F ε t := fun t ht => htmin ht
  have hQ : ∀ t ∈ Icc 0 X₀, ε * μ * rho F ε t ≤ q := fun t ht => by
    have h1 : ε * μ ≤ ε * M' :=
      mul_le_mul_of_nonneg_left (hμ.trans (le_max_left _ _)) hε.le
    have h2 : rho F ε t ≤ rho F ε tmax := htmax ht
    have h3 := exp_pos (ε * FastMode.Phi F t)
    calc ε * μ * rho F ε t ≤ ε * M' * rho F ε t :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ ε * M' * rho F ε tmax :=
          mul_le_mul_of_nonneg_left h2 (mul_pos hε hM'0).le
  have htail := zeros_tail_subsingleton hFc hX₀0.le (hXF μ hμ) hy hn
  -- the coding map
  set f : ℝ → ℕ := fun z => if z < X₀ then ⌊z / h⌋₊ else K + 1 with hf
  have hmaps : ∀ z ∈ zeros y, f z ∈ (Finset.range (K + 2) : Set ℕ) := fun z hz => by
    simp only [Finset.coe_range, mem_Iio, hf]
    split_ifs with h1
    · have : ⌊z / h⌋₊ ≤ K := Nat.floor_le_floor (div_le_div_of_nonneg_right h1.le hh0.le)
      omega
    · omega
  have hinj : InjOn f (zeros y) := by
    intro z hz z' hz' hfz
    by_contra hne
    -- two distinct zeros; WLOG `z < z'`
    have hsep : ∀ a b, a ∈ zeros y → b ∈ zeros y → a < b → f a ≠ f b := by
      intro a b ha hb hab
      simp only [hf]
      by_cases hbX : b < X₀
      · have haX : a < X₀ := hab.trans hbX
        simp only [haX, hbX, ↓reduceIte]
        have hsp := zeros_spacing hFc hpm0 hq0 hρ hQ hy hn ha.1.le hab hbX.le ha.2 hb.2
        have h1 : a / h + 1 ≤ b / h := by
          rw [div_add_one hh0.ne', div_le_div_iff_of_pos_right hh0]; linarith
        have h2 : ⌊a / h⌋₊ + 1 ≤ ⌊b / h⌋₊ := by
          rw [← Nat.floor_add_one (div_nonneg ha.1.le hh0.le)]
          exact Nat.floor_le_floor h1
        omega
      · simp only [hbX, ↓reduceIte]
        by_cases haX : a < X₀
        · simp only [haX, ↓reduceIte]
          have : ⌊a / h⌋₊ ≤ K := Nat.floor_le_floor (div_le_div_of_nonneg_right haX.le hh0.le)
          omega
        · simp only [haX, ↓reduceIte]
          push Not at haX hbX
          exact absurd (htail ⟨haX, ha.2⟩ ⟨hbX, hb.2⟩) hab.ne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hsep z z' hz hz' h1 hfz
    · exact hsep z' z hz' hz h1 hfz.symm
  have hfin : (zeros y).Finite :=
    Set.Finite.of_finite_image ((Finset.range (K + 2)).finite_toSet.subset
      (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z hz)) hinj
  refine ⟨hfin, ?_⟩
  have := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.range (K + 2)).finite_toSet
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-! ### Interlacing of zeros -/

lemma sign_const_Ioi {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Ioi a))
    (h : ∀ t, a < t → f t ≠ 0) : (∀ t, a < t → 0 < f t) ∨ (∀ t, a < t → f t < 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t, ht, hft⟩, ⟨s, hs, hfs⟩⟩ := hc
  have hft' : f t < 0 := lt_of_le_of_ne hft (h t ht)
  have hfs' : 0 < f s := lt_of_le_of_ne hfs (h s hs).symm
  obtain ⟨c, hc, hfc⟩ := isPreconnected_Ioi.intermediate_value (a := t) (b := s) ht hs hf
    ⟨hft'.le, hfs'.le⟩
  exact h c hc hfc

/-- The Wronskian argument on a half-line `[a, ∞)`, for positive solutions. -/
lemma tail_core (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {μ μ' : ℝ} (hμ : μ < μ')
    {φ φ' ψ ψ' : ℝ → ℝ} (hφ : IsSol F ε μ φ φ') (hψ : IsSol F ε μ' ψ ψ') {a : ℝ} (ha : 0 ≤ a)
    (hφa : φ a = 0) (hφp : ∀ t, a < t → 0 < φ t) (hψp : ∀ t, a < t → 0 < ψ t)
    (hW : Tendsto (W F ε φ φ' ψ ψ') atTop (𝓝 0)) : False := by
  have hWc := W_continuousOn hFc hφ hψ
  have hsub : Ici a ⊆ Ici 0 := Ici_subset_Ici.mpr ha
  have hsm : StrictMonoOn (W F ε φ φ' ψ ψ') (Ici a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici a) (hWc.mono hsub) ?_
    rw [interior_Ici]
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt ha ht
    rw [(hasDerivAt_W hFc hφ hψ ht0).deriv]
    exact mul_pos (mul_pos hε (by linarith))
      (mul_pos (mul_pos (exp_pos _) (hφp t ht)) (hψp t ht))
  have hsubI : Icc a (a + 1) ⊆ Ici 0 := fun t ht => le_trans ha ht.1
  have hψa : 0 ≤ ψ a :=
    (nonneg_endpoints_of_pos (by linarith : a < a + 1) (hψ.continuousOn.1.mono hsubI)
      (fun t ht => hψp t ht.1)).1
  have hφ'a : 0 ≤ φ' a :=
    nonneg_of_hasDerivWithinAt_left (by linarith : a < a + 1) ((hφ a ha).1.mono hsubI) hφa
      (fun t ht => hφp t ht.1)
  have hWa : 0 ≤ W F ε φ φ' ψ ψ' a := by
    simp only [W, hφa, zero_mul, sub_zero]
    exact mul_nonneg (exp_pos _).le (mul_nonneg hφ'a hψa)
  have h1 := hsm (mem_Ici.mpr le_rfl) (show a + 1 ∈ Ici a by simp) (by linarith)
  have h2 : W F ε φ φ' ψ ψ' (a + 1) ≤ 0 :=
    ge_of_tendsto hW (eventually_atTop.mpr ⟨a + 1, fun t ht =>
      hsm.monotoneOn (show a + 1 ∈ Ici a by simp) (show t ∈ Ici a by simp; linarith) ht⟩)
  linarith

/-- **The last gap.** If `μ < μ'`, `φ` (for `μ`) vanishes at `a ≥ 0` and nowhere on `(a, ∞)`,
and both solutions are fast, then the solution `ψ` for `μ'` vanishes somewhere in `(a, ∞)`. -/
lemma tail_zero (hF : Drift F F' δ) (hε : 0 < ε) {μ μ' : ℝ} (hμ : μ < μ')
    {φ φ' ψ ψ' : ℝ → ℝ} (hφ : IsSol F ε μ φ φ') (hφn : φ' 0 ≠ 0)
    (hφo : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) (hψ : IsSol F ε μ' ψ ψ') (hψn : ψ' 0 ≠ 0)
    (hψo : ψ =o[atTop] fun ξ => (ξ + δ) ^ (-μ')) {a : ℝ} (ha : 0 ≤ a) (hφa : φ a = 0)
    (hφne : ∀ t, a < t → φ t ≠ 0) : ∃ t, a < t ∧ ψ t = 0 := by
  have hFc := hF.cont
  by_contra hcon
  push Not at hcon
  have hsub : Ioi a ⊆ Ici 0 := fun t ht => le_trans ha (le_of_lt ht)
  have key : ∀ s₁ s₂ : ℝ, s₁ ≠ 0 → s₂ ≠ 0 → (∀ t, a < t → 0 < s₁ * φ t) →
      (∀ t, a < t → 0 < s₂ * ψ t) → False := by
    intro s₁ s₂ h₁ h₂ hp hq
    have hW := (W_tendsto hF hε (hφ.smul s₁) (Or.inr (mul_ne_zero h₁ hφn)) (hφo.const_mul_left s₁)
      (hψ.smul s₂) (Or.inr (mul_ne_zero h₂ hψn)) (hψo.const_mul_left s₂)).1
    exact tail_core hFc hε hμ (hφ.smul s₁) (hψ.smul s₂) ha (by simp [hφa]) hp hq hW
  rcases sign_const_Ioi (hφ.continuousOn.1.mono hsub) hφne with hp | hn <;>
    rcases sign_const_Ioi (hψ.continuousOn.1.mono hsub) hcon with hq | hm
  · exact key 1 1 one_ne_zero one_ne_zero (fun t ht => by simpa using hp t ht)
      (fun t ht => by simpa using hq t ht)
  · exact key 1 (-1) one_ne_zero (by norm_num) (fun t ht => by simpa using hp t ht)
      (fun t ht => by have := hm t ht; linarith)
  · exact key (-1) 1 (by norm_num) one_ne_zero (fun t ht => by have := hn t ht; linarith)
      (fun t ht => by simpa using hq t ht)
  · exact key (-1) (-1) (by norm_num) (by norm_num) (fun t ht => by have := hn t ht; linarith)
      (fun t ht => by have := hm t ht; linarith)

/-- **Oscillation theorem.** Let `μ < μ'` and let `φ`, `ψ` be fast solutions for `μ`, `μ'` with
`φ(0) = 0`, `φ'(0) ≠ 0`, `ψ'(0) ≠ 0`. Then `ψ` has strictly more zeros in `(0, ∞)` than `φ`: each
gap between consecutive zeros of `φ`, including the last, unbounded one, contains a zero of `ψ`. -/
theorem zeros_card_lt (hF : Drift F F' δ) (hε : 0 < ε) {μ μ' : ℝ} (hμ : μ < μ')
    {φ φ' ψ ψ' : ℝ → ℝ} (hφ : IsSol F ε μ φ φ') (hφ0 : φ 0 = 0) (hφn : φ' 0 ≠ 0)
    (hφo : φ =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) (hψ : IsSol F ε μ' ψ ψ') (hψn : ψ' 0 ≠ 0)
    (hψo : ψ =o[atTop] fun ξ => (ξ + δ) ^ (-μ')) :
    (zeros φ).ncard < (zeros ψ).ncard := by
  have hFc := hF.cont
  obtain ⟨N, hN⟩ := zero_count_bound hF hε μ'
  have hZ := (hN μ hμ.le φ φ' hφ hφn).1
  have hZψ := (hN μ' le_rfl ψ ψ' hψ hψn).1
  set Z := zeros φ with hZdef
  -- predecessors
  have hAfin : ∀ z, (insert (0 : ℝ) (Z ∩ Iio z)).Finite := fun z => (hZ.inter_of_left _).insert 0
  set p : ℝ → ℝ := fun z => sSup (insert (0 : ℝ) (Z ∩ Iio z)) with hp
  have hpmem : ∀ z, p z ∈ insert (0 : ℝ) (Z ∩ Iio z) := fun z =>
    (insert_nonempty _ _).csSup_mem (hAfin z)
  have hple : ∀ z, ∀ x ∈ insert (0 : ℝ) (Z ∩ Iio z), x ≤ p z := fun z x hx =>
    le_csSup (hAfin z).bddAbove hx
  have hp0 : ∀ z, 0 ≤ p z := fun z => hple z 0 (mem_insert _ _)
  have hφp : ∀ z, φ (p z) = 0 := fun z => by
    rcases hpmem z with h | h
    · rw [h]; exact hφ0
    · exact h.1.2
  have hgap : ∀ z ∈ Z, ∃ w, p z < w ∧ w < z ∧ ψ w = 0 := by
    intro z hz
    have hpz : p z < z := by
      rcases hpmem z with h | h
      · rw [h]; exact hz.1
      · exact h.2
    have hne : ∀ t ∈ Ioo (p z) z, φ t ≠ 0 := fun t ht h0 =>
      absurd (hple z t (mem_insert_of_mem _ ⟨⟨(hp0 z).trans_lt ht.1, h0⟩, ht.2⟩)) (not_le.mpr ht.1)
    have hρc : ContinuousOn (rho F ε) (Icc 0 z) := (continuous_rho hFc).continuousOn
    have hsub : Icc (p z) z ⊆ Icc 0 z := Icc_subset_Icc (hp0 z) le_rfl
    rcases sturm_comparison hpz (fun t _ => exp_pos _) (hρc.mono hsub)
      ((continuousOn_const.mul hρc).mono hsub) ((continuousOn_const.mul hρc).mono hsub)
      (fun t _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ.le hε.le)
        (exp_pos _).le)
      ((hφ.toSturm hFc z).mono hsub) ((hψ.toSturm hFc z).mono hsub) (hφp z) hz.2 hne with
      ⟨c, hc, hψc⟩ | ⟨hQ, -⟩
    · exact ⟨c, hc.1, hc.2, hψc⟩
    · exfalso
      have h := hQ z (right_mem_Icc.mpr hpz.le)
      have : ε * μ = ε * μ' := mul_right_cancel₀ (show rho F ε z ≠ 0 from (exp_pos _).ne') h
      have : μ = μ' := mul_left_cancel₀ hε.ne' this
      linarith
  choose! g hg using hgap
  -- the last gap
  have hPfin : (insert (0 : ℝ) Z).Finite := hZ.insert 0
  set P := sSup (insert (0 : ℝ) Z) with hP
  have hPmem : P ∈ insert (0 : ℝ) Z := (insert_nonempty _ _).csSup_mem hPfin
  have hPle : ∀ x ∈ insert (0 : ℝ) Z, x ≤ P := fun x hx => le_csSup hPfin.bddAbove hx
  have hP0 : 0 ≤ P := hPle 0 (mem_insert _ _)
  have hφP : φ P = 0 := by
    rcases hPmem with h | h
    · rw [h]; exact hφ0
    · exact h.2
  have hPne : ∀ t, P < t → φ t ≠ 0 := fun t ht h0 =>
    absurd (hPle t (mem_insert_of_mem _ ⟨hP0.trans_lt ht, h0⟩)) (not_le.mpr ht)
  obtain ⟨w, hw, hψw⟩ := tail_zero hF hε hμ hφ hφn hφo hψ hψn hψo hP0 hφP hPne
  -- counting
  have hinj : InjOn g Z := by
    intro z hz z' hz' hgz
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hple z' z (mem_insert_of_mem _ ⟨hz, h⟩)
      linarith [(hg z hz).2.1, (hg z' hz').1]
    · have := hple z z' (mem_insert_of_mem _ ⟨hz', h⟩)
      linarith [(hg z' hz').2.1, (hg z hz).1]
  have himg : g '' Z ⊆ zeros ψ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hp0 z).trans_lt (hg z hz).1, (hg z hz).2.2⟩
  have hwnot : w ∉ g '' Z := by
    rintro ⟨z, hz, hzw⟩
    have h1 := (hg z hz).2.1
    have h2 := hPle z (mem_insert_of_mem _ hz)
    linarith
  have hsub : insert w (g '' Z) ⊆ zeros ψ := insert_subset ⟨hP0.trans_lt hw, hψw⟩ himg
  have hcard := Set.ncard_le_ncard hsub hZψ
  rw [Set.ncard_insert_of_notMem hwnot (hZ.image g), hinj.ncard_image] at hcard
  omega

/-! ### Discreteness of the spectrum -/

/-- For an eigenvalue `μ`, the normalised shooting solution `y_μ` (`y(0) = 0`, `y'(0) = 1`) is
    fast. -/
lemma dsol_fast (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} {φ φ' : ℝ → ℝ}
    (he : IsEigen F ε μ φ φ') :
    (dsol F ε μ).1 =o[atTop] fun ξ => (ξ + δ) ^ (-μ) := by
  have hFc := hF.cont
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
  set c := φ' 0 with hc
  have hc0 : c ≠ 0 := he.2.2.1
  have heq := IsSol.unique hFc he.1 (hy.smul c) (by rw [he.2.1, hy0, mul_zero])
    (by rw [hy1, mul_one])
  have h := (he.fast hF hε).const_mul_left c⁻¹
  refine h.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩) EventuallyEq.rfl
  change c⁻¹ * φ t = _
  rw [(heq t ht).1]
  field_simp

/-- **Discreteness.** For every `M` only finitely many eigenvalues satisfy `μ ≤ M`. -/
theorem eigen_finite_below (hF : Drift F F' δ) (hε : 0 < ε) (M : ℝ) :
    {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'}.Finite := by
  have hFc := hF.cont
  obtain ⟨N, hN⟩ := zero_count_bound hF hε M
  set E := {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'} with hE
  set c : ℝ → ℕ := fun μ => (zeros (dsol F ε μ).1).ncard with hc
  have hmaps : ∀ μ ∈ E, c μ ∈ (Finset.range (N + 1) : Set ℕ) := by
    intro μ hμ
    obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hFc μ
    have := (hN μ hμ.1 _ _ hy (by rw [hy1]; exact one_ne_zero)).2
    simp only [Finset.coe_range, mem_Iio, hc]
    omega
  have hlt : ∀ μ ∈ E, ∀ μ' ∈ E, μ < μ' → c μ < c μ' := by
    rintro μ ⟨-, φ, φ', he⟩ μ' ⟨-, ψ, ψ', he'⟩ h
    obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
    obtain ⟨hy', -, hy1'⟩ := dsol_spec (ε := ε) hFc μ'
    exact zeros_card_lt hF hε h hy hy0 (by rw [hy1]; exact one_ne_zero) (dsol_fast hF hε he)
      hy' (by rw [hy1']; exact one_ne_zero) (dsol_fast hF hε he')
  have hinj : InjOn c E := by
    intro μ hμ μ' hμ' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hlt μ hμ μ' hμ' h1).ne h
    · exact (hlt μ' hμ' μ hμ h1).ne h.symm
  exact Set.Finite.of_finite_image ((Finset.range (N + 1)).finite_toSet.subset
    (by rintro _ ⟨μ, hμ, rfl⟩; exact hmaps μ hμ)) hinj

/-- **Proposition 4, the spectrum, for a general drift.** Under `Drift` and `ε > 0`:
1. there is a lowest eigenvalue `μ₁ > 0`, with an eigenfunction positive on `(0, ∞)`;
2. only finitely many eigenvalues lie below any bound `M`, so the eigenvalues form an increasing
   sequence `q₁ < q₂ < ⋯` without finite accumulation points;
3. every eigenvalue is simple;
4. (oscillation) eigenfunctions of larger eigenvalues have strictly more zeros in `(0, ∞)`. -/
theorem prop4_discrete (hF : Drift F F' δ) (hε : 0 < ε) :
    ∃ μ₁, 0 < μ₁ ∧ (∃ φ φ', IsEigen F ε μ₁ φ φ' ∧ ∀ ξ, 0 < ξ → 0 < φ ξ) ∧
      (∀ μ, (∃ φ φ', IsEigen F ε μ φ φ') → μ₁ ≤ μ) ∧
      (∀ M, {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'}.Finite) ∧
      (∀ μ φ φ' ψ ψ', IsEigen F ε μ φ φ' → IsEigen F ε μ ψ ψ' →
        ∃ c, ∀ t ∈ Ici (0 : ℝ), ψ t = c * φ t) ∧
      (∀ μ μ' φ φ' ψ ψ', μ < μ' → IsEigen F ε μ φ φ' → IsEigen F ε μ' ψ ψ' →
        (zeros φ).ncard < (zeros ψ).ncard) := by
  obtain ⟨μ₁, hμ₁, hg⟩ := exists_groundState hF hε
  obtain ⟨h1, h2, -, -, -⟩ := prop4_ground hF hε hg
  refine ⟨μ₁, hμ₁, ⟨_, _, h1, hg.pos⟩, fun μ ⟨φ, φ', he⟩ => ?_, eigen_finite_below hF hε,
    fun μ φ φ' ψ ψ' he he' => ?_, fun μ μ' φ φ' ψ ψ' h he he' => ?_⟩
  · by_contra hlt
    exact h2 μ (not_le.mp hlt) ⟨φ, φ', he⟩
  · obtain ⟨-, hmul⟩ := prop4_eigen hF hε he.1 (Or.inr he.2.2.1) (he.fast hF hε)
    obtain ⟨c, hc⟩ := hmul ψ ψ' he'
    exact ⟨c, fun t ht => (hc t ht).1⟩
  · exact zeros_card_lt hF hε h he.1 he.2.1 he.2.2.1 (he.fast hF hε) he'.1 he'.2.2.1
      (he'.fast hF hε)

/-! ### Infinitely many eigenvalues -/

/-- The number of zeros in `(0, ∞)` of the shooting solution `y_μ` (`y(0) = 0`, `y'(0) = 1`). -/
noncomputable def Zc (F : ℝ → ℝ) (ε μ : ℝ) : ℕ := (zeros (dsol F ε μ).1).ncard

lemma dsol_zeros_finite (hF : Drift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    (zeros (dsol F ε μ).1).Finite := by
  obtain ⟨N, hN⟩ := zero_count_bound hF hε μ
  obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hF.cont μ
  exact (hN μ le_rfl _ _ hy (by rw [hy1]; exact one_ne_zero)).1

/-- **Monotonicity of the zero count.** `μ ≤ μ'` implies `Z(μ) ≤ Z(μ')`. Every gap between
consecutive zeros of `y_μ`, starting at `0`, contains a zero of `y_{μ'}`. -/
theorem Zc_mono (hF : Drift F F' δ) (hε : 0 < ε) {μ μ' : ℝ} (h : μ ≤ μ') :
    Zc F ε μ ≤ Zc F ε μ' := by
  rcases h.eq_or_lt with rfl | hμ
  · exact le_rfl
  have hFc := hF.cont
  obtain ⟨hφ, hφ0, -⟩ := dsol_spec (ε := ε) hFc μ
  obtain ⟨hψ, -, -⟩ := dsol_spec (ε := ε) hFc μ'
  set φ := (dsol F ε μ).1
  set ψ := (dsol F ε μ').1
  have hZ := dsol_zeros_finite hF hε μ
  have hZψ := dsol_zeros_finite hF hε μ'
  set Z := zeros φ with hZdef
  have hAfin : ∀ z, (insert (0 : ℝ) (Z ∩ Iio z)).Finite := fun z => (hZ.inter_of_left _).insert 0
  set p : ℝ → ℝ := fun z => sSup (insert (0 : ℝ) (Z ∩ Iio z)) with hp
  have hpmem : ∀ z, p z ∈ insert (0 : ℝ) (Z ∩ Iio z) := fun z =>
    (insert_nonempty _ _).csSup_mem (hAfin z)
  have hple : ∀ z, ∀ x ∈ insert (0 : ℝ) (Z ∩ Iio z), x ≤ p z := fun z x hx =>
    le_csSup (hAfin z).bddAbove hx
  have hp0 : ∀ z, 0 ≤ p z := fun z => hple z 0 (mem_insert _ _)
  have hφp : ∀ z, φ (p z) = 0 := fun z => by
    rcases hpmem z with h | h
    · rw [h]; exact hφ0
    · exact h.1.2
  have hgap : ∀ z ∈ Z, ∃ w, p z < w ∧ w < z ∧ ψ w = 0 := by
    intro z hz
    have hpz : p z < z := by
      rcases hpmem z with h | h
      · rw [h]; exact hz.1
      · exact h.2
    have hne : ∀ t ∈ Ioo (p z) z, φ t ≠ 0 := fun t ht h0 =>
      absurd (hple z t (mem_insert_of_mem _ ⟨⟨(hp0 z).trans_lt ht.1, h0⟩, ht.2⟩)) (not_le.mpr ht.1)
    have hρc : ContinuousOn (rho F ε) (Icc 0 z) := (continuous_rho hFc).continuousOn
    have hsub : Icc (p z) z ⊆ Icc 0 z := Icc_subset_Icc (hp0 z) le_rfl
    rcases sturm_comparison hpz (fun t _ => exp_pos _) (hρc.mono hsub)
      ((continuousOn_const.mul hρc).mono hsub) ((continuousOn_const.mul hρc).mono hsub)
      (fun t _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ.le hε.le)
        (exp_pos _).le)
      ((hφ.toSturm hFc z).mono hsub) ((hψ.toSturm hFc z).mono hsub) (hφp z) hz.2 hne with
      ⟨c, hc, hψc⟩ | ⟨hQ, -⟩
    · exact ⟨c, hc.1, hc.2, hψc⟩
    · exfalso
      have h := hQ z (right_mem_Icc.mpr hpz.le)
      have : ε * μ = ε * μ' := mul_right_cancel₀ (show rho F ε z ≠ 0 from (exp_pos _).ne') h
      have : μ = μ' := mul_left_cancel₀ hε.ne' this
      linarith
  choose! g hg using hgap
  have hinj : InjOn g Z := by
    intro z hz z' hz' hgz
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hple z' z (mem_insert_of_mem _ ⟨hz, h⟩)
      linarith [(hg z hz).2.1, (hg z' hz').1]
    · have := hple z z' (mem_insert_of_mem _ ⟨hz', h⟩)
      linarith [(hg z' hz').2.1, (hg z hz).1]
  exact Set.ncard_le_ncard_of_injOn g (fun z hz => ⟨(hp0 z).trans_lt (hg z hz).1, (hg z hz).2.2⟩)
    hinj hZψ

/-- **Oscillation in a unit interval.** For every `a ≥ 0`, if `μ` is large then `y_μ` vanishes in
`[a, a + 1]` (Sturm–Picone comparison with `sin`). -/
theorem exists_zero_in (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ a) :
    ∃ M, ∀ μ, M ≤ μ → ∃ ξ ∈ Icc a (a + 1), (dsol F ε μ).1 ξ = 0 := by
  have hρc : ContinuousOn (rho F ε) (Icc a (a + 1)) := (continuous_rho hFc).continuousOn
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  set A := |A₀| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hρA : ∀ t ∈ Icc a (a + 1), rho F ε t ≤ A := fun t ht => by
    have := hA₀ t ht
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < rho F ε t from exp_pos _)] at this
    linarith [le_abs_self A₀]
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hρc
  set m := rho F ε tm with hm
  have hm0 : 0 < m := exp_pos _
  have hρm : ∀ t ∈ Icc a (a + 1), m ≤ rho F ε t := fun t ht => hmin ht
  refine ⟨π ^ 2 * A / (ε * m), fun μ hμ => ?_⟩
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  set q := ε * μ * m with hq
  have hq0 : 0 < q := by positivity
  set ω := √(q / A) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr (div_pos hq0 hA0)
  have hω2 : ω ^ 2 = q / A := Real.sq_sqrt (div_pos hq0 hA0).le
  have hπω : π ≤ ω := by
    rw [hω, ← Real.sqrt_sq Real.pi_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hA0, hq]
    have := (div_le_iff₀ (by positivity : 0 < ε * m)).mp hμ
    nlinarith
  set b := a + π / ω with hb
  have hb1 : a < b := by have := div_pos Real.pi_pos hω0; linarith
  have hb2 : b ≤ a + 1 := by
    have : π / ω ≤ 1 := (div_le_one hω0).mpr hπω
    linarith
  have hsub : Icc a b ⊆ Icc a (a + 1) := Icc_subset_Icc le_rfl hb2
  have hsub0 : Icc a b ⊆ Icc 0 (a + 1) := hsub.trans (Icc_subset_Icc ha le_rfl)
  have hu : IsSturmSolOn (fun _ => A) (fun _ => q) (Icc a b) (fun t => Real.sin (ω * (t - a)))
      (fun t => A * (ω * Real.cos (ω * (t - a)))) := by
    intro t _
    have hlin : HasDerivAt (fun t => ω * (t - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    refine ⟨((Real.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv ?_,
      ((((Real.hasDerivAt_cos _).comp t hlin).const_mul ω).const_mul A).hasDerivWithinAt.congr_deriv
        ?_⟩
    · field_simp
    · have : A * ω ^ 2 = q := by rw [hω2]; field_simp
      linear_combination (-(Real.sin (ω * (t - a)))) * this
  obtain ⟨hy, -, -⟩ := dsol_spec (ε := ε) hFc μ
  have hv := (hy.toSturm hFc (a + 1)).mono hsub0
  have hu1 : Real.sin (ω * (a - a)) = 0 := by simp
  have hub : Real.sin (ω * (b - a)) = 0 := by
    rw [hb, show ω * (a + π / ω - a) = π by field_simp; ring, Real.sin_pi]
  have hu0 : ∀ t ∈ Ioo a b, Real.sin (ω * (t - a)) ≠ 0 := fun t ht => by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω0 (by linarith [ht.1])) ?_).ne'
    calc ω * (t - a) < ω * (π / ω) := mul_lt_mul_of_pos_left (by linarith [ht.2]) hω0
      _ = π := by field_simp
  rcases sturm_picone hb1 (fun t _ => exp_pos _) (fun t ht => hρA t (hsub ht))
    (hρc.mono hsub) ((continuousOn_const.mul (continuous_rho hFc).continuousOn).mono hsub)
    (fun t ht => by
      have := hρm t (hsub ht)
      change q ≤ ε * μ * rho F ε t
      rw [hq]; exact mul_le_mul_of_nonneg_left this (by positivity))
    hu hv hu1 hub hu0 with ⟨c, hc, hvc⟩ | ⟨k, hk⟩
  · exact ⟨c, hsub (Ioo_subset_Icc_self hc), hvc⟩
  · refine ⟨a, left_mem_Icc.mpr (by linarith), ?_⟩
    rw [(hk a (left_mem_Icc.mpr hb1.le)), hu1, mul_zero]

/-- For every `k` there is `μ` with `Z(μ) ≥ k`. -/
theorem exists_Zc_ge (hF : Drift F F' δ) (hε : 0 < ε) (k : ℕ) : ∃ μ, k ≤ Zc F ε μ := by
  have hFc := hF.cont
  have hM : ∀ j : ℕ, ∃ M, ∀ μ, M ≤ μ → ∃ ξ ∈ Icc (2 * (j : ℝ) + 1) (2 * j + 1 + 1),
      (dsol F ε μ).1 ξ = 0 := fun j => exists_zero_in hFc hε (by positivity)
  choose M hM using hM
  set μ := ∑ j ∈ Finset.range k, |M j| with hμ
  have hle : ∀ j < k, M j ≤ μ := fun j hj =>
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (M i))
      (Finset.mem_range.mpr hj))
  have hξ : ∀ j < k, ∃ ξ, ξ ∈ Icc (2 * (j : ℝ) + 1) (2 * j + 1 + 1) ∧ (dsol F ε μ).1 ξ = 0 :=
    fun j hj => by obtain ⟨ξ, h1, h2⟩ := hM j μ (hle j hj); exact ⟨ξ, h1, h2⟩
  choose! ξ hξ using hξ
  refine ⟨μ, ?_⟩
  have hinj : InjOn ξ (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    have h1 := (hξ i hi).1
    have h2 := (hξ j hj).1
    rw [hij] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [h1.2, h2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [h1.1, h2.2]
  have := Set.ncard_le_ncard_of_injOn ξ (fun j hj => by
    simp only [Finset.coe_range, mem_Iio] at hj
    exact ⟨by linarith [(hξ j hj).1.1, (show (0 : ℝ) ≤ j from j.cast_nonneg)], (hξ j hj).2⟩)
    hinj (dsol_zeros_finite hF hε μ)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-- `Z(μ) = 0` for `μ ≤ 0`. -/
lemma Zc_nonpos (hF : Drift F F' δ) (hε : 0 < ε) {μ : ℝ} (hμ : μ ≤ 0) : Zc F ε μ = 0 := by
  have : zeros (dsol F ε μ).1 = ∅ := by
    ext t
    simp only [zeros, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun ht h0 => no_zero_of_nonpos hF.cont hε hμ ht h0
  rw [Zc, this, Set.ncard_empty]

/-- **The far field is stable.** If the slow amplitude `ℓ` of `y_{μ₀}` has sign `σ = ±1`, then for
some `X ≥ X₁` and all `μ` near `μ₀`, `σ y_μ > 0` on `[X, ∞)`. This is the tail argument of
`groundState_sInf`, with the uniform tail criterion `pos_of_tail` and continuous dependence on
`μ`. -/
lemma tail_near (hF : Drift F F' δ) (hε : 0 < ε) {μ₀ ℓ σ : ℝ}
    (hℓ : Tendsto (fun ξ => (ξ + δ) ^ μ₀ * (dsol F ε μ₀).1 ξ) atTop (𝓝 ℓ))
    (hℓ' : Tendsto (fun ξ => (ξ + δ) ^ (μ₀ + 1) * (dsol F ε μ₀).2 ξ) atTop (𝓝 (-(μ₀ * ℓ))))
    (hpos : 0 < σ * ℓ) (X₁ : ℝ) :
    ∃ X, X₁ ≤ X ∧ 0 < X ∧ ∃ r > 0, ∀ μ, |μ - μ₀| < r → ∀ x, X ≤ x →
      0 < σ * (dsol F ε μ).1 x := by
  have hFc := hF.cont
  set L := σ * ℓ with hL
  obtain ⟨X₀, B, hX₀, hB, hXδ, htail⟩ := pos_of_tail hF hε (R := |μ₀| + 1) (by positivity)
  set y : ℝ → ℝ := fun x => σ * (dsol F ε μ₀).1 x with hydef
  set y' : ℝ → ℝ := fun x => σ * (dsol F ε μ₀).2 x with hy'def
  have hℓy : Tendsto (fun ξ => (ξ + δ) ^ μ₀ * y ξ) atTop (𝓝 L) := by
    have := hℓ.const_mul σ
    refine this.congr fun ξ => ?_
    simp only [hydef]; ring
  have hℓy' : Tendsto (fun ξ => (ξ + δ) ^ (μ₀ + 1) * y' ξ) atTop (𝓝 (-(μ₀ * L))) := by
    have := hℓ'.const_mul σ
    rw [show σ * -(μ₀ * ℓ) = -(μ₀ * L) by rw [hL]; ring] at this
    refine this.congr fun ξ => ?_
    simp only [hy'def]; ring
  have hxd : Tendsto (fun ξ : ℝ => ξ + δ) atTop atTop :=
    tendsto_atTop_add_const_right _ δ tendsto_id
  have hTV : Tendsto (fun X => (X + δ) * tailV δ μ₀ X (y X) (y' X)) atTop (𝓝 0) := by
    have h := hℓy'.add (hℓy.const_mul μ₀)
    rw [show -(μ₀ * L) + μ₀ * L = 0 by ring] at h
    refine h.congr' (eventually_atTop.mpr ⟨1 - δ, fun X hX => ?_⟩)
    have hp : 0 < X + δ := by linarith
    simp only [tailV]
    rw [Real.rpow_add_one hp.ne']
    field_simp
  have hV : Tendsto (fun X => tailV δ μ₀ X (y X) (y' X)) atTop (𝓝 0) := by
    have h := hTV.mul (hxd.inv_tendsto_atTop)
    rw [zero_mul] at h
    refine h.congr' (eventually_atTop.mpr ⟨1 - δ, fun X hX => ?_⟩)
    have hp : 0 < X + δ := by linarith
    change (X + δ) * tailV δ μ₀ X (y X) (y' X) * (X + δ)⁻¹ = tailV δ μ₀ X (y X) (y' X)
    field_simp
  have hXV : Tendsto (fun X => X * |tailV δ μ₀ X (y X) (y' X)|) atTop (𝓝 0) := by
    have h := (hTV.sub (hV.const_mul δ)).abs
    rw [mul_zero, sub_zero, abs_zero] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun X hX => ?_⟩)
    have hX0 : 0 < X := by linarith
    rw [show (X + δ) * tailV δ μ₀ X (y X) (y' X) - δ * tailV δ μ₀ X (y X) (y' X) =
      X * tailV δ μ₀ X (y X) (y' X) by ring, abs_mul, abs_of_pos hX0]
  have hexp : Tendsto (fun X : ℝ => exp ((1 + B) / (2 * X))) atTop (𝓝 1) := by
    have h : Tendsto (fun X : ℝ => (1 + B) / (2 * X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    have h2 := (continuous_exp.tendsto 0).comp h
    rw [exp_zero] at h2
    exact h2
  have herr : Tendsto (fun X => tailErr δ B μ₀ X (y X) (y' X)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun X => 2 * (B * ((|tailW δ μ₀ X (y X)| +
        X * |tailV δ μ₀ X (y X) (y' X)|) * exp ((1 + B) / (2 * X))))) atTop
        (𝓝 (2 * (B * ((|L| + 0) * 1)))) :=
      ((((hℓy.abs.add hXV).mul hexp).const_mul B).const_mul 2)
    have h := hV.abs.add (hnum.div_atTop tendsto_id)
    rw [abs_zero, zero_add] at h
    exact h
  obtain ⟨X, hX⟩ := eventually_atTop.mp (((herr.eventually (gt_mem_nhds
    (show (0 : ℝ) < L / 4 by positivity))).and (hℓy.eventually (lt_mem_nhds
    (show 3 * L / 4 < L by linarith)))).and (eventually_ge_atTop (max (max X₀ 1) X₁)))
  obtain ⟨⟨hXerr, hXw⟩, hXge⟩ := hX X le_rfl
  have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hXge
  have hX1 : 1 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hXge
  have hXX₁ : X₁ ≤ X := (le_max_right _ _).trans hXge
  have hX0 : 0 < X := by linarith
  have hXδp : 0 < X + δ := hXδ X hXX₀
  obtain ⟨hc1, hc2⟩ := continuousAt_dsol hFc hε.le μ₀ hX0.le
  have hc1' : ContinuousAt (fun μ => σ * (dsol F ε μ).1 X) μ₀ := continuousAt_const.mul hc1
  have hc2' : ContinuousAt (fun μ => σ * (dsol F ε μ).2 X) μ₀ := continuousAt_const.mul hc2
  have hpw : ContinuousAt (fun μ : ℝ => (X + δ) ^ μ) μ₀ :=
    Real.continuousAt_const_rpow hXδp.ne'
  have hWc : ContinuousAt (fun μ => tailW δ μ X (σ * (dsol F ε μ).1 X)) μ₀ := hpw.mul hc1'
  have hVc : ContinuousAt
      (fun μ => tailV δ μ X (σ * (dsol F ε μ).1 X) (σ * (dsol F ε μ).2 X)) μ₀ :=
    hpw.mul (hc2'.add ((continuousAt_id.mul hc1').div_const _))
  have hEc : ContinuousAt
      (fun μ => tailErr δ B μ X (σ * (dsol F ε μ).1 X) (σ * (dsol F ε μ).2 X)) μ₀ :=
    hVc.abs.add (((((hWc.abs.add (continuousAt_const.mul hVc.abs)).mul
      continuousAt_const).const_mul B).const_mul 2).div_const X)
  have hev1 : ∀ᶠ μ in 𝓝 μ₀,
      tailErr δ B μ X (σ * (dsol F ε μ).1 X) (σ * (dsol F ε μ).2 X) <
        tailW δ μ X (σ * (dsol F ε μ).1 X) := by
    filter_upwards [hEc.eventually (gt_mem_nhds (show tailErr δ B μ₀ X (y X) (y' X) < L / 2
      by linarith)), hWc.eventually (lt_mem_nhds (show L / 2 < tailW δ μ₀ X (y X) by
        simp only [tailW]; linarith))] with μ h1 h2
    linarith
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.eventually_nhds_iff.mp hev1
  refine ⟨X, hXX₁, hX0, min ρ₁ 1, lt_min hρ₁ one_pos, fun μ hμ x hx => ?_⟩
  have hμ1 : |μ - μ₀| < ρ₁ := hμ.trans_le (min_le_left _ _)
  have hμ2 : |μ - μ₀| < 1 := hμ.trans_le (min_le_right _ _)
  have hR : |μ| ≤ |μ₀| + 1 := by
    have := abs_sub_abs_le_abs_sub μ μ₀; linarith
  obtain ⟨hys, -, -⟩ := dsol_spec (ε := ε) hFc μ
  have hcond := hρ₁' (show dist μ μ₀ < ρ₁ by rwa [Real.dist_eq])
  exact htail μ hR (H := fun x => σ * (dsol F ε μ).1 x) (H' := fun x => σ * (dsol F ε μ).2 x)
    (H'' := fun x => σ * (-(ε * F x * (dsol F ε μ).2 x) - ε * μ * (dsol F ε μ).1 x))
    (fun x hx => (hys.hasDerivAt hx).1.const_mul σ)
    (fun x hx => (hys.hasDerivAt hx).2.const_mul σ) (fun x _ => by ring) X hXX₀
    (by simpa only [tailErr, tailV, tailW] using hcond) x (mem_Ici.mpr hx)

/-- A sign change on `[a, b]` gives a zero in `(a, b)`. -/
lemma exists_zero_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h : f a * f b < 0) : ∃ c ∈ Ioo a b, f c = 0 := by
  have hfa : f a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  rcases lt_or_gt_of_ne hfa with ha | ha
  · have hb : 0 < f b := by nlinarith
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo hab hf ⟨ha, hb⟩
    exact ⟨c, hc, hfc⟩
  · have hb : f b < 0 := by nlinarith
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo' hab hf ⟨hb, ha⟩
    exact ⟨c, hc, hfc⟩

/-- Across a simple zero `z`, if `|f' - f'(z)| ≤ |f'(z)|/2` on `[z - h, z + h]`, then `f` takes
opposite signs at `z ± h`. -/
private lemma mul_neg_of_simple_zero {f f' : ℝ → ℝ} {z h : ℝ} (hh : 0 < h)
    (hf : ∀ x ∈ Icc (z - h) (z + h), HasDerivAt f (f' x) x) (hz : f z = 0) (hd : f' z ≠ 0)
    (hclose : ∀ t ∈ Icc (z - h) (z + h), |f' t - f' z| ≤ |f' z| / 2) :
    f (z - h) * f (z + h) < 0 := by
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : z < z + h)
    (fun t ht => (hf t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => hf x ⟨by linarith [hx.1], hx.2.le⟩)
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : z - h < z)
    (fun t ht => (hf t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun x hx => hf x ⟨hx.1.le, by linarith [hx.2]⟩)
  rw [hz] at hc₁' hc₂'
  have hp1 := hclose c₁ ⟨by linarith [hc₁.1], hc₁.2.le⟩
  have hp2 := hclose c₂ ⟨hc₂.1.le, by linarith [hc₂.2]⟩
  have hsq : 0 < f' z ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  have hsq' : |f' z| * |f' z| = f' z ^ 2 := by rw [abs_mul_abs_self, sq]
  have hsame_sign : ∀ c, |f' c - f' z| ≤ |f' z| / 2 → 0 < f' c * f' z := by
    intro c hc
    have e : f' c * f' z = f' z ^ 2 + (f' c - f' z) * f' z := by ring
    have hb : -(|f' c - f' z| * |f' z|) ≤ (f' c - f' z) * f' z := by
      rw [← abs_mul]; exact neg_abs_le _
    have hb2 : |f' c - f' z| * |f' z| ≤ |f' z| / 2 * |f' z| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    rw [e]
    nlinarith [hb, hb2, hsq', hsq]
  have hq1 := hsame_sign c₁ hp1
  have hq2 := hsame_sign c₂ hp2
  have hq : 0 < f' c₁ * f' c₂ := by
    have h12 := mul_pos hq1 hq2
    by_contra hle
    push Not at hle
    have e : f' c₁ * f' z * (f' c₂ * f' z) = (f' c₁ * f' c₂) * f' z ^ 2 := by ring
    rw [e] at h12
    nlinarith [mul_nonpos_iff.mpr (Or.inr ⟨hle, hsq.le⟩)]
  have hhne : h ≠ 0 := hh.ne'
  have hval1 : f (z + h) = h * f' c₁ := by
    rw [hc₁', show z + h - z = h by ring, sub_zero]
    field_simp
  have hval2 : f (z - h) = -(h * f' c₂) := by
    rw [hc₂', show z - (z - h) = h by ring, zero_sub]
    field_simp
  rw [hval1, hval2]
  have := mul_pos (mul_pos hh hh) hq
  nlinarith [this]

/-- A function whose derivative does not vanish on `[u, v]` has at most one zero in `(u, v)`. -/
private lemma eq_of_zeros_of_deriv_ne {f f' : ℝ → ℝ} {u v : ℝ}
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x) (hd : ∀ x ∈ Icc u v, f' x ≠ 0)
    {a b : ℝ} (ha : a ∈ Ioo u v) (hb : b ∈ Ioo u v) (hya : f a = 0) (hyb : f b = 0) :
    a = b := by
  by_contra hne
  have key : ∀ a b, a ∈ Ioo u v → b ∈ Ioo u v → a < b → f a = 0 → f b = 0 → False := by
    intro a b ha hb hab hya hyb
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_zero hab
      (fun t ht => (hf t ⟨by linarith [ha.1, ht.1], by
        linarith [hb.2, ht.2]⟩).continuousAt.continuousWithinAt)
      (by rw [hya, hyb])
      (fun x hx => hf x ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩)
    exact hd c ⟨by linarith [ha.1, hc1.1], by linarith [hb.2, hc1.2]⟩ hc2
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key a b ha hb h1 hya hyb
  · exact key b a hb ha h1 hyb hya

/-- If `|a - b| ≤ η ≤ c/2` and `c ≤ |b|`, `c > 0`, then `a` and `b` have the same sign. -/
private lemma mul_pos_of_close {a b η c : ℝ} (hc0 : 0 < c) (hc : c ≤ |b|) (hab : |a - b| ≤ η)
    (hη : η ≤ c / 2) : 0 < a * b := by
  have e : a * b = b ^ 2 + (a - b) * b := by ring
  have h4 : -(η * |b|) ≤ (a - b) * b := by
    have : |(a - b) * b| ≤ η * |b| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    linarith [neg_abs_le ((a - b) * b)]
  have h3 : b ^ 2 = |b| * |b| := by rw [abs_mul_abs_self, sq]
  have h5 : 0 < |b| * (|b| - η) := mul_pos (by linarith) (by linarith)
  rw [mul_sub] at h5
  rw [e]
  linarith [h3, h4, h5]

/-- A continuous function equal to `1` at `0` is at least `1/2` on `[0, h]` for small `h > 0`. -/
private lemma eventually_ge_half {g : ℝ → ℝ} (hg : ContinuousWithinAt g (Ici 0) 0)
    (h1 : g 0 = 1) : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 h, 1 / 2 ≤ g t := by
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousWithinAt_iff.mp hg
    (1 / 2) (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with h hh t ht
  have := hδ₀' (mem_Ici.mpr ht.1) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith
    [ht.2, hh.2])
  rw [Real.dist_eq, h1, abs_lt] at this
  linarith [this.1]

/-- Distinct points of a finite set are more than `3h` apart for small `h > 0`. -/
private lemma eventually_sep {Z : Set ℝ} (hZ : Z.Finite) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p ∈ Z ×ˢ Z, p.1 ≠ p.2 → 3 * h < |p.1 - p.2| := by
  refine ((hZ.prod hZ).eventually_all).mpr fun p _ => ?_
  by_cases hp : p.1 = p.2
  · exact Eventually.of_forall fun _ h => absurd hp h
  · have : 0 < |p.1 - p.2| / 3 := by
      have := abs_pos.mpr (sub_ne_zero.mpr hp); linarith
    filter_upwards [Ioo_mem_nhdsGT this] with h hh _
    linarith [hh.2]

/-- **Local constancy of the zero count.** If `y_{μ₀}` is not fast (its slow amplitude is not
zero), the number of zeros of `y_μ` in `(0, ∞)` is constant for `μ` near `μ₀`. In the far field
there are no zeros (`tail_near`). On `[0, X]`, each zero of `y_{μ₀}` is simple, and a `C¹`-close
`y_μ` has exactly one zero in a small window around it and none elsewhere. -/
theorem Zc_locally_const (hF : Drift F F' δ) (hε : 0 < ε) {μ₀ : ℝ}
    (hslow : ¬ ((dsol F ε μ₀).1 =o[atTop] fun ξ => (ξ + δ) ^ (-μ₀))) :
    ∃ r > 0, ∀ μ, |μ - μ₀| < r → Zc F ε μ = Zc F ε μ₀ := by
  have hFc := hF.cont
  obtain ⟨hy₀, hy₀0, hy₀1⟩ := dsol_spec (ε := ε) hFc μ₀
  set y₀ := (dsol F ε μ₀).1 with hy₀def
  set y₀' := (dsol F ε μ₀).2 with hy₀'def
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hy₀.limit hF hε
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    exact hslow (isLittleO_iff_tendsto.mpr hℓ)
  set σ : ℝ := if 0 < ℓ then 1 else -1 with hσ
  have hσℓ : 0 < σ * ℓ := by
    by_cases h : 0 < ℓ
    · simp only [hσ, h, ↓reduceIte, one_mul]
    · simp only [hσ, h, ↓reduceIte]
      push Not at h
      have := lt_of_le_of_ne h hℓ0
      linarith
  obtain ⟨X, -, hX0, r₁, hr₁, htl⟩ := tail_near hF hε hℓ hℓ' hσℓ 1
  have hne_tail : ∀ μ, |μ - μ₀| < r₁ → ∀ x, X ≤ x → (dsol F ε μ).1 x ≠ 0 :=
    fun μ hμ x hx h0 => by
      have := htl μ hμ x hx; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have hZfin := dsol_zeros_finite hF hε μ₀
  set Z₀ := zeros y₀ with hZ₀
  have hZX : ∀ z ∈ Z₀, z < X := fun z hz => by
    by_contra h
    push Not at h
    exact hne_tail μ₀ (by simp [hr₁]) z h hz.2
  -- the zeros of `y₀` are simple
  have hsimple : ∀ z ∈ Z₀, y₀' z ≠ 0 := fun z hz h0 => by
    have hsol := hy₀.toSturm hFc (z + 1)
    have hρc : ContinuousOn (rho F ε) (Icc 0 (z + 1)) := (continuous_rho hFc).continuousOn
    have := hsol.quasiDeriv_ne_zero (fun t _ => (exp_pos _).ne') hρc (continuousOn_const.mul hρc)
      (IsSol.exists_ne hFc hy₀ (by rw [hy₀1]; exact one_ne_zero) le_rfl (by linarith [hz.1]))
      ⟨hz.1.le, by linarith⟩ hz.2
    exact this (by rw [h0, mul_zero])
  have hy₀'c := hy₀.continuousOn.2
  -- the window size `h`
  have E2 := eventually_ge_half (hy₀'c 0 (mem_Ici.mpr le_rfl)) hy₀1
  have E3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ Z₀, 2 * h < z ∧ z + h ≤ X ∧
      ∀ t ∈ Icc (z - h) (z + h), |y₀' t - y₀' z| ≤ |y₀' z| / 2 := by
    refine (hZfin.eventually_all).mpr fun z hz => ?_
    have hz0 := hz.1
    have hzX := hZX z hz
    have hd : 0 < |y₀' z| / 2 := by have := abs_pos.mpr (hsimple z hz); linarith
    obtain ⟨δz, hδz, hδz'⟩ := Metric.continuousWithinAt_iff.mp (hy₀'c z (mem_Ici.mpr hz0.le))
      (|y₀' z| / 2) hd
    have hm : 0 < min (min (z / 2) (X - z)) δz := lt_min (lt_min (by linarith) (by linarith)) hδz
    filter_upwards [Ioo_mem_nhdsGT hm] with h hh
    have h1 := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 := hh.2.trans_le (min_le_right _ _)
    refine ⟨by linarith, by linarith, fun t ht => ?_⟩
    have := hδz' (x := t) (mem_Ici.mpr (by linarith [ht.1, hh.1])) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rw [Real.dist_eq] at this
    exact this.le
  have E4 := eventually_sep hZfin
  obtain ⟨h, ⟨⟨⟨hhX, hh0⟩, hhz⟩, hhp⟩, hhpos⟩ :=
    (((((show ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 X from Ioo_mem_nhdsGT hX0).and E2).and E3).and
        E4).and self_mem_nhdsWithin).exists
  have hhX' : h < X := hhX.2
  have hh0' : 0 < h := hhpos
  -- the compact set away from the zeros
  set K := Icc h X ∩ ⋂ z ∈ Z₀, {t : ℝ | h ≤ |t - z|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_biInter fun z _ => isClosed_le continuous_const
      ((continuous_id.sub continuous_const).abs))
  have hmemK : ∀ t, t ∈ K ↔ t ∈ Icc h X ∧ ∀ z ∈ Z₀, h ≤ |t - z| := fun t => by
    simp only [hK, mem_inter_iff, mem_iInter₂, mem_ofPred_eq]
  have hKne : ∀ t ∈ K, y₀ t ≠ 0 := fun t ht h0 => by
    obtain ⟨ht1, ht2⟩ := (hmemK t).mp ht
    have := ht2 t ⟨hh0'.trans_le ht1.1, h0⟩
    rw [sub_self, abs_zero] at this
    linarith
  have hKsub : K ⊆ Ici 0 := fun t ht => mem_Ici.mpr (hh0'.le.trans ((hmemK t).mp ht).1.1)
  obtain ⟨c', hc', hc'K⟩ : ∃ c' > 0, ∀ t ∈ K, c' ≤ |y₀ t| := by
    rcases K.eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun t ht => by rw [hE] at ht; exact absurd ht (notMem_empty t)⟩
    · obtain ⟨tm, htm, hmin⟩ := hKc.exists_isMinOn hE
        ((hy₀.continuousOn.1.mono hKsub).abs)
      exact ⟨|y₀ tm|, abs_pos.mpr (hKne tm htm), fun t ht => hmin ht⟩
  -- the closeness `η`
  have Eη : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ Z₀, η ≤ |y₀' z| / 4 :=
    (hZfin.eventually_all).mpr fun z hz => by
      have : 0 < |y₀' z| / 4 := by have := abs_pos.mpr (hsimple z hz); linarith
      filter_upwards [Ioo_mem_nhdsGT this] with η hη using hη.2.le
  have hmin2 : 0 < min (c' / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  obtain ⟨η, ⟨hηz, hηc⟩, hηpos⟩ := ((Eη.and (Ioo_mem_nhdsGT hmin2)).and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hηpos
  have hηc' : η ≤ c' / 2 := hηc.2.le.trans (min_le_left _ _)
  have hη4 : η ≤ 1 / 4 := hηc.2.le.trans (min_le_right _ _)
  obtain ⟨r₂, hr₂, hclose⟩ := dsol_close hFc hε.le μ₀ hX0.le hη0
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun μ hμ => ?_⟩
  have hμ1 : |μ - μ₀| < r₁ := hμ.trans_le (min_le_left _ _)
  have hμ2 : |μ - μ₀| < r₂ := hμ.trans_le (min_le_right _ _)
  obtain ⟨hy, hy0, -⟩ := dsol_spec (ε := ε) hFc μ
  set y := (dsol F ε μ).1 with hydef
  set y' := (dsol F ε μ).2 with hy'def
  have hcl : ∀ t ∈ Icc 0 X, |y t - y₀ t| ≤ η ∧ |y' t - y₀' t| ≤ η := hclose μ hμ2
  have hyd : ∀ x, 0 < x → HasDerivAt y (y' x) x := fun x hx => (hy.hasDerivAt hx).1
  have hy₀d : ∀ x, 0 < x → HasDerivAt y₀ (y₀' x) x := fun x hx => (hy₀.hasDerivAt hx).1
  have hzX : ∀ w ∈ zeros y, w < X := fun w hw => by
    by_contra hc; push Not at hc; exact hne_tail μ hμ1 w hc hw.2
  clear_value y y' y₀ y₀'
  -- no zeros in `(0, h]`
  have hA : ∀ w ∈ zeros y, h < w := fun w hw => by
    by_contra hc
    push Not at hc
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_zero hw.1
      (hy.continuousOn.1.mono fun t ht => mem_Ici.mpr ht.1) (by rw [hy0, hw.2])
      (fun x hx => hyd x hx.1)
    have h1 := hh0 c ⟨hc1.1.le, (hc1.2.trans_le hc).le⟩
    have h2 := (hcl c ⟨hc1.1.le, by linarith [hc1.2]⟩).2
    rw [hc2, abs_le] at h2
    linarith [h2.1]
  -- no zeros on `K`
  have hB : ∀ t ∈ K, y t ≠ 0 := fun t ht h0 => by
    have h1 := hc'K t ht
    have h2 := (hcl t ⟨hKsub ht, ((hmemK t).mp ht).1.2⟩).1
    rw [h0, zero_sub, abs_neg] at h2
    linarith
  -- every zero lies in a window
  have hC : ∀ w ∈ zeros y, ∃ z ∈ Z₀, |w - z| < h := fun w hw => by
    by_contra hc
    push Not at hc
    exact hB w ((hmemK w).mpr ⟨⟨(hA w hw).le, (hzX w hw).le⟩, hc⟩) hw.2
  -- windows lie in `(0, X]`
  have hwin_sub : ∀ z ∈ Z₀, ∀ t ∈ Icc (z - h) (z + h), 0 < t ∧ t ≤ X := fun z hz t ht => by
    obtain ⟨h1, h2, -⟩ := hhz z hz
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the derivative does not vanish on a window
  have hder : ∀ z ∈ Z₀, ∀ t ∈ Icc (z - h) (z + h), y' t ≠ 0 := fun z hz t ht h0 => by
    obtain ⟨-, -, h3⟩ := hhz z hz
    have e1 := h3 t ht
    have e2 := (hcl t ⟨(hwin_sub z hz t ht).1.le, (hwin_sub z hz t ht).2⟩).2
    rw [h0, zero_sub, abs_neg] at e2
    have e3 := hηz z hz
    have e4 : |y₀' z| ≤ |y₀' t| + |y₀' t - y₀' z| := by
      have := abs_sub_abs_le_abs_sub (y₀' z) (y₀' t)
      rw [abs_sub_comm] at this; linarith
    have := abs_pos.mpr (hsimple z hz)
    linarith
  -- at most one zero in a window (Rolle)
  have huniq : ∀ z ∈ Z₀, ∀ a ∈ Ioo (z - h) (z + h), ∀ b ∈ Ioo (z - h) (z + h),
      y a = 0 → y b = 0 → a = b := fun z hz a ha b hb hya hyb =>
    eq_of_zeros_of_deriv_ne (fun x hx => hyd x (hwin_sub z hz x hx).1) (hder z hz) ha hb hya hyb
  -- exactly one zero: existence by a sign change
  have hexist : ∀ z ∈ Z₀, ∃ w ∈ Ioo (z - h) (z + h), y w = 0 := by
    intro z hz
    obtain ⟨hz2h, hzhX, hz3⟩ := hhz z hz
    -- the endpoints lie in `K`
    have hend : ∀ s, (s = z - h ∨ s = z + h) → s ∈ K := by
      intro s hs
      refine (hmemK s).mpr ⟨⟨by rcases hs with rfl | rfl <;> linarith,
        by rcases hs with rfl | rfl <;> linarith⟩, fun z' hz' => ?_⟩
      by_cases hzz : z' = z
      · subst hzz; rcases hs with rfl | rfl <;> simp [abs_of_pos hh0']
      · have h3 := hhp (z, z') ⟨hz, hz'⟩ (Ne.symm hzz)
        have h4 : |z - z'| ≤ |s - z'| + |s - z| := by
          have := abs_sub_le z s z'
          rw [abs_sub_comm z s] at this; linarith
        have h5 : |s - z| = h := by
          rcases hs with rfl | rfl <;> simp [abs_of_pos hh0']
        simp only at h3
        linarith
    have hKa := hend (z - h) (Or.inl rfl)
    have hKb := hend (z + h) (Or.inr rfl)
    -- `y₀` changes sign across the window
    have hy₀sign : y₀ (z - h) * y₀ (z + h) < 0 :=
      mul_neg_of_simple_zero hh0' (fun x hx => hy₀d x (by linarith [hx.1])) hz.2 (hsimple z hz) hz3
    -- `y` has the same signs at the endpoints
    have hsame : ∀ s ∈ K, 0 < y s * y₀ s := fun s hs =>
      mul_pos_of_close hc' (hc'K s hs) (hcl s ⟨hKsub hs, ((hmemK s).mp hs).1.2⟩).1 hηc'
    have hya := hsame _ hKa
    have hyb := hsame _ hKb
    have hysign : y (z - h) * y (z + h) < 0 := by
      have key : (y (z - h) * y (z + h)) * (y₀ (z - h) * y₀ (z + h)) =
          (y (z - h) * y₀ (z - h)) * (y (z + h) * y₀ (z + h)) := by ring
      have hpos := mul_pos hya hyb
      rw [← key] at hpos
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact absurd h2 (not_lt.mpr hy₀sign.le)
      · exact h1
    exact exists_zero_of_mul_neg (by linarith)
      (hy.continuousOn.1.mono fun t ht => mem_Ici.mpr
        (hwin_sub z hz t ⟨ht.1, ht.2⟩).1.le) hysign
  -- counting
  choose! g hg using hexist
  have hgZ : ∀ z ∈ Z₀, g z ∈ zeros y := fun z hz =>
    ⟨(hwin_sub z hz (g z) ⟨(hg z hz).1.1.le, (hg z hz).1.2.le⟩).1, (hg z hz).2⟩
  have hinj : InjOn g Z₀ := by
    intro z hz z' hz' hgz
    by_contra hne
    have h3 := hhp (z, z') ⟨hz, hz'⟩ hne
    simp only at h3
    have h1 := (hg z hz).1
    have h2 := (hg z' hz').1
    rw [hgz] at h1
    have : |z - z'| < 2 * h := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  have himg : g '' Z₀ = zeros y := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hgZ z hz) fun w hw => ?_
    obtain ⟨z, hz, hwz⟩ := hC w hw
    have hwin : w ∈ Ioo (z - h) (z + h) := by
      rw [abs_lt] at hwz; exact ⟨by linarith [hwz.1], by linarith [hwz.2]⟩
    exact ⟨z, hz, huniq z hz (g z) (hg z hz).1 w hwin (hg z hz).2 hw.2⟩
  simp only [Zc]
  rw [← hydef, ← hy₀def, ← himg, hinj.ncard_image]

/-- The `k`-th shooting threshold `μ_k = inf {μ : y_μ has at least k zeros in (0, ∞)}`. -/
noncomputable def muK (F : ℝ → ℝ) (ε : ℝ) (k : ℕ) : ℝ := sInf {μ | k ≤ Zc F ε μ}

/-- **Every threshold is an eigenvalue.** For `k ≥ 1`, `μ_k` is a Dirichlet eigenvalue, with
eigenfunction `y_{μ_k}`. If `y_{μ_k}` were not fast, the zero count would be constant near `μ_k`
(`Zc_locally_const`). It is `< k` to the left of `μ_k` and `≥ k` to the right. -/
theorem muK_eigen (hF : Drift F F' δ) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    IsEigen F ε (muK F ε k) (dsol F ε (muK F ε k)).1 (dsol F ε (muK F ε k)).2 := by
  have hFc := hF.cont
  set S := {μ | k ≤ Zc F ε μ} with hS
  have hne : S.Nonempty := exists_Zc_ge hF hε k
  have hbdd : BddBelow S := ⟨0, fun μ hμ => by
    by_contra h
    push Not at h
    have h0 := Zc_nonpos hF hε h.le
    have : k ≤ Zc F ε μ := hμ
    omega⟩
  set μk := muK F ε k with hμk
  have hμkS : μk = sInf S := rfl
  have hup : ∀ μ, μk < μ → k ≤ Zc F ε μ := fun μ hμ => by
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne (by rw [← hμkS]; exact hμ)
    exact le_trans hs (Zc_mono hF hε hslt.le)
  have hdown : ∀ μ, μ < μk → ¬ k ≤ Zc F ε μ := fun μ hμ hmem =>
    absurd (csInf_le hbdd hmem) (by rw [← hμkS]; exact not_le.mpr hμ)
  have hfast : (dsol F ε μk).1 =o[atTop] fun ξ => (ξ + δ) ^ (-μk) := by
    by_contra hslow
    obtain ⟨r, hr, hc⟩ := Zc_locally_const hF hε hslow
    have h1 := hc (μk + r / 2) (by rw [abs_lt]; constructor <;> linarith)
    have h2 := hc (μk - r / 2) (by rw [abs_lt]; constructor <;> linarith)
    have h3 := hup (μk + r / 2) (by linarith)
    have h4 := hdown (μk - r / 2) (by linarith)
    omega
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μk
  exact ⟨hy, hy0, by rw [hy1]; exact one_ne_zero,
    fast_mem hF hε hy (Or.inr (by rw [hy1]; exact one_ne_zero)) hfast⟩

/-- The thresholds are unbounded: `μ_k ≥ M` as soon as `k > N(M)`. -/
theorem muK_unbounded (hF : Drift F F' δ) (hε : 0 < ε) (M : ℝ) :
    ∃ k, 1 ≤ k ∧ M ≤ muK F ε k := by
  have hFc := hF.cont
  obtain ⟨N, hN⟩ := zero_count_bound hF hε M
  refine ⟨N + 1, by omega, le_csInf (exists_Zc_ge hF hε (N + 1)) fun μ hμ => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hFc μ
  have := (hN μ hlt.le _ _ hy (by rw [hy1]; exact one_ne_zero)).2
  have h' : N + 1 ≤ Zc F ε μ := hμ
  simp only [Zc] at h'
  omega

/-- **Infinitely many eigenvalues.** For every drift satisfying `Drift` and `ε > 0`, the set of
Dirichlet eigenvalues is infinite and unbounded above. -/
theorem eigen_infinite (hF : Drift F F' δ) (hε : 0 < ε) :
    {μ | ∃ φ φ', IsEigen F ε μ φ φ'}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨k, hk, hMk⟩ := muK_unbounded hF hε (M + 1)
  have := hM ⟨_, _, muK_eigen hF hε hk⟩
  linarith

/-- **Proposition 4: the spectrum of `T`, for a general drift.** Under `Drift` and `ε > 0`, the
Dirichlet eigenvalues `q = εμ` form an infinite sequence `q₁ < q₂ < ⋯ → ∞`:
1. the least eigenvalue `μ₁ > 0` has an eigenfunction positive on `(0, ∞)`;
2. every bounded set of eigenvalues is finite (no finite accumulation point);
3. the set of eigenvalues is infinite and unbounded above;
4. every eigenvalue is simple;
5. eigenfunctions of larger eigenvalues have strictly more zeros in `(0, ∞)`.
The paper obtains discreteness from a compact embedding. Here it follows from Sturm oscillation
theory. -/
theorem prop4_spectrum (hF : Drift F F' δ) (hε : 0 < ε) :
    ∃ μ₁, 0 < μ₁ ∧ (∃ φ φ', IsEigen F ε μ₁ φ φ' ∧ ∀ ξ, 0 < ξ → 0 < φ ξ) ∧
      (∀ μ, (∃ φ φ', IsEigen F ε μ φ φ') → μ₁ ≤ μ) ∧
      (∀ M, {μ | μ ≤ M ∧ ∃ φ φ', IsEigen F ε μ φ φ'}.Finite) ∧
      {μ | ∃ φ φ', IsEigen F ε μ φ φ'}.Infinite ∧
      (∀ M, ∃ μ, M ≤ μ ∧ ∃ φ φ', IsEigen F ε μ φ φ') ∧
      (∀ μ φ φ' ψ ψ', IsEigen F ε μ φ φ' → IsEigen F ε μ ψ ψ' →
        ∃ c, ∀ t ∈ Ici (0 : ℝ), ψ t = c * φ t) ∧
      (∀ μ μ' φ φ' ψ ψ', μ < μ' → IsEigen F ε μ φ φ' → IsEigen F ε μ' ψ ψ' →
        (zeros φ).ncard < (zeros ψ).ncard) := by
  obtain ⟨μ₁, h1, h2, h3, h4, h5, h6⟩ := prop4_discrete hF hε
  refine ⟨μ₁, h1, h2, h3, h4, eigen_infinite hF hε, fun M => ?_, h5, h6⟩
  obtain ⟨k, hk, hMk⟩ := muK_unbounded hF hε M
  exact ⟨_, hMk, _, _, muK_eigen hF hε hk⟩

end Nanofluid.Spectrum
