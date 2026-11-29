/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.StartupEvolution

/-!
Existence of a positive ground state for a general drift (the spectral input of Proposition 4).

The paper obtains the lowest eigenvalue `q₁` of `T = -d²/dξ² + V` from discreteness of its
spectrum. Here a ground state is constructed by shooting, without operator theory. Let `y_μ` solve
`y'' + εF y' + εμ y = 0` with `y(0) = 0`, `y'(0) = 1`, and let `μ₁ = inf S`, where `S` is the set of
`μ` for which `y_μ` vanishes somewhere in `(0, ∞)`. Then `y_{μ₁}` is a positive ground state
(`exists_groundState`). The ingredients:

* **Tail estimates uniform in `μ`** (`Drift.setup_unif`, `slow_tail`, `pos_of_tail`): for
  `|μ| ≤ R` and large `X`, a solution whose slow variable `w = (ξ+δ)^μ y` is large compared with its
  derivative at `X` stays positive on `[X, ∞)`;
* **Continuous dependence on `μ`** on compact intervals (`sol_close`, by Grönwall's inequality);
* **Oscillation for large `μ`** (`exists_zero_of_large`): the Sturm–Picone theorem
  (`ODE.sturm_picone`) against `sin`;
* **Nonoscillation for `μ ≤ 0`** (`no_zero_of_nonpos`): `ODE.subsingleton_zeros_of_Q_nonpos`.

If `y_{μ₁}` had a nonzero slow amplitude, the tail estimate and continuous dependence would make
`y_μ > 0` on `(0, ∞)` for all `μ` near `μ₁`, contradicting `μ₁ = inf S`. With
`Spectral.prop4_ground`, every conclusion of Proposition 4 that was conditional on a ground state
becomes unconditional (`prop4_general`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory

namespace Nanofluid.GroundStateExistence

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Spectral Nanofluid.Modes
open Nanofluid.Asymptotic ODE

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-! ### Pointwise tail bounds -/

/-- **Monotone sandwich, pointwise.** If `|w'| ≤ g = Φ'` on `[X, ∞)` and `Φ → 0`, then
`|w x - w X| ≤ -Φ X` for `x ≥ X`. -/
lemma abs_sub_le_of_abs_deriv_le {w V Φ g : ℝ → ℝ} {X : ℝ}
    (hw : ∀ x ∈ Ici X, HasDerivAt w (V x) x) (hΦ : ∀ x ∈ Ici X, HasDerivAt Φ (g x) x)
    (hVg : ∀ x ∈ Ici X, |V x| ≤ g x) (hΦlim : Tendsto Φ atTop (𝓝 0)) :
    ∀ x ∈ Ici X, |w x - w X| ≤ -Φ X := by
  have hIoi : ∀ x ∈ Ioi X, x ∈ Ici X := fun x hx => mem_Ici.mpr (mem_Ioi.mp hx).le
  have hup : MonotoneOn (fun x => w x + Φ x) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt (g' := fun x => V x + g x)
      (fun x hx => ((hw x hx).fun_add (hΦ x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hw x (hIoi x hx)).fun_add (hΦ x (hIoi x hx)))
      (fun x hx => by linarith [neg_abs_le (V x), hVg x (hIoi x hx)])
  have hdn : MonotoneOn (fun x => Φ x - w x) (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt (g' := fun x => g x - V x)
      (fun x hx => ((hΦ x hx).fun_sub (hw x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hΦ x (hIoi x hx)).fun_sub (hw x (hIoi x hx)))
      (fun x hx => by linarith [le_abs_self (V x), hVg x (hIoi x hx)])
  have hΦmono : MonotoneOn Φ (Ici X) :=
    monotoneOn_Ici_of_hasDerivAt (g' := g)
      (fun x hx => (hΦ x hx).continuousAt.continuousWithinAt)
      (fun x hx => hΦ x (hIoi x hx))
      (fun x hx => (abs_nonneg _).trans (hVg x (hIoi x hx)))
  have hΦle : ∀ x ∈ Ici X, Φ x ≤ 0 := fun x hx =>
    ge_of_tendsto hΦlim (eventually_atTop.mpr ⟨x, fun y hy =>
      hΦmono hx (mem_Ici.mpr ((mem_Ici.mp hx).trans hy)) hy⟩)
  intro x hx
  have h1 : w X + Φ X ≤ w x + Φ x := hup (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
  have h2 : Φ X - w X ≤ Φ x - w x := hdn (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
  have h3 := hΦle x hx
  rw [abs_le]; constructor <;> linarith

/-- **Two-scale lemma, pointwise.** Under the hypotheses of `SlowMode.two_scale`,
`|w x - w X| ≤ |V X| + 2BM/X` for all `x ≥ X`, with `M = (|w X| + X|V X|) e^{(1+B)/(2X)}`. -/
theorem two_scale_tail {w V V' a a' b : ℝ → ℝ} {X₀ B : ℝ} (hX₀ : 0 < X₀) (hB : 0 ≤ B)
    (hw : ∀ x ∈ Ici X₀, HasDerivAt w (V x) x) (hV : ∀ x ∈ Ici X₀, HasDerivAt V (V' x) x)
    (hode : ∀ x ∈ Ici X₀, V' x = -(a x * V x) - b x * w x)
    (ha : ∀ x ∈ Ici X₀, HasDerivAt a (a' x) x)
    (hb : ∀ x ∈ Ici X₀, |x ^ 2 * b x| ≤ B)
    (ha1 : ∀ x ∈ Ici X₀, (1 + B) / 2 + 1 / x ≤ a x) (ha2 : ∀ x ∈ Ici X₀, 1 ≤ a x)
    (hcond : ∀ x ∈ Ici X₀, 4 * a x / x + 2 * a' x ≤ a x ^ 2) {X : ℝ} (hX : X₀ ≤ X) :
    ∀ x ∈ Ici X, |w x - w X| ≤
      |V X| + 2 * (B * ((|w X| + X * |V X|) * exp ((1 + B) / (2 * X)))) / X := by
  have hsub : Ici X ⊆ Ici X₀ := Ici_subset_Ici.mpr hX
  have hXpos : 0 < X := lt_of_lt_of_le hX₀ hX
  set M := (|w X| + X * |V X|) * exp ((1 + B) / (2 * X)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hwM := energy_bound hXpos hB (fun x hx => hw x (hsub hx)) (fun x hx => hV x (hsub hx))
    (fun x hx => hode x (hsub hx)) (fun x hx => hb x (hsub hx)) (fun x hx => ha1 x (hsub hx))
  have hxpos : ∀ x ∈ Ici X, 0 < x := fun x hx => lt_of_lt_of_le hXpos hx
  have hdf := decay_forced (Z := V) (Z' := V') (a := a) (a' := a') (f := fun x => -(b x * w x))
    (X := X) (C := B * M) hXpos (mul_nonneg hB hM0) (fun x hx => hV x (hsub hx))
    (fun x hx => by rw [hode x (hsub hx)]; ring) (fun x hx => ha x (hsub hx))
    (fun x hx => ha2 x (hsub hx)) (fun x hx => hcond x (hsub hx)) (fun x hx => by
      have hx0 := hxpos x hx
      rw [abs_neg, le_div_iff₀ (by positivity)]
      have e : |b x * w x| * x ^ 2 = |x ^ 2 * b x| * |w x| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < x ^ 2)]; ring
      rw [e]
      exact mul_le_mul (hb x (hsub hx)) (hwM x hx) (abs_nonneg _) hB)
  have hVb : ∀ x ∈ Ici X, |V x| ≤ |V X| * exp (-(x - X)) + 2 * (B * M) / x ^ 2 := by
    intro x hx
    have h := hdf x hx
    have hx0 := hxpos x hx
    have ha1x := ha2 x (hsub hx)
    have : 2 * (B * M) / (x ^ 2 * a x) ≤ 2 * (B * M) / x ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg x]
    linarith
  set Φ : ℝ → ℝ := fun x => -(|V X| * exp (-(x - X))) - 2 * (B * M) * x⁻¹ with hΦ
  have hΦd : ∀ x ∈ Ici X, HasDerivAt Φ (|V X| * exp (-(x - X)) + 2 * (B * M) / x ^ 2) x := by
    intro x hx
    have hx0 := (hxpos x hx).ne'
    have h1 := ((((hasDerivAt_id x).sub_const X).fun_neg.exp).const_mul |V X|).fun_neg
    have h2 := (hasDerivAt_inv hx0).const_mul (2 * (B * M))
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [id]; field_simp; ring
  have hΦlim : Tendsto Φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => exp (-(x - X))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-X) tendsto_id)
    have h2 := (h1.const_mul |V X|).neg.sub (tendsto_inv_atTop_zero.const_mul (2 * (B * M)))
    simpa [hΦ] using h2
  have hbd := abs_sub_le_of_abs_deriv_le (fun x hx => hw x (hsub hx)) hΦd hVb hΦlim
  have : -Φ X = |V X| + 2 * (B * M) / X := by
    simp only [hΦ, sub_self, neg_zero, exp_zero, mul_one]; field_simp; ring
  intro x hx
  linarith [hbd x hx]

/-- **Uniform setup.** For `|μ| ≤ R`, one choice of `X₀` and `B` works in the two-scale lemma for
every such `μ`. -/
lemma _root_.Nanofluid.SlowMode.Drift.setup_unif (hF : Drift F F' δ) (hε : 0 < ε) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ X₀ B : ℝ, 0 < X₀ ∧ 0 ≤ B ∧ ∀ μ, |μ| ≤ R → ∀ x ∈ Ici X₀, 0 < x + δ ∧
      HasDerivAt (coefA F ε μ δ) (coefA' F' ε μ δ x) x ∧
      (1 + B) / 2 + 1 / x ≤ coefA F ε μ δ x ∧ 1 ≤ coefA F ε μ δ x ∧
      4 * coefA F ε μ δ x / x + 2 * coefA' F' ε μ δ x ≤ coefA F ε μ δ x ^ 2 ∧
      |x ^ 2 * coefB F ε μ δ x| ≤ B := by
  obtain ⟨K, hK⟩ := hF.rem.bound
  set K' := max K 0 with hK'
  set B := 4 * (R * (R + 1)) + 2 * (ε * R * K') with hB
  have hB0 : 0 ≤ B := by positivity
  set A₁ := 2 * ε + 2 * R with hA₁
  set Am := max (max ((1 + B) / 2 + 1) 1) (4 * A₁) with hAm
  have hr0 : Tendsto (fun ξ => F ξ - ξ - δ) atTop (𝓝 0) :=
    hF.rem.trans_tendsto tendsto_inv_atTop_zero
  have hεF : Tendsto (fun ξ => ε * F ξ) atTop atTop := by
    have h2 : Tendsto (fun ξ => ε * (F ξ - ξ - δ) + ε * δ) atTop (𝓝 (ε * 0 + ε * δ)) :=
      (hr0.const_mul ε).add_const _
    refine (tendsto_id.const_mul_atTop hε).atTop_add h2 |>.congr' ?_
    filter_upwards with ξ
    simp only [id]; ring
  have hF'ev : ∀ᶠ ξ in atTop, F' ξ ∈ Icc (0 : ℝ) 2 :=
    hF.deriv_tendsto.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((((eventually_ge_atTop (2 * |δ| + 1)).and
    (eventually_ge_atTop 8)).and hK).and hF'ev).and (tendsto_atTop.mp hεF (Am + 2 * R)))
  refine ⟨max N 1, B, by positivity, hB0, fun μ hμ x hx => ?_⟩
  obtain ⟨⟨⟨⟨hx1, hx8⟩, hrK⟩, hF'x⟩, hax⟩ := hN x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hδ := abs_nonneg δ
  have hxδ1 : 1 ≤ x + δ := by linarith [neg_abs_le δ]
  have hxδ2 : x ≤ 2 * (x + δ) := by linarith [neg_abs_le δ]
  have hpos : 0 < x + δ := by linarith
  have hμR : |μ| ≤ R := hμ
  have hcoef : 2 * μ / (x + δ) ≤ 2 * R := by
    rw [div_le_iff₀ hpos]; nlinarith [le_abs_self μ, abs_nonneg μ]
  have haA : Am ≤ coefA F ε μ δ x := by simp only [coefA]; linarith
  have ha1 : (1 + B) / 2 + 1 ≤ coefA F ε μ δ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) haA
  have ha2 : 1 ≤ coefA F ε μ δ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haA
  have ha3 : 4 * A₁ ≤ coefA F ε μ δ x := le_trans (le_max_right _ _) haA
  refine ⟨hpos, ?_, ?_, ha2, ?_, ?_⟩
  · have h := ((hF.hasDeriv x hx0).const_mul ε).fun_sub
      ((((hasDerivAt_id x).add_const δ).inv hpos.ne').const_mul (2 * μ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [coefA', id]; field_simp; ring
    · filter_upwards with y; simp only [coefA, id, div_eq_mul_inv, Pi.inv_apply]
  · have : 1 / x ≤ 1 := by rw [div_le_one hx0]; linarith
    linarith
  · set a := coefA F ε μ δ x
    have ha' : coefA' F' ε μ δ x ≤ A₁ := by
      simp only [coefA', hA₁]
      have h1 : ε * F' x ≤ 2 * ε := by nlinarith [hF'x.2]
      have h2 : 2 * μ / (x + δ) ^ 2 ≤ 2 * R := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ (x + δ) ^ 2 := by nlinarith
        nlinarith [le_abs_self μ, abs_nonneg μ]
      linarith
    have h4 : 4 * a / x ≤ a / 2 := by
      rw [div_le_iff₀ hx0]; nlinarith
    nlinarith
  · have hr : |F x - x - δ| * x ≤ K' := by
      have h := hrK
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx0] at h
      have h' : |F x - x - δ| ≤ K' * x⁻¹ :=
        h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc |F x - x - δ| * x ≤ K' * x⁻¹ * x := mul_le_mul_of_nonneg_right h' hx0.le
        _ = K' := by field_simp
    have e : x ^ 2 * coefB F ε μ δ x =
        μ * (μ + 1) * (x ^ 2 / (x + δ) ^ 2) - ε * μ * ((F x - x - δ) * x) * (x / (x + δ)) := by
      simp only [coefB]; field_simp
    have t1 : x ^ 2 / (x + δ) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have t2 : x / (x + δ) ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    have t1' : 0 ≤ x ^ 2 / (x + δ) ^ 2 := by positivity
    have t2' : 0 ≤ x / (x + δ) := by positivity
    have hK'0 : 0 ≤ K' := le_max_right _ _
    have hμμ : |μ * (μ + 1)| ≤ R * (R + 1) := by
      rw [abs_mul]
      exact mul_le_mul hμR ((abs_add_le μ 1).trans (by rw [abs_one]; linarith))
        (abs_nonneg _) hR
    rw [e]
    calc |μ * (μ + 1) * (x ^ 2 / (x + δ) ^ 2) - ε * μ * ((F x - x - δ) * x) * (x / (x + δ))|
        ≤ |μ * (μ + 1) * (x ^ 2 / (x + δ) ^ 2)| +
            |ε * μ * ((F x - x - δ) * x) * (x / (x + δ))| := abs_sub _ _
      _ = |μ * (μ + 1)| * (x ^ 2 / (x + δ) ^ 2) +
            ε * |μ| * (|F x - x - δ| * x) * (x / (x + δ)) := by
          rw [abs_mul (μ * (μ + 1)), abs_of_nonneg t1', abs_mul (ε * μ * ((F x - x - δ) * x)),
            abs_mul (ε * μ), abs_mul ε, abs_mul (F x - x - δ), abs_of_pos hε, abs_of_pos hx0,
            abs_of_nonneg t2']
      _ ≤ (R * (R + 1)) * 4 + ε * R * K' * 2 := by gcongr
      _ = B := by rw [hB]; ring

/-- **Tail positivity.** For `|μ| ≤ R` there are `X₀, B` such that every solution of
`H'' + εFH' + εμH = 0` whose slow variable `w = (ξ+δ)^μ H` and `V = w'` at some `X ≥ X₀` satisfy
`|V X| + 2B(|w X| + X|V X|)e^{(1+B)/(2X)}/X < w X` is positive on `[X, ∞)`. -/
theorem pos_of_tail (hF : Drift F F' δ) (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ X₀ B : ℝ, 0 < X₀ ∧ 0 ≤ B ∧ (∀ x ∈ Ici X₀, 0 < x + δ) ∧ ∀ μ, |μ| ≤ R →
      ∀ {H H' H'' : ℝ → ℝ}, (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x) →
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x) →
      (∀ x ∈ Ioi (0 : ℝ), H'' x + ε * F x * H' x + ε * μ * H x = 0) → ∀ X, X₀ ≤ X →
      |(X + δ) ^ μ * (H' X + μ * H X / (X + δ))| +
        2 * (B * ((|(X + δ) ^ μ * H X| + X * |(X + δ) ^ μ * (H' X + μ * H X / (X + δ))|) *
          exp ((1 + B) / (2 * X)))) / X < (X + δ) ^ μ * H X →
      ∀ x ∈ Ici X, 0 < H x := by
  obtain ⟨X₀, B, hX₀, hB, hset⟩ := hF.setup_unif hε hR
  refine ⟨X₀, B, hX₀, hB, fun x hx => (hset 0 (by simpa using hR) x hx).1,
    fun μ hμ H H' H'' hH hH' hode X hX hcond x hx => ?_⟩
  have hset' := hset μ hμ
  have hpos : ∀ x ∈ Ici X₀, 0 < x := fun x hx => lt_of_lt_of_le hX₀ hx
  have htr := fun x (hx : x ∈ Ici X₀) => slow_transform (F := F) (ε := ε) (μ := μ)
    (hset' x hx).1 (hH x (hpos x hx)) (hH' x (hpos x hx)) (hode x (hpos x hx))
  have hbd := two_scale_tail (w := fun ξ => (ξ + δ) ^ μ * H ξ)
    (V := fun ξ => (ξ + δ) ^ μ * (H' ξ + μ * H ξ / (ξ + δ)))
    (V' := fun x => -(coefA F ε μ δ x * ((x + δ) ^ μ * (H' x + μ * H x / (x + δ)))) -
        coefB F ε μ δ x * ((x + δ) ^ μ * H x))
    (a := coefA F ε μ δ) (a' := coefA' F' ε μ δ) (b := coefB F ε μ δ) hX₀ hB
    (fun x hx => (htr x hx).1) (fun x hx => (htr x hx).2) (fun x _ => rfl)
    (fun x hx => (hset' x hx).2.1) (fun x hx => (hset' x hx).2.2.2.2.2)
    (fun x hx => (hset' x hx).2.2.1) (fun x hx => (hset' x hx).2.2.2.1)
    (fun x hx => (hset' x hx).2.2.2.2.1) hX x hx
  have hxX : X₀ ≤ x := hX.trans hx
  have hwx : 0 < (x + δ) ^ μ * H x := by
    have := (abs_le.mp hbd).1
    linarith
  exact pos_of_mul_pos_right hwx (Real.rpow_pos_of_pos (hset' x hxX).1 μ).le


/-! ### Continuous dependence on `μ` -/

/-- **Continuous dependence on the parameter (Grönwall).** Two solutions with the same data at `0`,
for parameters `μ₀` and `μ`, satisfy on `[0, T]`
`(H - H₀)² + (H' - H₀')² ≤ (ε |μ - μ₀| M₀)² T e^{(2 + ε|μ| + 2εM_F) T}`,
where `|F| ≤ M_F` and `|H₀| ≤ M₀` on `[0, T]`. -/
theorem sol_close (hε : 0 ≤ ε) {μ₀ μ T MF M₀ : ℝ} (hT : 0 ≤ T)
    {H₀ H₀' H H' : ℝ → ℝ} (h₀ : IsSol F ε μ₀ H₀ H₀') (h : IsSol F ε μ H H')
    (hd0 : H 0 = H₀ 0) (hd1 : H' 0 = H₀' 0)
    (hMF : ∀ t ∈ Icc 0 T, |F t| ≤ MF) (hM₀ : ∀ t ∈ Icc 0 T, |H₀ t| ≤ M₀) :
    ∀ t ∈ Icc 0 T, (H t - H₀ t) ^ 2 + (H' t - H₀' t) ^ 2 ≤
      (ε * |μ - μ₀| * M₀) ^ 2 * T * exp ((2 + ε * |μ| + 2 * ε * MF) * T) := by
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF 0 (left_mem_Icc.mpr hT))
  have hC0 : 0 ≤ 2 + ε * |μ| + 2 * ε * MF :=
    add_nonneg (add_nonneg two_pos.le (mul_nonneg hε (abs_nonneg _)))
      (mul_nonneg (mul_nonneg two_pos.le hε) hMF0)
  set κ := ε * |μ - μ₀| * M₀ with hκ
  set C := 2 + ε * |μ| + 2 * ε * MF with hC
  set E : ℝ → ℝ := fun t => (H t - H₀ t) ^ 2 + (H' t - H₀' t) ^ 2 with hE
  set E' : ℝ → ℝ := fun t => 2 * (H t - H₀ t) * (H' t - H₀' t) +
    2 * (H' t - H₀' t) * ((-(ε * F t * H' t) - ε * μ * H t) - (-(ε * F t * H₀' t) - ε * μ₀ * H₀ t))
    with hE'
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hEd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t := fun t ht => by
    have h1 := ((h t ht.1).1.mono hsub).sub ((h₀ t ht.1).1.mono hsub)
    have h2 := ((h t ht.1).2.mono hsub).sub ((h₀ t ht.1).2.mono hsub)
    exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by simp only [hE', Pi.sub_apply]; ring)
  -- `E' ≤ C E + κ²`
  have hkey : ∀ t ∈ Icc 0 T, E' t ≤ C * E t + κ ^ 2 := by
    intro t ht
    set a := H t - H₀ t
    set b := H' t - H₀' t
    have hMFt : |F t| ≤ MF := hMF t ht
    have hκt : |ε * (μ - μ₀) * H₀ t| ≤ κ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (hM₀ t ht) (by positivity)
    have e : E' t = 2 * a * b - 2 * ε * F t * b ^ 2 - 2 * ε * μ * (a * b) -
        2 * (ε * (μ - μ₀) * H₀ t) * b := by simp only [hE', a, b]; ring
    have h1 : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b
    have h2 : -(2 * ε * μ * (a * b)) ≤ ε * |μ| * (a ^ 2 + b ^ 2) := by
      have hab : |2 * (a * b)| ≤ a ^ 2 + b ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
      have := neg_abs_le (ε * μ * (2 * (a * b)))
      rw [abs_mul, abs_mul, abs_of_nonneg hε] at this
      nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg hε (abs_nonneg μ))]
    have h3 : -(2 * ε * F t * b ^ 2) ≤ 2 * ε * MF * b ^ 2 := by
      have := neg_abs_le (F t)
      nlinarith [mul_nonneg (mul_nonneg hε (sq_nonneg b)) (by linarith : 0 ≤ MF + F t)]
    have h4 : -(2 * (ε * (μ - μ₀) * H₀ t) * b) ≤ κ ^ 2 + b ^ 2 := by
      set c := ε * (μ - μ₀) * H₀ t
      have hc2 : c ^ 2 ≤ κ ^ 2 := by
        rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hκt 2
      nlinarith [sq_nonneg (c + b)]
    have hE : E t = a ^ 2 + b ^ 2 := rfl
    have h5 : 0 ≤ a ^ 2 + 2 * ε * MF * a ^ 2 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hε) hMF0) (sq_nonneg a)
      nlinarith [sq_nonneg a]
    rw [e, hE, hC]
    linarith [h1, h2, h3, h4, h5]
  -- Grönwall: `E e^{-Ct} - κ² t` is antitone
  set g : ℝ → ℝ := fun t => E t * exp (-(C * t)) - κ ^ 2 * t with hg
  have hgd : ∀ t ∈ Icc 0 T, HasDerivWithinAt g
      (E' t * exp (-(C * t)) + E t * (exp (-(C * t)) * -C) - κ ^ 2 * 1) (Icc 0 T) t :=
    fun t ht => ((hEd t ht).mul (((hasDerivAt_id t).const_mul C).neg.exp.congr_deriv
      (by simp)).hasDerivWithinAt).sub ((hasDerivAt_id t).const_mul (κ ^ 2)).hasDerivWithinAt
  have hanti : AntitoneOn g (Icc 0 T) := antitoneOn_Icc_of_hasDerivWithinAt hgd fun t ht => by
    have htI := Ioo_subset_Icc_self ht
    have he := exp_pos (-(C * t))
    have he1 : exp (-(C * t)) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ C := hC0
      nlinarith [ht.1]
    have := hkey t htI
    have hE0 : 0 ≤ E t := by positivity
    nlinarith [sq_nonneg κ]
  have h0 : g 0 = 0 := by simp [hg, hE, hd0, hd1]
  intro t ht
  have hgt := hanti (left_mem_Icc.mpr hT) ht ht.1
  rw [h0] at hgt
  have he := exp_pos (C * t)
  have hEt : E t * exp (-(C * t)) ≤ κ ^ 2 * t := by simp only [hg] at hgt; linarith
  have hEt' : E t ≤ κ ^ 2 * t * exp (C * t) := by
    have := mul_le_mul_of_nonneg_right hEt he.le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  calc E t ≤ κ ^ 2 * t * exp (C * t) := hEt'
    _ ≤ κ ^ 2 * T * exp (C * T) := by
      have hC0' : 0 ≤ C := hC0
      gcongr
      · exact ht.2
      · exact ht.2

open Classical in
/-- The Dirichlet solution `y_μ` with `y(0) = 0`, `y'(0) = 1` (chosen once and for all). -/
noncomputable def dsol (F : ℝ → ℝ) (ε μ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  if h : ∃ p : (ℝ → ℝ) × (ℝ → ℝ), IsSol F ε μ p.1 p.2 ∧ p.1 0 = 0 ∧ p.2 0 = 1 then
    Classical.choose h else (0, 0)

lemma dsol_spec (hFc : ContinuousOn F (Ici 0)) (μ : ℝ) :
    IsSol F ε μ (dsol F ε μ).1 (dsol F ε μ).2 ∧ (dsol F ε μ).1 0 = 0 ∧ (dsol F ε μ).2 0 = 1 := by
  have hex : ∃ p : (ℝ → ℝ) × (ℝ → ℝ), IsSol F ε μ p.1 p.2 ∧ p.1 0 = 0 ∧ p.2 0 = 1 := by
    obtain ⟨H, H', h, h0, h1⟩ := exists_sol hFc ε μ 0 1
    exact ⟨(H, H'), h, h0, h1⟩
  simp only [dsol, hex, dite_true]
  exact Classical.choose_spec hex

/-- **Uniform continuity of `μ ↦ y_μ` on `[0, T]`.** -/
theorem dsol_close (hFc : ContinuousOn F (Ici 0)) (hε : 0 ≤ ε) (μ₁ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ μ, |μ - μ₁| < ρ → ∀ t ∈ Icc 0 T,
      |(dsol F ε μ).1 t - (dsol F ε μ₁).1 t| ≤ η ∧ |(dsol F ε μ).2 t - (dsol F ε μ₁).2 t| ≤ η := by
  obtain ⟨h₁, h₁0, h₁1⟩ := dsol_spec (ε := ε) hFc μ₁
  have hsubT : Icc (0 : ℝ) T ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFc.mono hsubT)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h₁.continuousOn.1.mono hsubT)
  set C₁ := 2 + ε * (|μ₁| + 1) + 2 * ε * |MF| with hC₁
  set K := (ε * |M₀|) ^ 2 * T * exp (C₁ * T) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min 1 (η / (K + 1)), lt_min one_pos (by positivity), fun μ hμ t ht => ?_⟩
  obtain ⟨h, h0, h1⟩ := dsol_spec (ε := ε) hFc μ
  have hμ1 : |μ - μ₁| < 1 := hμ.trans_le (min_le_left _ _)
  have hμ2 : |μ - μ₁| < η / (K + 1) := hμ.trans_le (min_le_right _ _)
  have hμabs : |μ| ≤ |μ₁| + 1 := by
    have := abs_sub_abs_le_abs_sub μ μ₁; linarith
  have hb := sol_close hε hT h₁ h (by rw [h0, h₁0]) (by rw [h1, h₁1])
    (fun t ht => (Real.norm_eq_abs _ ▸ hMF t ht).trans (le_abs_self _))
    (fun t ht => (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_abs_self _)) t ht
  have hC : 2 + ε * |μ| + 2 * ε * |MF| ≤ C₁ := by rw [hC₁]; nlinarith
  have hbound : (ε * |μ - μ₁| * |M₀|) ^ 2 * T * exp ((2 + ε * |μ| + 2 * ε * |MF|) * T) ≤
      |μ - μ₁| ^ 2 * K := by
    rw [hK]
    have := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hT)
    have e : (ε * |μ - μ₁| * |M₀|) ^ 2 = |μ - μ₁| ^ 2 * (ε * |M₀|) ^ 2 := by ring
    rw [e]
    have : 0 ≤ |μ - μ₁| ^ 2 * (ε * |M₀|) ^ 2 * T := by positivity
    nlinarith
  have hsmall : |μ - μ₁| ^ 2 * K ≤ η ^ 2 := by
    have h1' : |μ - μ₁| ^ 2 ≤ (η / (K + 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hμ2.le 2
    have h2' : (η / (K + 1)) ^ 2 * K ≤ η ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg η, sq_nonneg K]
    nlinarith
  have hE := hb.trans (hbound.trans hsmall)
  have hsq : ∀ z : ℝ, z ^ 2 ≤ η ^ 2 → |z| ≤ η := fun z hz => by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hη.le]; exact Real.sqrt_le_sqrt hz
  exact ⟨hsq _ (by nlinarith [sq_nonneg ((dsol F ε μ).2 t - (dsol F ε μ₁).2 t)]),
    hsq _ (by nlinarith [sq_nonneg ((dsol F ε μ).1 t - (dsol F ε μ₁).1 t)])⟩

/-! ### Oscillation for large `μ`, none for `μ ≤ 0` -/

/-- **Oscillation for large `μ`.** For `μ` large, `y_μ` vanishes somewhere in `[1, 2]`
(Sturm–Picone comparison with `sin`). -/
theorem exists_zero_of_large (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) :
    ∃ M, ∀ μ, M ≤ μ → ∃ ξ ∈ Icc (1 : ℝ) 2, (dsol F ε μ).1 ξ = 0 := by
  have hρc : ContinuousOn (rho F ε) (Icc 1 2) := (continuous_rho hFc).continuousOn
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  set A := |A₀| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hρA : ∀ t ∈ Icc (1 : ℝ) 2, rho F ε t ≤ A := fun t ht => by
    have := hA₀ t ht
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < rho F ε t from exp_pos _)] at this
    linarith [le_abs_self A₀]
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr one_le_two) hρc
  set m := rho F ε tm with hm
  have hm0 : 0 < m := exp_pos _
  have hρm : ∀ t ∈ Icc (1 : ℝ) 2, m ≤ rho F ε t := fun t ht => hmin ht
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
  set b := 1 + π / ω with hb
  have hb1 : 1 < b := by have := div_pos Real.pi_pos hω0; linarith
  have hb2 : b ≤ 2 := by
    have : π / ω ≤ 1 := (div_le_one hω0).mpr hπω
    linarith
  have hsub : Icc 1 b ⊆ Icc (1 : ℝ) 2 := Icc_subset_Icc le_rfl hb2
  have hsub0 : Icc 1 b ⊆ Icc 0 2 := hsub.trans (Icc_subset_Icc zero_le_one le_rfl)
  -- the comparison function `sin (ω (t - 1))` for `(A u')' + q u = 0`
  have hu : IsSturmSolOn (fun _ => A) (fun _ => q) (Icc 1 b) (fun t => Real.sin (ω * (t - 1)))
      (fun t => A * (ω * Real.cos (ω * (t - 1)))) := by
    intro t _
    have hlin : HasDerivAt (fun t => ω * (t - 1)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul ω
    refine ⟨((Real.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv ?_,
      ((((Real.hasDerivAt_cos _).comp t hlin).const_mul ω).const_mul A).hasDerivWithinAt.congr_deriv
        ?_⟩
    · field_simp
    · have : A * ω ^ 2 = q := by rw [hω2]; field_simp
      linear_combination (-(Real.sin (ω * (t - 1)))) * this
  obtain ⟨hy, -, -⟩ := dsol_spec (ε := ε) hFc μ
  have hv := (hy.toSturm hFc 2).mono hsub0
  have hu1 : Real.sin (ω * (1 - 1)) = 0 := by simp
  have hub : Real.sin (ω * (b - 1)) = 0 := by
    rw [hb, show ω * (1 + π / ω - 1) = π by field_simp; ring, Real.sin_pi]
  have hu0 : ∀ t ∈ Ioo 1 b, Real.sin (ω * (t - 1)) ≠ 0 := fun t ht => by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω0 (by linarith [ht.1])) ?_).ne'
    calc ω * (t - 1) < ω * (π / ω) := mul_lt_mul_of_pos_left (by linarith [ht.2]) hω0
      _ = π := by field_simp
  rcases sturm_picone hb1 (fun t _ => exp_pos _) (fun t ht => hρA t (hsub ht))
    (hρc.mono hsub) ((continuousOn_const.mul (continuous_rho hFc).continuousOn).mono
      (Icc_subset_Icc le_rfl hb2 |>.trans (subset_refl _)) |>.mono (subset_refl _))
    (fun t ht => by
      have := hρm t (hsub ht)
      change q ≤ ε * μ * rho F ε t
      rw [hq]; exact mul_le_mul_of_nonneg_left this (by positivity))
    hu hv hu1 hub hu0 with ⟨c, hc, hvc⟩ | ⟨k, hk⟩
  · exact ⟨c, hsub (Ioo_subset_Icc_self hc), hvc⟩
  · refine ⟨1, left_mem_Icc.mpr one_le_two, ?_⟩
    rw [(hk 1 (left_mem_Icc.mpr hb1.le)), hu1, mul_zero]

/-- **No zero for `μ ≤ 0`.** For `μ ≤ 0`, `y_μ` has no zero in `(0, ∞)`. -/
theorem no_zero_of_nonpos (hFc : ContinuousOn F (Ici 0)) (hε : 0 < ε) {μ : ℝ} (hμ : μ ≤ 0)
    {ξ : ℝ} (hξ : 0 < ξ) : (dsol F ε μ).1 ξ ≠ 0 := by
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
  intro hzero
  have hv := hy.toSturm hFc ξ
  have hρc : ContinuousOn (rho F ε) (Icc 0 ξ) := (continuous_rho hFc).continuousOn
  have hnt : ∃ t ∈ Icc 0 ξ, (dsol F ε μ).1 t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hd := (hy 0 (mem_Ici.mpr le_rfl)).1.mono (Icc_subset_Ici_self : Icc (0 : ℝ) ξ ⊆ Ici 0)
    have h0 : HasDerivWithinAt (dsol F ε μ).1 0 (Icc 0 ξ) 0 :=
      (hasDerivWithinAt_const 0 _ (0 : ℝ)).congr (fun s hs => hcon s hs)
        (hcon 0 (left_mem_Icc.mpr hξ.le))
    have := (uniqueDiffOn_Icc hξ 0 (left_mem_Icc.mpr hξ.le)).eq_deriv _ hd h0
    rw [hy1] at this
    exact one_ne_zero this
  have hsing := subsingleton_zeros_of_Q_nonpos (fun t _ => exp_pos _) hρc
    (continuousOn_const.mul hρc)
    (fun t _ => mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε.le hμ)
      (exp_pos _).le) hv hnt
  have := hsing ⟨left_mem_Icc.mpr hξ.le, hy0⟩ ⟨right_mem_Icc.mpr hξ.le, hzero⟩
  exact hξ.ne this


/-! ### Construction of the ground state -/

/-- `μ ↦ y_μ(X)` and `μ ↦ y_μ'(X)` are continuous. -/
lemma continuousAt_dsol (hFc : ContinuousOn F (Ici 0)) (hε : 0 ≤ ε) (μ₁ : ℝ) {X : ℝ}
    (hX : 0 ≤ X) : ContinuousAt (fun μ => (dsol F ε μ).1 X) μ₁ ∧
      ContinuousAt (fun μ => (dsol F ε μ).2 X) μ₁ := by
  constructor <;>
  · refine Metric.continuousAt_iff.mpr fun η hη => ?_
    obtain ⟨ρ, hρ, h⟩ := dsol_close hFc hε μ₁ hX (half_pos hη)
    refine ⟨ρ, hρ, fun μ hμ => ?_⟩
    have := h μ (by rwa [Real.dist_eq] at hμ) X (right_mem_Icc.mpr hX)
    rw [Real.dist_eq]
    linarith [this.1, this.2]

/-- The set of `μ` for which `y_μ` vanishes somewhere in `(0, ∞)`. -/
def zeroSet (F : ℝ → ℝ) (ε : ℝ) : Set ℝ := {μ | ∃ ξ, 0 < ξ ∧ (dsol F ε μ).1 ξ = 0}

/-- Outside `zeroSet`, `y_μ > 0` on `(0, ∞)`. -/
lemma pos_of_not_mem (hFc : ContinuousOn F (Ici 0)) {μ : ℝ} (hμ : μ ∉ zeroSet F ε) :
    ∀ ξ, 0 < ξ → 0 < (dsol F ε μ).1 ξ := by
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ
  have hne : ∀ ξ, 0 < ξ → (dsol F ε μ).1 ξ ≠ 0 := fun ξ hξ h => hμ ⟨ξ, hξ, h⟩
  obtain ⟨ξ₀, hξ₀, hyξ₀⟩ : ∃ ξ₀, 0 < ξ₀ ∧ 0 < (dsol F ε μ).1 ξ₀ := by
    have hd := (hy 0 (mem_Ici.mpr le_rfl)).1.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
    have hsl : Tendsto (slope _ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 _) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hd
    rw [hy1] at hsl
    obtain ⟨ξ₀, hξ₀, hpos⟩ := ((hsl.eventually (lt_mem_nhds one_pos)).and
      self_mem_nhdsWithin).exists
    refine ⟨ξ₀, hpos, ?_⟩
    rw [slope_def_field, hy0, sub_zero, sub_zero] at hξ₀
    exact (div_pos_iff_of_pos_right hpos).mp hξ₀
  intro ξ hξ
  by_contra hle
  push Not at hle
  have hlt : (dsol F ε μ).1 ξ < 0 := lt_of_le_of_ne hle (hne ξ hξ)
  have hsub : uIcc ξ₀ ξ ⊆ Ici 0 := fun t ht => by
    rcases le_total ξ₀ ξ with h | h
    · rw [uIcc_of_le h] at ht; exact mem_Ici.mpr (hξ₀.le.trans ht.1)
    · rw [uIcc_of_ge h] at ht; exact mem_Ici.mpr (hξ.le.trans ht.1)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hy.continuousOn.1.mono hsub)
    (mem_uIcc.mpr (Or.inr ⟨hlt.le, hyξ₀.le⟩))
  have hcpos : 0 < c := by
    rcases le_total ξ₀ ξ with h | h
    · rw [uIcc_of_le h] at hc; exact hξ₀.trans_le hc.1
    · rw [uIcc_of_ge h] at hc; exact hξ.trans_le hc.1
  exact hne c hcpos hc0

/-- If `y_μ ≥ 0` on `(0, ∞)`, then `y_μ > 0` there (zeros of nontrivial solutions are simple). -/
lemma pos_of_nonneg (hFc : ContinuousOn F (Ici 0)) {μ : ℝ}
    (hnn : ∀ ξ, 0 < ξ → 0 ≤ (dsol F ε μ).1 ξ) : ∀ ξ, 0 < ξ → 0 < (dsol F ε μ).1 ξ := by
  obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hFc μ
  intro ξ₀ hξ₀
  refine lt_of_le_of_ne (hnn ξ₀ hξ₀) fun h0 => ?_
  have hd := (hy.hasDerivAt hξ₀).1
  have hmin : IsLocalMin (dsol F ε μ).1 ξ₀ := by
    filter_upwards [Ioi_mem_nhds hξ₀] with t ht
    rw [← h0]; exact hnn t ht
  have hd0 : (dsol F ε μ).2 ξ₀ = 0 := hmin.hasDerivAt_eq_zero hd
  have hsol := hy.toSturm hFc (ξ₀ + 1)
  have hρc : ContinuousOn (rho F ε) (Icc 0 (ξ₀ + 1)) := (continuous_rho hFc).continuousOn
  have hz := hsol.eq_zero_of_eq_zero (fun t _ => (exp_pos _).ne') hρc
    (continuousOn_const.mul hρc) ⟨hξ₀.le, by linarith⟩ h0.symm (by rw [hd0, mul_zero]) 0
    ⟨le_rfl, by linarith⟩
  have := hz.2
  rw [hy1, mul_one] at this
  exact (exp_pos _).ne' this

/-- The quantities of the tail criterion `pos_of_tail`. -/
noncomputable def tailW (δ μ X h : ℝ) : ℝ := (X + δ) ^ μ * h

/-- The derivative of the slow variable, as in `pos_of_tail`. -/
noncomputable def tailV (δ μ X h h' : ℝ) : ℝ := (X + δ) ^ μ * (h' + μ * h / (X + δ))

/-- The error term of the tail criterion `pos_of_tail`. -/
noncomputable def tailErr (δ B μ X h h' : ℝ) : ℝ :=
  |tailV δ μ X h h'| + 2 * (B * ((|tailW δ μ X h| + X * |tailV δ μ X h h'|) *
    exp ((1 + B) / (2 * X)))) / X

/-- For `μ = 0`, `y_0` is increasing: `ρ y_0' ≡ 1`. -/
lemma monotone_dsol_zero (hFc : ContinuousOn F (Ici 0)) :
    MonotoneOn (dsol F ε 0).1 (Ici 0) := by
  obtain ⟨hy, -, hy1⟩ := dsol_spec (ε := ε) hFc 0
  have hU : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, rho F ε t * (dsol F ε 0).2 t = rho F ε 0 := by
    intro T hT t ht
    have hsol := hy.toSturm hFc T
    have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun t => rho F ε t * (dsol F ε 0).2 t) 0
        (Icc 0 T) s := fun s hs => (hsol s hs).2.congr_deriv (by ring)
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    have := le_antisymm
      (antitoneOn_Icc_of_hasDerivWithinAt (f' := fun _ => 0) hd (fun _ _ => le_rfl) h0 ht ht.1)
      (monotoneOn_Icc_of_hasDerivWithinAt (f' := fun _ => 0) hd (fun _ _ => le_rfl) h0 ht ht.1)
    simp only at this
    rw [hy1, mul_one] at this
    exact this
  have hpos : ∀ t, 0 ≤ t → 0 < (dsol F ε 0).2 t := fun t ht => by
    have h := hU t ht t (right_mem_Icc.mpr ht)
    have hρ : 0 < rho F ε t := exp_pos _
    have hρ0 : 0 < rho F ε 0 := exp_pos _
    by_contra hle; push Not at hle
    nlinarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hy.continuousOn.1 ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (hy.hasDerivAt ht).1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hy.hasDerivAt ht).1.deriv]
    exact (hpos t (le_of_lt ht)).le

/-- **Existence of a positive ground state.** For a drift satisfying `Drift`, there is `μ₁ > 0`
such that the solution with `y(0) = 0`, `y'(0) = 1` is a positive ground state: it vanishes at
the wall, is positive on `(0, ∞)`, and has zero slow amplitude. Hence `q₁ = εμ₁ > 0` is the lowest
Dirichlet eigenvalue (`Spectral.prop4_ground`). -/
theorem groundState_sInf (hF : Drift F F' δ) (hε : 0 < ε) :
    0 < sInf (zeroSet F ε) ∧
      GroundState F ε δ (sInf (zeroSet F ε)) (dsol F ε (sInf (zeroSet F ε))).1
      (dsol F ε (sInf (zeroSet F ε))).2 := by
  have hFc := hF.cont
  set S := zeroSet F ε with hS
  -- `S` is nonempty and bounded below by `0`
  obtain ⟨M, hM⟩ := exists_zero_of_large hFc hε
  have hSne : S.Nonempty := by
    obtain ⟨ξ, hξ, h0⟩ := hM (max M 1) (le_max_left _ _)
    exact ⟨max M 1, ξ, by linarith [hξ.1], h0⟩
  have hSpos : ∀ μ ∈ S, 0 < μ := fun μ ⟨ξ, hξ, h0⟩ => by
    by_contra hle; push Not at hle
    exact no_zero_of_nonpos hFc hε hle hξ h0
  have hSb : BddBelow S := ⟨0, fun μ hμ => (hSpos μ hμ).le⟩
  set μ₁ := sInf S with hμ₁
  have hμ₁0 : 0 ≤ μ₁ := le_csInf hSne fun μ hμ => (hSpos μ hμ).le
  obtain ⟨hy, hy0, hy1⟩ := dsol_spec (ε := ε) hFc μ₁
  -- `y ≥ 0`, hence `y > 0`, on `(0, ∞)`
  have hnn : ∀ ξ, 0 < ξ → 0 ≤ (dsol F ε μ₁).1 ξ := by
    intro ξ hξ
    by_contra hneg
    push Not at hneg
    obtain ⟨ρ, hρ, hclose⟩ := dsol_close hFc hε.le μ₁ hξ.le
      (show 0 < -(dsol F ε μ₁).1 ξ / 2 by linarith)
    have hμ : μ₁ - ρ / 2 ∉ S := notMem_of_lt_csInf (by linarith) hSb
    have h1 := pos_of_not_mem hFc hμ ξ hξ
    have h2 := (hclose (μ₁ - ρ / 2) (by rw [abs_lt]; constructor <;> linarith) ξ
      (right_mem_Icc.mpr hξ.le)).1
    rw [abs_le] at h2
    linarith [h2.2]
  have hpos := pos_of_nonneg hFc hnn
  -- the slow amplitude vanishes
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hy.limit hF hε
  have hℓ0 : ℓ = 0 := by
    by_contra hℓne
    have hℓnn : 0 ≤ ℓ := ge_of_tendsto hℓ (eventually_atTop.mpr ⟨max 1 (1 - δ), fun x hx =>
      mul_nonneg (Real.rpow_nonneg (by linarith [le_max_right 1 (1 - δ)]) _)
        (hpos x (by linarith [le_max_left 1 (1 - δ)])).le⟩)
    have hℓpos : 0 < ℓ := lt_of_le_of_ne hℓnn (Ne.symm hℓne)
    obtain ⟨X₀, B, hX₀, hB, hXδ, htail⟩ := pos_of_tail hF hε (R := |μ₁| + 1) (by positivity)
    -- along `μ₁`: `w → ℓ`, `V → 0`, `X V → 0`, so the error term tends to `0`
    set y := (dsol F ε μ₁).1 with hydef
    set y' := (dsol F ε μ₁).2 with hy'def
    have hxd : Tendsto (fun ξ : ℝ => ξ + δ) atTop atTop :=
      tendsto_atTop_add_const_right _ δ tendsto_id
    have hTV : Tendsto (fun X => (X + δ) * tailV δ μ₁ X (y X) (y' X)) atTop (𝓝 0) := by
      have h := hℓ'.add (hℓ.const_mul μ₁)
      rw [show -(μ₁ * ℓ) + μ₁ * ℓ = 0 by ring] at h
      refine h.congr' (eventually_atTop.mpr ⟨1 - δ, fun X hX => ?_⟩)
      have hp : 0 < X + δ := by linarith
      simp only [tailV]
      rw [Real.rpow_add_one hp.ne']
      field_simp
    have hV : Tendsto (fun X => tailV δ μ₁ X (y X) (y' X)) atTop (𝓝 0) := by
      have h := hTV.mul (hxd.inv_tendsto_atTop)
      rw [zero_mul] at h
      refine h.congr' (eventually_atTop.mpr ⟨1 - δ, fun X hX => ?_⟩)
      have hp : 0 < X + δ := by linarith
      change (X + δ) * tailV δ μ₁ X (y X) (y' X) * (X + δ)⁻¹ = tailV δ μ₁ X (y X) (y' X)
      field_simp
    have hXV : Tendsto (fun X => X * |tailV δ μ₁ X (y X) (y' X)|) atTop (𝓝 0) := by
      have h := (hTV.sub (hV.const_mul δ)).abs
      rw [mul_zero, sub_zero, abs_zero] at h
      refine h.congr' (eventually_atTop.mpr ⟨1, fun X hX => ?_⟩)
      have hX0 : 0 < X := by linarith
      rw [show (X + δ) * tailV δ μ₁ X (y X) (y' X) - δ * tailV δ μ₁ X (y X) (y' X) =
        X * tailV δ μ₁ X (y X) (y' X) by ring, abs_mul, abs_of_pos hX0]
    have hexp : Tendsto (fun X : ℝ => exp ((1 + B) / (2 * X))) atTop (𝓝 1) := by
      have h : Tendsto (fun X : ℝ => (1 + B) / (2 * X)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
      have h2 := (continuous_exp.tendsto 0).comp h
      rw [exp_zero] at h2
      exact h2
    have herr : Tendsto (fun X => tailErr δ B μ₁ X (y X) (y' X)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun X => 2 * (B * ((|tailW δ μ₁ X (y X)| +
          X * |tailV δ μ₁ X (y X) (y' X)|) * exp ((1 + B) / (2 * X))))) atTop
          (𝓝 (2 * (B * ((|ℓ| + 0) * 1)))) :=
        ((((hℓ.abs.add hXV).mul hexp).const_mul B).const_mul 2)
      have h := hV.abs.add (hnum.div_atTop tendsto_id)
      rw [abs_zero, zero_add] at h
      exact h
    obtain ⟨X, hX⟩ := eventually_atTop.mp (((herr.eventually (gt_mem_nhds
      (show (0 : ℝ) < ℓ / 4 by positivity))).and (hℓ.eventually (lt_mem_nhds
      (show 3 * ℓ / 4 < ℓ by linarith)))).and (eventually_ge_atTop (max X₀ 1)))
    obtain ⟨⟨hXerr, hXw⟩, hXge⟩ := hX X le_rfl
    have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hXge
    have hX1 : 1 ≤ X := (le_max_right _ _).trans hXge
    have hX0 : 0 < X := by linarith
    have hXδp : 0 < X + δ := hXδ X hXX₀
    -- continuity in `μ` at the fixed point `X`
    obtain ⟨hc1, hc2⟩ := continuousAt_dsol hFc hε.le μ₁ hX0.le
    have hpw : ContinuousAt (fun μ : ℝ => (X + δ) ^ μ) μ₁ :=
      Real.continuousAt_const_rpow hXδp.ne'
    have hWc : ContinuousAt (fun μ => tailW δ μ X ((dsol F ε μ).1 X)) μ₁ := hpw.mul hc1
    have hVc : ContinuousAt (fun μ => tailV δ μ X ((dsol F ε μ).1 X) ((dsol F ε μ).2 X)) μ₁ :=
      hpw.mul (hc2.add ((continuousAt_id.mul hc1).div_const _))
    have hEc : ContinuousAt (fun μ => tailErr δ B μ X ((dsol F ε μ).1 X) ((dsol F ε μ).2 X))
        μ₁ := hVc.abs.add (((((hWc.abs.add (continuousAt_const.mul hVc.abs)).mul
          continuousAt_const).const_mul B).const_mul 2).div_const X)
    have hev1 : ∀ᶠ μ in 𝓝 μ₁, tailErr δ B μ X ((dsol F ε μ).1 X) ((dsol F ε μ).2 X) <
        tailW δ μ X ((dsol F ε μ).1 X) := by
      filter_upwards [hEc.eventually (gt_mem_nhds (show tailErr δ B μ₁ X (y X) (y' X) < ℓ / 2
        by linarith)), hWc.eventually (lt_mem_nhds (show ℓ / 2 < tailW δ μ₁ X (y X) by
          simp only [tailW]; linarith))] with μ h1 h2
      linarith
    obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.eventually_nhds_iff.mp hev1
    -- positivity on `(0, X]` for `μ` near `μ₁`
    obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousWithinAt_iff.mp
      (hy 0 (mem_Ici.mpr le_rfl)).2.continuousWithinAt (1 / 4) (by norm_num)
    set τ := min (δ₀ / 2) (X / 2) with hτ
    have hτ0 : 0 < τ := lt_min (by linarith) (by linarith)
    have hτX : τ ≤ X := (min_le_right _ _).trans (by linarith)
    have hy'τ : ∀ s ∈ Icc 0 τ, 3 / 4 < y' s := by
      intro s hs
      have h := hδ₀' (mem_Ici.mpr hs.1) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2, min_le_left (δ₀ / 2) (X / 2)])
      rw [Real.dist_eq, hy1, abs_lt] at h
      linarith [h.1]
    obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hτX)
      (hy.continuousOn.1.mono fun t ht => mem_Ici.mpr (hτ0.le.trans ht.1))
    set m := y tm with hm
    have hm0 : 0 < m := hpos tm (hτ0.trans_le htm.1)
    obtain ⟨ρ₂, hρ₂, hclose⟩ := dsol_close hFc hε.le μ₁ hX0.le
      (show 0 < min (m / 2) (1 / 4) by positivity)
    -- an element of `S` close to `μ₁`
    set ρ := min (min ρ₁ ρ₂) 1 with hρdef
    have hρ0 : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) one_pos
    obtain ⟨s, hsS, hslt⟩ := exists_lt_of_csInf_lt hSne (show μ₁ < μ₁ + ρ by linarith)
    have hsge : μ₁ ≤ s := csInf_le hSb hsS
    have hsρ : |s - μ₁| < ρ := by rw [abs_lt]; constructor <;> linarith
    have hs1 : |s - μ₁| < ρ₁ := hsρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : |s - μ₁| < ρ₂ := hsρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : |s - μ₁| < 1 := hsρ.trans_le (min_le_right _ _)
    have hR : |s| ≤ |μ₁| + 1 := by
      have := abs_sub_abs_le_abs_sub s μ₁; linarith
    obtain ⟨ξ, hξ, hξ0⟩ := hsS
    obtain ⟨hys, hys0, -⟩ := dsol_spec (ε := ε) hFc s
    -- `y_s > 0` on `[X, ∞)` by the tail criterion
    have hcond := hρ₁' (show dist s μ₁ < ρ₁ by rwa [Real.dist_eq])
    have htl := htail s hR (H := (dsol F ε s).1) (H' := (dsol F ε s).2)
      (H'' := fun x => -(ε * F x * (dsol F ε s).2 x) - ε * s * (dsol F ε s).1 x)
      (fun x hx => (hys.hasDerivAt hx).1) (fun x hx => (hys.hasDerivAt hx).2)
      (fun x _ => by ring) X hXX₀ (by simpa only [tailErr, tailV, tailW] using hcond)
    have hcl := hclose s hs2
    -- `y_s > 0` on `(0, X)` by closeness to `y`
    have hpos_s : ∀ t, 0 < t → 0 < (dsol F ε s).1 t := by
      intro t ht
      rcases le_or_gt X t with h | h
      · exact htl t (mem_Ici.mpr h)
      rcases le_or_gt τ t with h' | h'
      · have h1 := (hcl t ⟨ht.le, h.le⟩).1
        have h2 : m ≤ y t := hmin ⟨h', h.le⟩
        rw [abs_le] at h1
        have := min_le_left (m / 2) (1 / 4)
        linarith [h1.1]
      · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (dsol F ε s).1 (dsol F ε s).2 ht
          (hys.continuousOn.1.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
          (fun x hx => (hys.hasDerivAt hx.1).1)
        have hcI : c ∈ Icc 0 τ := ⟨hc.1.le, (hc.2.trans h').le⟩
        have h1 := (hcl c ⟨hc.1.le, hcI.2.trans hτX⟩).2
        have h2 := hy'τ c hcI
        rw [abs_le] at h1
        have h3 := min_le_right (m / 2) (1 / 4)
        have hd : 0 < (dsol F ε s).2 c := by linarith [h1.1]
        rw [hc', hys0, sub_zero, sub_zero] at hd
        exact (div_pos_iff_of_pos_right ht).mp hd
    exact (hpos_s ξ hξ).ne' hξ0
  have hfast : (dsol F ε μ₁).1 =o[atTop] fun ξ => (ξ + δ) ^ (-μ₁) := by
    rw [hℓ0] at hℓ; exact isLittleO_iff_tendsto.mpr hℓ
  refine ⟨lt_of_le_of_ne hμ₁0 fun h0 => ?_, ⟨hy, hy0, fun ξ hξ => hpos ξ hξ, hfast⟩⟩
  -- `μ₁ ≠ 0`: for `μ = 0`, `y_0` is increasing, so its slow amplitude `lim y_0` is positive
  have hmono := monotone_dsol_zero (ε := ε) hFc
  have hlim := hℓ
  rw [hℓ0, ← h0] at hlim
  simp only [Real.rpow_zero, one_mul] at hlim
  have h1 := pos_of_not_mem hFc (μ := 0) (fun h => lt_irrefl _ (hSpos 0 h)) 1 one_pos
  have := ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun x hx =>
    hmono (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hx)) hx⟩)
  linarith


/-- **Existence of a positive ground state** (existential form of `groundState_sInf`). -/
theorem exists_groundState (hF : Drift F F' δ) (hε : 0 < ε) :
    ∃ μ₁, 0 < μ₁ ∧ GroundState F ε δ μ₁ (dsol F ε μ₁).1 (dsol F ε μ₁).2 :=
  ⟨_, groundState_sInf hF hε⟩

/-- **Proposition 4 for a general drift.** For every drift satisfying `Drift` and `ε > 0` there
is `μ₁ > 0` such that, with `q₁ = εμ₁`:
1. `q₁` is a Dirichlet eigenvalue with a positive eigenfunction, and the lowest one;
2. for `q < q₁` the selected problem has a solution, positive on `[0, ∞)`;
3. for `q > q₁` every selected solution changes sign;
4. for every `μ` and `L > 0`, every classical cold start-up solution `H` on `(0, ∞) × [0, L]`
   (initial condition in `L²_ρ`, as in `Evolution.prop4_startup`) satisfies
   `∫₀ᴸ ρ (H(t) - H_L)² ≤ e^{-2(q₁ - q) t} ∫₀ᴸ ρ H_L²` for `t > 0`, where `H_L` is the stationary
   solution with `H_L(0) = 1`, `H_L(L) = 0`.
The paper derives these from discreteness of the spectrum of `T`; here the ground state is
constructed by shooting (`exists_groundState`). -/
theorem prop4_general (hF : Drift F F' δ) (hε : 0 < ε) :
    ∃ μ₁ > 0, ∃ φ φ' : ℝ → ℝ, GroundState F ε δ μ₁ φ φ' ∧ IsEigen F ε μ₁ φ φ' ∧
      (∀ μ, μ < μ₁ → ¬ ∃ ψ ψ', IsEigen F ε μ ψ ψ') ∧
      (∀ μ, μ < μ₁ → ∃ H H' : ℝ → ℝ, IsSol F ε μ H H' ∧ H 0 = 1 ∧
        (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ∧ ∀ ξ ∈ Ici (0 : ℝ), 0 < H ξ) ∧
      (∀ μ, μ₁ < μ → ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 →
        (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) → ∃ ξ, 0 < ξ ∧ H ξ < 0) ∧
      ∀ μ L : ℝ, 0 < L → ∀ {K K' : ℝ → ℝ}, IsSol F ε μ K K' → K 0 = 1 → K L = 0 →
        ∀ {H Hx Hxx Ht : ℝ → ℝ → ℝ},
        (∀ t, 0 < t → ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (H t) (Hx t ξ) (Icc 0 L) ξ ∧
          HasDerivWithinAt (Hx t) (Hxx t ξ) (Icc 0 L) ξ) →
        (∀ ξ ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (fun s => H s ξ) (Ht t ξ) t) →
        (∀ t, 0 < t → ∀ ξ ∈ Icc 0 L, Ht t ξ = Hxx t ξ + ε * F ξ * Hx t ξ + ε * μ * H t ξ) →
        (∀ t, 0 < t → H t 0 = 1 ∧ H t L = 0) →
        Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2) (𝓝[>] 0) (𝓝 0) →
        ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ Icc 0 L) →
        ContinuousOn (Function.uncurry Ht) (Ioi 0 ×ˢ Icc 0 L) →
        (∀ t, 0 < t → ContinuousOn (Hx t) (Icc 0 L)) → ∀ t, 0 < t →
        ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (H t ξ - K ξ) ^ 2 ≤
          exp (-(2 * (ε * (μ₁ - μ)) * t)) * ∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ ^ 2 := by
  obtain ⟨μ₁, hμ₁, hg⟩ := exists_groundState hF hε
  obtain ⟨h1, h2, h3, h4, -⟩ := prop4_ground hF hε hg
  refine ⟨μ₁, hμ₁, _, _, hg, h1, h2, h3, h4, fun μ L hL K K' hK hK0 hKL H Hx Hxx Ht hspace htime
    hpde hbc hinit hcont hcont_t hcont_x t ht => ?_⟩
  exact Nanofluid.Evolution.prop4_startup hF hg hL hK hK0 hKL hspace htime hpde hbc hinit hcont
    hcont_t hcont_x ht

end Nanofluid.GroundStateExistence
