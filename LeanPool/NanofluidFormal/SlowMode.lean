/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.FlatDecay

/-!
The slow mode of the flat source equation `H'' + εF H' + εμ H = 0` (paper, Prop. 2(a) and the
limit functional behind Prop. 3), for a general drift `F = ξ + δ + r`.

For every solution the limit `lim (ξ+δ)^μ H(ξ)` exists, and `(ξ+δ)^{μ+1} H' → -μ·lim`. The proof
uses no special functions:
* `w = (ξ+δ)^μ H` satisfies `w'' + a w' + b w = 0` with `a ~ εξ` and `ξ² b` bounded
  (`slow_transform`);
* the energy `w² + ξ² w'²` is almost nonincreasing, so `w` is bounded (`energy_bound`);
* `decay_forced` then gives `w' = O(ξ⁻²)`, and a monotone sandwich gives convergence of `w` with an
  explicit error bound (`tendsto_of_abs_deriv_le`, `two_scale`).
The explicit bound shows that the limit is nonzero for a solution with `w(X) ≠ 0`, `w'(X) = 0` at a
fixed large `X` (`slow_limit_ne_zero`), so the limit functional is not identically zero.

Hypotheses: `F' → 1` and `F - ξ - δ = O(ξ⁻¹)`. The paper assumes `|r| + |r'| ≤ Ke^{-cξ}`, which
implies both (`Drift.of_exp`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.SlowMode

open Nanofluid.Asymptotic Nanofluid.Modes

/-! ### Abstract two-scale lemmas -/

/-- **Energy bound.** If `w' = V`, `V' = -aV - bw` on `[X, ∞)`, `|x² b| ≤ B` and
`a ≥ (1 + B)/2 + 1/x`, then `|w(x)| ≤ (|w X| + X|V X|) e^{(1+B)/(2X)}` on `[X, ∞)`. -/
lemma energy_bound {w V V' a b : ℝ → ℝ} {X B : ℝ} (hX : 0 < X) (hB : 0 ≤ B)
    (hw : ∀ x ∈ Ici X, HasDerivAt w (V x) x) (hV : ∀ x ∈ Ici X, HasDerivAt V (V' x) x)
    (hode : ∀ x ∈ Ici X, V' x = -(a x * V x) - b x * w x)
    (hb : ∀ x ∈ Ici X, |x ^ 2 * b x| ≤ B) (ha : ∀ x ∈ Ici X, (1 + B) / 2 + 1 / x ≤ a x) :
    ∀ x ∈ Ici X, |w x| ≤ (|w X| + X * |V X|) * exp ((1 + B) / (2 * X)) := by
  set c := 1 + B with hc
  set E : ℝ → ℝ := fun x => w x * w x + x * x * (V x * V x) with hE
  set E' : ℝ → ℝ := fun x => 2 * w x * V x + (2 * x * (V x * V x) + x * x * (2 * V x * V' x))
    with hE'
  have hxpos : ∀ x ∈ Ici X, 0 < x := fun x hx => lt_of_lt_of_le hX hx
  have hEd : ∀ x ∈ Ici X, HasDerivAt E (E' x) x := fun x hx => by
    have h := ((hw x hx).fun_mul (hw x hx)).fun_add
      (((hasDerivAt_id x).fun_mul (hasDerivAt_id x)).fun_mul ((hV x hx).fun_mul (hV x hx)))
    refine h.congr_deriv ?_
    simp only [hE', id]; ring
  have hEnn : ∀ x, 0 ≤ E x := fun x => by
    simp only [hE]; nlinarith [mul_self_nonneg (w x), mul_self_nonneg (x * V x)]
  -- `E' ≤ c E / x²`
  have hE'le : ∀ x ∈ Ici X, E' x ≤ c * E x / x ^ 2 := fun x hx => by
    have hx0 := hxpos x hx
    set u := w x
    set v := V x
    set β := x ^ 2 * b x
    have hβ := hb x hx
    have hbx : b x = β / x ^ 2 := by simp only [β]; field_simp
    have h1 : 2 * (x ^ 2 * u * v) * (1 - β) ≤ c * (u ^ 2 + x ^ 4 * v ^ 2) := by
      have e1 : |2 * (x ^ 2 * u * v)| ≤ u ^ 2 + x ^ 4 * v ^ 2 := by
        rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg (u + x ^ 2 * v), sq_nonneg (u - x ^ 2 * v)]
      have e2 : |1 - β| ≤ c := by
        have := abs_sub (1 : ℝ) β
        rw [abs_one] at this; rw [hc]; linarith
      calc 2 * (x ^ 2 * u * v) * (1 - β) ≤ |2 * (x ^ 2 * u * v) * (1 - β)| := le_abs_self _
        _ = |2 * (x ^ 2 * u * v)| * |1 - β| := abs_mul _ _
        _ ≤ (u ^ 2 + x ^ 4 * v ^ 2) * c :=
            mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ = c * (u ^ 2 + x ^ 4 * v ^ 2) := by ring
    have h2 : c * x ^ 4 * v ^ 2 + 2 * x ^ 3 * v ^ 2 - 2 * x ^ 4 * a x * v ^ 2 ≤ 0 := by
      have hneg : x ^ 4 * v ^ 2 * (c / 2 + 1 / x - a x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [ha x hx])
      have e : x ^ 4 * v ^ 2 * (c / 2 + 1 / x - a x) =
          (c * x ^ 4 * v ^ 2 + 2 * x ^ 3 * v ^ 2 - 2 * x ^ 4 * a x * v ^ 2) / 2 := by
        field_simp
      linarith
    have key : x ^ 2 * E' x ≤ c * E x := by
      have e : x ^ 2 * E' x = 2 * (x ^ 2 * u * v) * (1 - β) + 2 * x ^ 3 * v ^ 2 -
          2 * x ^ 4 * a x * v ^ 2 := by
        simp only [hE', hode x hx, hbx]; field_simp; ring
      have hcE : c * (u ^ 2 + x ^ 2 * v ^ 2) ≤ c * E x := by simp only [hE]; nlinarith
      nlinarith [sq_nonneg (x * v), sq_nonneg v]
    rw [le_div_iff₀ (by positivity)]; linarith
  -- `G = E e^{c/x}` is nonincreasing
  set G : ℝ → ℝ := fun x => E x * exp (c * x⁻¹) with hG
  have hGd : ∀ x ∈ Ici X, HasDerivAt G
      (E' x * exp (c * x⁻¹) + E x * (exp (c * x⁻¹) * (c * -(x ^ 2)⁻¹))) x := fun x hx =>
    (hEd x hx).fun_mul (((hasDerivAt_inv (hxpos x hx).ne').const_mul c).exp)
  have hmono : MonotoneOn (fun x => -G x) (Ici X) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (g' := fun x => -(E' x * exp (c * x⁻¹) + E x * (exp (c * x⁻¹) * (c * -(x ^ 2)⁻¹))))
      (fun x hx => (hGd x hx).fun_neg.continuousAt.continuousWithinAt)
      (fun x hx => (hGd x (mem_Ici.mpr (mem_Ioi.mp hx).le)).fun_neg) (fun x hx => ?_)
    have hx' := mem_Ici.mpr (mem_Ioi.mp hx).le
    have h := hE'le x hx'
    have hexp := exp_pos (c * x⁻¹)
    have e : E x * (exp (c * x⁻¹) * (c * -(x ^ 2)⁻¹)) = -(exp (c * x⁻¹) * (c * E x / x ^ 2)) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h hexp.le]
  intro x hx
  have hGle : G x ≤ G X := by have := hmono (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx); linarith
  have hx0 := hxpos x hx
  have hEG : E x ≤ G x := by
    have : 1 ≤ exp (c * x⁻¹) := one_le_exp (by positivity)
    simp only [hG]; nlinarith [hEnn x]
  have hGX : G X ≤ ((|w X| + X * |V X|) * exp (c / (2 * X))) ^ 2 := by
    have e : ((|w X| + X * |V X|) * exp (c / (2 * X))) ^ 2 =
        (|w X| + X * |V X|) ^ 2 * exp (c * X⁻¹) := by
      rw [mul_pow, ← exp_nat_mul]; congr 2; field_simp; ring
    rw [e]
    have hEX : E X ≤ (|w X| + X * |V X|) ^ 2 := by
      simp only [hE]
      have := abs_nonneg (w X); have := abs_nonneg (V X)
      nlinarith [sq_abs (w X), sq_abs (V X), mul_nonneg hX.le (mul_nonneg (abs_nonneg (w X))
        (abs_nonneg (V X)))]
    exact mul_le_mul_of_nonneg_right hEX (exp_pos _).le
  have hw2 : w x ^ 2 ≤ ((|w X| + X * |V X|) * exp (c / (2 * X))) ^ 2 := by
    have : w x ^ 2 ≤ E x := by simp only [hE]; nlinarith [mul_self_nonneg (x * V x)]
    linarith
  have hR : 0 ≤ (|w X| + X * |V X|) * exp (c / (2 * X)) := by positivity
  simpa [abs_of_nonneg hR] using sq_le_sq.mp hw2

/-- **Monotone sandwich.** If `|w'| ≤ g = Φ'` on `[X, ∞)` and `Φ → 0`, then `w` has a limit `ℓ`
with `|ℓ - w X| ≤ -Φ X`. -/
lemma tendsto_of_abs_deriv_le {w V Φ g : ℝ → ℝ} {X : ℝ}
    (hw : ∀ x ∈ Ici X, HasDerivAt w (V x) x) (hΦ : ∀ x ∈ Ici X, HasDerivAt Φ (g x) x)
    (hVg : ∀ x ∈ Ici X, |V x| ≤ g x) (hΦlim : Tendsto Φ atTop (𝓝 0)) :
    ∃ ℓ, Tendsto w atTop (𝓝 ℓ) ∧ |ℓ - w X| ≤ -Φ X := by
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
  set u : ℝ → ℝ := fun x => w (max x X) + Φ (max x X) with hu
  have umono : Monotone u := fun x y hxy =>
    hup (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max hxy le_rfl)
  have ubdd : BddAbove (range u) := by
    refine ⟨w X - Φ X, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : max y X ∈ Ici X := mem_Ici.mpr (le_max_right _ _)
    have h1 := hdn (mem_Ici.mpr le_rfl) hy (le_max_right _ _)
    have h2 := hΦle _ hy
    simp only [hu]; linarith
  have hlim := tendsto_atTop_ciSup umono ubdd
  set ℓ := ⨆ i, u i
  have hev : ∀ᶠ x in atTop, u x - Φ x = w x := eventually_atTop.mpr ⟨X, fun x hx => by
    simp only [hu, max_eq_left hx]; ring⟩
  have hwlim : Tendsto w atTop (𝓝 ℓ) := by
    have := hlim.sub hΦlim
    rw [sub_zero] at this
    exact this.congr' hev
  refine ⟨ℓ, hwlim, ?_⟩
  have hlo : w X + Φ X ≤ ℓ :=
    ge_of_tendsto (hwlim.add hΦlim |>.trans (by rw [add_zero]))
      (eventually_atTop.mpr ⟨X, fun x hx => hup (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx⟩)
  have hhi : ℓ ≤ w X - Φ X := by
    have h := le_of_tendsto (hwlim.sub hΦlim |>.trans (by rw [sub_zero]))
      (eventually_atTop.mpr ⟨X, fun x hx => by
        have := hdn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
        change w x - Φ x ≤ w X - Φ X
        linarith⟩)
    exact h
  rw [abs_le]; constructor <;> linarith

/-- **Two-scale lemma.** Let `w' = V`, `V' = -aV - bw` on `[X₀, ∞)` with `|x² b| ≤ B`, `a ≥ 1`,
`a ≥ (1 + B)/2 + 1/x` and `4a/x + 2a' ≤ a²`. Then for every `X ≥ X₀`, `w` has a limit `ℓ`, with
`|ℓ - w X| ≤ |V X| + 2BM/X` where `M = (|w X| + X|V X|) e^{(1+B)/(2X)}`, and
`|V x| ≤ |V X| e^{-(x-X)} + 2BM/x²` for `x ≥ X`. -/
theorem two_scale {w V V' a a' b : ℝ → ℝ} {X₀ B : ℝ} (hX₀ : 0 < X₀) (hB : 0 ≤ B)
    (hw : ∀ x ∈ Ici X₀, HasDerivAt w (V x) x) (hV : ∀ x ∈ Ici X₀, HasDerivAt V (V' x) x)
    (hode : ∀ x ∈ Ici X₀, V' x = -(a x * V x) - b x * w x)
    (ha : ∀ x ∈ Ici X₀, HasDerivAt a (a' x) x)
    (hb : ∀ x ∈ Ici X₀, |x ^ 2 * b x| ≤ B)
    (ha1 : ∀ x ∈ Ici X₀, (1 + B) / 2 + 1 / x ≤ a x) (ha2 : ∀ x ∈ Ici X₀, 1 ≤ a x)
    (hcond : ∀ x ∈ Ici X₀, 4 * a x / x + 2 * a' x ≤ a x ^ 2) {X : ℝ} (hX : X₀ ≤ X) :
    ∃ ℓ, Tendsto w atTop (𝓝 ℓ) ∧
      |ℓ - w X| ≤ |V X| + 2 * (B * ((|w X| + X * |V X|) * exp ((1 + B) / (2 * X)))) / X ∧
      ∀ x ∈ Ici X, |V x| ≤ |V X| * exp (-(x - X)) +
        2 * (B * ((|w X| + X * |V X|) * exp ((1 + B) / (2 * X)))) / x ^ 2 := by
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
  obtain ⟨ℓ, hℓ, hbd⟩ := tendsto_of_abs_deriv_le (fun x hx => hw x (hsub hx)) hΦd hVb hΦlim
  refine ⟨ℓ, hℓ, ?_, hVb⟩
  have : -Φ X = |V X| + 2 * (B * M) / X := by
    simp only [hΦ, sub_self, neg_zero, exp_zero, mul_one]; field_simp; ring
  linarith

/-- In the two-scale lemma, `x V(x) → 0`. -/
lemma tendsto_mul_of_bound {V : ℝ → ℝ} {X A C : ℝ} (hX : 0 < X)
    (hVb : ∀ x ∈ Ici X, |V x| ≤ A * exp (-(x - X)) + C / x ^ 2) :
    Tendsto (fun x => x * V x) atTop (𝓝 0) := by
  have hA : Tendsto (fun x : ℝ => exp X * (A * (x ^ 1 * exp (-x))) + C * x⁻¹) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul A).const_mul (exp X)
    have h2 := h.add (tendsto_inv_atTop_zero.const_mul C)
    simpa using h2
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨X, fun x hx => ?_⟩) hA
  have hx0 : 0 < x := lt_of_lt_of_le hX hx
  have h := hVb x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx0]
  have e : exp (-(x - X)) = exp X * exp (-x) := by rw [← exp_add]; ring_nf
  have e2 : x * (A * exp (-(x - X)) + C / x ^ 2) = exp X * (A * (x ^ 1 * exp (-x))) + C * x⁻¹ := by
    rw [e]; field_simp
  rw [← e2]
  exact mul_le_mul_of_nonneg_left h hx0.le

/-! ### The flat source equation with drift `F = ξ + δ + r` -/

/-- Hypotheses on the drift (paper, Prop. 2(a)): `F` continuous on `[0, ∞)`, differentiable on
`(0, ∞)`, `F' → 1` and `F = ξ + δ + r` with `r = O(ξ⁻¹)`. -/
structure Drift (F F' : ℝ → ℝ) (δ : ℝ) : Prop where
  cont : ContinuousOn F (Ici 0)
  hasDeriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x
  deriv_tendsto : Tendsto F' atTop (𝓝 1)
  rem : (fun ξ => F ξ - ξ - δ) =O[atTop] fun ξ => ξ⁻¹

/-- The paper's hypothesis `|r| + |r'| ≤ K e^{-cξ}` (with `r = F - ξ - δ`) implies `Drift`. -/
lemma Drift.of_exp {F F' : ℝ → ℝ} {δ K c : ℝ} (hc : 0 < c) (hcont : ContinuousOn F (Ici 0))
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x)
    (hb : ∀ x ∈ Ici (0 : ℝ), |F x - x - δ| + |F' x - 1| ≤ K * exp (-(c * x))) :
    Drift F F' δ := by
  have hexp : Tendsto (fun x : ℝ => exp (-(c * x))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  refine ⟨hcont, hd, ?_, ?_⟩
  · have h : Tendsto (fun x => F' x - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun x hx => ?_⟩)
        (by simpa using hexp.const_mul K)
      rw [Real.norm_eq_abs]
      linarith [hb x (mem_Ici.mpr hx), abs_nonneg (F x - x - δ)]
    simpa using h.add_const 1
  · have hxe : Tendsto (fun x : ℝ => x * (K * exp (-(c * x)))) atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)).const_mul (K / c)
      rw [mul_zero] at h1
      refine h1.congr' (Eventually.of_forall fun x => ?_)
      simp only [Function.comp, id, pow_one]; field_simp
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hxe.eventually (Iio_mem_nhds one_pos), eventually_gt_atTop 0] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, one_mul, ← one_div,
      le_div_iff₀ hx0]
    have := hb x (mem_Ici.mpr hx0.le)
    have h2 : |F x - x - δ| ≤ K * exp (-(c * x)) := by linarith [abs_nonneg (F' x - 1)]
    nlinarith [hx]

variable {F F' : ℝ → ℝ} {δ : ℝ}

/-- The coefficients of the transformed equation `w'' + a w' + b w = 0`, `w = (ξ+δ)^μ H`. -/
noncomputable def coefA (F : ℝ → ℝ) (ε μ δ x : ℝ) : ℝ := ε * F x - 2 * μ / (x + δ)

/-- The derivative of `coefA`. -/
noncomputable def coefA' (F' : ℝ → ℝ) (ε μ δ x : ℝ) : ℝ := ε * F' x + 2 * μ / (x + δ) ^ 2

/-- The zeroth-order coefficient `b = μ(μ+1)/(ξ+δ)² - εμ r/(ξ+δ)`. -/
noncomputable def coefB (F : ℝ → ℝ) (ε μ δ x : ℝ) : ℝ :=
  μ * (μ + 1) / (x + δ) ^ 2 - ε * μ * (F x - x - δ) / (x + δ)

/-- A uniform choice of `X₀` and `B` for the two-scale lemma, depending only on `F, ε, μ, δ`. -/
lemma Drift.setup (hF : Drift F F' δ) {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    ∃ X₀ B : ℝ, 0 < X₀ ∧ 0 ≤ B ∧ ∀ x ∈ Ici X₀, 0 < x + δ ∧
      HasDerivAt (coefA F ε μ δ) (coefA' F' ε μ δ x) x ∧
      (1 + B) / 2 + 1 / x ≤ coefA F ε μ δ x ∧ 1 ≤ coefA F ε μ δ x ∧
      4 * coefA F ε μ δ x / x + 2 * coefA' F' ε μ δ x ≤ coefA F ε μ δ x ^ 2 ∧
      |x ^ 2 * coefB F ε μ δ x| ≤ B := by
  obtain ⟨K, hK⟩ := hF.rem.bound
  set K' := max K 0 with hK'
  set B := 4 * |μ * (μ + 1)| + 2 * (ε * |μ| * K') with hB
  have hB0 : 0 ≤ B := by positivity
  set A₁ := 2 * ε + 2 * |μ| with hA₁
  set Am := max (max ((1 + B) / 2 + 1) 1) (4 * A₁) with hAm
  -- `a → ∞`
  have hr0 : Tendsto (fun ξ => F ξ - ξ - δ) atTop (𝓝 0) :=
    hF.rem.trans_tendsto tendsto_inv_atTop_zero
  have hxd : Tendsto (fun ξ : ℝ => ξ + δ) atTop atTop :=
    tendsto_atTop_add_const_right _ δ tendsto_id
  have hatop : Tendsto (coefA F ε μ δ) atTop atTop := by
    have h2 : Tendsto (fun ξ => ε * (F ξ - ξ - δ) + ε * δ - 2 * μ * (ξ + δ)⁻¹) atTop
        (𝓝 (ε * 0 + ε * δ - 2 * μ * 0)) :=
      ((hr0.const_mul ε).add_const _).sub (hxd.inv_tendsto_atTop.const_mul _)
    refine (tendsto_id.const_mul_atTop hε).atTop_add h2 |>.congr' ?_
    filter_upwards [eventually_gt_atTop (-δ)] with ξ hξ
    have : ξ + δ ≠ 0 := by linarith
    simp only [coefA, id]; field_simp; ring
  have hF'ev : ∀ᶠ ξ in atTop, F' ξ ∈ Icc (0 : ℝ) 2 :=
    hF.deriv_tendsto.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((((eventually_ge_atTop (2 * |δ| + 1)).and
    (eventually_ge_atTop 8)).and hK).and hF'ev).and (tendsto_atTop.mp hatop Am))
  refine ⟨max N 1, B, by positivity, hB0, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨hx1, hx8⟩, hrK⟩, hF'x⟩, hax⟩ := hN x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hδ := abs_nonneg δ
  have hxδ1 : 1 ≤ x + δ := by linarith [neg_abs_le δ]
  have hxδ2 : x ≤ 2 * (x + δ) := by linarith [neg_abs_le δ]
  have hpos : 0 < x + δ := by linarith
  have haA : Am ≤ coefA F ε μ δ x := hax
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
      have h2 : 2 * μ / (x + δ) ^ 2 ≤ 2 * |μ| := by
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
    rw [e]
    calc |μ * (μ + 1) * (x ^ 2 / (x + δ) ^ 2) - ε * μ * ((F x - x - δ) * x) * (x / (x + δ))|
        ≤ |μ * (μ + 1) * (x ^ 2 / (x + δ) ^ 2)| +
            |ε * μ * ((F x - x - δ) * x) * (x / (x + δ))| := abs_sub _ _
      _ = |μ * (μ + 1)| * (x ^ 2 / (x + δ) ^ 2) +
            ε * |μ| * (|F x - x - δ| * x) * (x / (x + δ)) := by
          rw [abs_mul (μ * (μ + 1)), abs_of_nonneg t1', abs_mul (ε * μ * ((F x - x - δ) * x)),
            abs_mul (ε * μ), abs_mul ε, abs_mul (F x - x - δ), abs_of_pos hε, abs_of_pos hx0,
            abs_of_nonneg t2']
      _ ≤ |μ * (μ + 1)| * 4 + ε * |μ| * K' * 2 := by gcongr
      _ = B := by rw [hB]; ring

/-- **The transformation `w = (ξ+δ)^μ H`.** If `H'' + εFH' + εμH = 0`, then `w = (ξ+δ)^μ H` and
`V = (ξ+δ)^μ (H' + μH/(ξ+δ))` satisfy `w' = V` and `V' = -aV - bw`. -/
lemma slow_transform {ε μ : ℝ} {H H' H'' : ℝ → ℝ} {x : ℝ} (hpos : 0 < x + δ)
    (hHx : HasDerivAt H (H' x) x) (hH'x : HasDerivAt H' (H'' x) x)
    (hode : H'' x + ε * F x * H' x + ε * μ * H x = 0) :
    HasDerivAt (fun ξ => (ξ + δ) ^ μ * H ξ) ((x + δ) ^ μ * (H' x + μ * H x / (x + δ))) x ∧
    HasDerivAt (fun ξ => (ξ + δ) ^ μ * (H' ξ + μ * H ξ / (ξ + δ)))
      (-(coefA F ε μ δ x * ((x + δ) ^ μ * (H' x + μ * H x / (x + δ)))) -
        coefB F ε μ δ x * ((x + δ) ^ μ * H x)) x := by
  have hP : HasDerivAt (fun ξ => (ξ + δ) ^ μ) (μ * (x + δ) ^ μ / (x + δ)) x := by
    have h := ((hasDerivAt_id x).add_const δ).rpow_const (p := μ) (Or.inl hpos.ne')
    simp only [id] at h
    convert h using 1
    rw [Real.rpow_sub_one hpos.ne']; ring
  have hPpos : 0 < (x + δ) ^ μ := Real.rpow_pos_of_pos hpos μ
  constructor
  · refine (hP.fun_mul hHx).congr_deriv ?_
    field_simp; ring
  · have hq := (hHx.const_mul μ).fun_div ((hasDerivAt_id x).add_const δ) hpos.ne'
    simp only [id] at hq
    refine (hP.fun_mul (hH'x.fun_add hq)).congr_deriv ?_
    have hH'' : H'' x = -(ε * F x * H' x) - ε * μ * H x := by linarith
    simp only [coefA, coefB, hH'']
    field_simp; ring

/-- The common core of `slow_limit` and `slow_limit_ne_zero`. -/
lemma slow_core {ε μ : ℝ} {X₀ B : ℝ} (hX₀ : 0 < X₀) (hB : 0 ≤ B)
    (hset : ∀ x ∈ Ici X₀, 0 < x + δ ∧
      HasDerivAt (coefA F ε μ δ) (coefA' F' ε μ δ x) x ∧
      (1 + B) / 2 + 1 / x ≤ coefA F ε μ δ x ∧ 1 ≤ coefA F ε μ δ x ∧
      4 * coefA F ε μ δ x / x + 2 * coefA' F' ε μ δ x ≤ coefA F ε μ δ x ^ 2 ∧
      |x ^ 2 * coefB F ε μ δ x| ≤ B)
    {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), H'' x + ε * F x * H' x + ε * μ * H x = 0) {X : ℝ} (hX : X₀ ≤ X) :
    ∃ ℓ, Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 ℓ) ∧
      |ℓ - (X + δ) ^ μ * H X| ≤ |(X + δ) ^ μ * (H' X + μ * H X / (X + δ))| +
        2 * (B * ((|(X + δ) ^ μ * H X| + X * |(X + δ) ^ μ * (H' X + μ * H X / (X + δ))|) *
          exp ((1 + B) / (2 * X)))) / X ∧
      Tendsto (fun ξ => ξ * ((ξ + δ) ^ μ * (H' ξ + μ * H ξ / (ξ + δ)))) atTop (𝓝 0) := by
  have hpos : ∀ x ∈ Ici X₀, 0 < x := fun x hx => lt_of_lt_of_le hX₀ hx
  have htr := fun x (hx : x ∈ Ici X₀) => slow_transform (F := F) (ε := ε) (μ := μ)
    (hset x hx).1 (hH x (hpos x hx)) (hH' x (hpos x hx)) (hode x (hpos x hx))
  obtain ⟨ℓ, hℓ, hbd, hVb⟩ := two_scale (w := fun ξ => (ξ + δ) ^ μ * H ξ)
    (V := fun ξ => (ξ + δ) ^ μ * (H' ξ + μ * H ξ / (ξ + δ)))
    (V' := fun x => -(coefA F ε μ δ x * ((x + δ) ^ μ * (H' x + μ * H x / (x + δ)))) -
        coefB F ε μ δ x * ((x + δ) ^ μ * H x))
    (a := coefA F ε μ δ) (a' := coefA' F' ε μ δ) (b := coefB F ε μ δ) hX₀ hB
    (fun x hx => (htr x hx).1) (fun x hx => (htr x hx).2) (fun x _ => rfl)
    (fun x hx => (hset x hx).2.1) (fun x hx => (hset x hx).2.2.2.2.2)
    (fun x hx => (hset x hx).2.2.1) (fun x hx => (hset x hx).2.2.2.1)
    (fun x hx => (hset x hx).2.2.2.2.1) hX
  exact ⟨ℓ, hℓ, hbd, tendsto_mul_of_bound (lt_of_lt_of_le hX₀ hX) hVb⟩

/-- **Slow mode (paper, Prop. 2(a); limit functional of Prop. 3).** Under `Drift`, for every
solution of `H'' + εFH' + εμH = 0` (`μ = q/ε`, any real `μ`) the limit
`ℓ = lim (ξ+δ)^μ H(ξ)` exists, and `(ξ+δ)^{μ+1} H'(ξ) → -μℓ`. -/
theorem slow_limit (hF : Drift F F' δ) {ε μ : ℝ} (hε : 0 < ε) {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), H'' x + ε * F x * H' x + ε * μ * H x = 0) :
    ∃ ℓ, Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 ℓ) ∧
      Tendsto (fun ξ => (ξ + δ) ^ (μ + 1) * H' ξ) atTop (𝓝 (-(μ * ℓ))) := by
  obtain ⟨X₀, B, hX₀, hB, hset⟩ := hF.setup hε μ
  obtain ⟨ℓ, hℓ, -, hxV⟩ := slow_core hX₀ hB hset hH hH' hode le_rfl
  refine ⟨ℓ, hℓ, ?_⟩
  set V := fun ξ => (ξ + δ) ^ μ * (H' ξ + μ * H ξ / (ξ + δ)) with hVdef
  have hxV' : Tendsto (fun ξ => ξ * V ξ) atTop (𝓝 0) := hxV
  clear_value V
  clear hxV
  have hxV := hxV'
  have hV0 : Tendsto V atTop (𝓝 0) := by
    have := hxV.mul tendsto_inv_atTop_zero
    rw [zero_mul] at this
    refine this.congr' (eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
    have : x ≠ 0 := by linarith
    rw [mul_comm x (V x), mul_assoc, mul_inv_cancel₀ this, mul_one]
  have hlim : Tendsto (fun ξ => ξ * V ξ + δ * V ξ - μ * ((ξ + δ) ^ μ * H ξ)) atTop
      (𝓝 (0 + δ * 0 - μ * ℓ)) := (hxV.add (hV0.const_mul δ)).sub (hℓ.const_mul μ)
  rw [show (0 : ℝ) + δ * 0 - μ * ℓ = -(μ * ℓ) by ring] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨X₀, fun x hx => ?_⟩)
  have hp := (hset x hx).1
  rw [hVdef]
  simp only
  rw [Real.rpow_add_one hp.ne']
  field_simp; ring

/-- **The limit functional is not identically zero.** There is `X₁ > 0` (depending only on
`F, ε, μ, δ`) such that every solution with `H(X₁) ≠ 0` and `H'(X₁) = -μH(X₁)/(X₁+δ)` (that is,
`w'(X₁) = 0`) has `lim (ξ+δ)^μ H ≠ 0`. -/
theorem slow_limit_ne_zero (hF : Drift F F' δ) {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    ∃ X₁ > 0, 0 < X₁ + δ ∧ ∀ {H H' H'' : ℝ → ℝ},
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x) → (∀ x ∈ Ioi (0 : ℝ), HasDerivAt H' (H'' x) x) →
      (∀ x ∈ Ioi (0 : ℝ), H'' x + ε * F x * H' x + ε * μ * H x = 0) →
      H X₁ ≠ 0 → H' X₁ = -(μ * H X₁ / (X₁ + δ)) →
      ∀ ℓ, Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 ℓ) → ℓ ≠ 0 := by
  obtain ⟨X₀, B, hX₀, hB, hset⟩ := hF.setup hε μ
  set e₀ := exp ((1 + B) / (2 * X₀)) with he₀
  set X₁ := max X₀ (4 * B * e₀ + 1) with hX₁
  have hX₀₁ : X₀ ≤ X₁ := le_max_left _ _
  have hX₁pos : 0 < X₁ := lt_of_lt_of_le hX₀ hX₀₁
  refine ⟨X₁, hX₁pos, (hset X₁ hX₀₁).1, fun {H H' H''} hH hH' hode hne hV ℓ hℓ => ?_⟩
  obtain ⟨ℓ', hℓ', hbd, -⟩ := slow_core hX₀ hB hset hH hH' hode hX₀₁
  rw [tendsto_nhds_unique hℓ hℓ']
  have hpos := (hset X₁ hX₀₁).1
  have hV0 : (X₁ + δ) ^ μ * (H' X₁ + μ * H X₁ / (X₁ + δ)) = 0 := by rw [hV]; ring
  rw [hV0, abs_zero, mul_zero, add_zero, zero_add] at hbd
  set w := (X₁ + δ) ^ μ * H X₁
  have hw : w ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hpos μ).ne' hne
  have hwpos : 0 < |w| := abs_pos.mpr hw
  have he : exp ((1 + B) / (2 * X₁)) ≤ e₀ := by
    rw [he₀]; apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hsmall : 2 * (B * (|w| * exp ((1 + B) / (2 * X₁)))) / X₁ ≤ |w| / 2 := by
    rw [div_le_div_iff₀ hX₁pos (by norm_num)]
    have h1 : 4 * B * e₀ + 1 ≤ X₁ := le_max_right _ _
    have h2 : B * (|w| * exp ((1 + B) / (2 * X₁))) ≤ B * (|w| * e₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hwpos.le) hB
    have he0 : 0 < e₀ := exp_pos _
    nlinarith [mul_nonneg hB hwpos.le]
  intro h0
  rw [h0, zero_sub, abs_neg] at hbd
  linarith

end Nanofluid.SlowMode
