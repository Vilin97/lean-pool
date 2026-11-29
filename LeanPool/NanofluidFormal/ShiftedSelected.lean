/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.SelectedGeneral
public import LeanPool.NanofluidFormal.HermiteSelected

/-!
Proposition 5(1) of the paper for every shift `S` (W1 with `λ = 1`, `F = ξ + S`), `0 ≤ μ < 2`.

For `0 ≤ μ < 1` the selected solution is
  `H_sel(ξ) = e^{-σ²((ξ+S)² - S²)} K(σ(ξ+S)) / K(σS)`,  `σ = √(ε/2)`,
  `K(z) = ∫₀^∞ t^{-μ} e^{-t²-2tz} dt`,
and `Nu_* = D [εS + √(2ε) K₁(σS)/K(σS)]` with `K₁(z) = ∫₀^∞ t^{1-μ} e^{-t²-2tz} dt`. With the
Hermite function of negative order `H_ν(z) = Γ(-ν)⁻¹ ∫₀^∞ t^{-ν-1} e^{-t²-2tz} dt` (`hermiteH`) and
`ν = μ - 1`, this is the paper's formula `Nu_* = D[εS - √(2ε) ν H_{ν-1}(x_S)/H_ν(x_S)]`. For
`μ < 1` one has `H_ν(x_S) > 0`, so the non-resonance condition of the paper always holds
(`prop5_selected`).

For `1 ≤ μ < 2` (`0 ≤ ν < 1`), `H_ν` is defined by the recurrence `H_ν = 2zH_{ν-1} - H_{ν-1}'`.
The fast solution is the derivative of the fast solution for `μ - 1`. The selected problem is
solvable iff `H_ν(x_S) ≠ 0`, with the same formulas (`prop5_selected_ge_one`). At `S = 0` the
Nusselt number is the closed form `√(2cD) Γ(1-μ/2)/Γ((1-μ)/2)` (`prop5_S0_ge_one`).

Uniqueness of the selected solution comes from the general-drift theory
(`SelectedGeneral.prop3_selected`, with `δ = S`), which needs no asymptotics of Hermite functions.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Shifted

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Exact

/-- The Hermite function `H_ν` of order `ν < 1`, defined by
`H_ν(z) = 2 (z K_{-ν}(z) + K_{1-ν}(z)) / Γ(1 - ν)` with `K_s(z) = ∫₀^∞ t^s e^{-t²-2tz} dt`.
For `ν < 0` this is the standard integral representation
`H_ν(z) = Γ(-ν)⁻¹ ∫₀^∞ t^{-ν-1} e^{-t²-2tz} dt` (`hermiteH_of_neg`); for `0 ≤ ν < 1` it is the
recurrence `H_ν = 2z H_{ν-1} - H_{ν-1}'` applied to that representation. -/
noncomputable def hermiteH (ν z : ℝ) : ℝ := 2 * (z * M (-ν) z + M (1 - ν) z) / Gamma (1 - ν)

/-- For `ν < 0`, `H_ν(z) = Γ(-ν)⁻¹ ∫₀^∞ t^{-ν-1} e^{-t²-2tz} dt` (integration by parts). -/
lemma hermiteH_of_neg {ν : ℝ} (hν : ν < 0) (z : ℝ) : hermiteH ν z = M (-ν - 1) z / Gamma (-ν) := by
  have hibp := M_ibp (s := -ν - 1) (by linarith) z
  rw [show -ν - 1 + 1 + 1 = 1 - ν by ring, show -ν - 1 + 1 = -ν by ring] at hibp
  have hΓ : Gamma (1 - ν) = -ν * Gamma (-ν) := by
    rw [show 1 - ν = -ν + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hΓpos := Gamma_pos_of_pos (show 0 < -ν by linarith)
  have hν0 : -ν ≠ 0 := by linarith
  unfold hermiteH
  rw [hΓ, div_eq_div_iff (mul_ne_zero hν0 hΓpos.ne') hΓpos.ne']
  linear_combination (-(Gamma (-ν))) * hibp

lemma hermiteH_pos {ν : ℝ} (hν : ν < 0) (z : ℝ) : 0 < hermiteH ν z := by
  rw [hermiteH_of_neg hν]
  exact div_pos (M_pos (by linarith) z) (Gamma_pos_of_pos (by linarith))

/-- The linear drift `F = ξ + S` satisfies the hypotheses `Drift` with `δ = S`. -/
lemma drift_linear (S : ℝ) : Drift (fun ξ => ξ + S) (fun _ => 1) S :=
  ⟨(continuous_id.add continuous_const).continuousOn, fun x _ => (hasDerivAt_id x).add_const S,
    tendsto_const_nhds, (isBigO_zero (fun ξ : ℝ => ξ⁻¹) atTop).congr_left fun ξ => by ring⟩

/-- **Proposition 5(1), every `S`.** For `F = ξ + S`, `ε, D > 0` and `0 ≤ μ < 1`, the selected
problem (`H(0) = 1`, `H = o((ξ+S)^{-μ})`) has the solution
`H_sel = e^{-σ²((ξ+S)² - S²)} K(σ(ξ+S))/K(σS)`, `σ = √(ε/2)`; it is the only one; and
`Nu_* = -D H_sel'(0) = D[εS + √(2ε) K₁(σS)/K(σS)] = D[εS - √(2ε) ν H_{ν-1}(x_S)/H_ν(x_S)]`
with `ν = μ - 1`, `x_S = σS`. -/
theorem prop5_selected {ε D μ S : ℝ} (hε : 0 < ε) (hD : 0 < D) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-μ)) ∧
      (∀ ξ, H ξ = exp (-(√(ε / 2) ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) *
        M (-μ) (√(ε / 2) * (ξ + S)) / M (-μ) (√(ε / 2) * S)) ∧
      -D * H' 0 = D * (ε * S + √(2 * ε) * M (1 - μ) (√(ε / 2) * S) / M (-μ) (√(ε / 2) * S)) ∧
      -D * H' 0 = D * (ε * S - √(2 * ε) * (μ - 1) * hermiteH (μ - 1 - 1) (√(ε / 2) * S) /
        hermiteH (μ - 1) (√(ε / 2) * S)) ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => (ξ + S) ^ (-μ)) → ∀ t ∈ Ici (0 : ℝ), G t = H t ∧ G' t = H' t := by
  obtain ⟨H₀, H₀', H₀'', -, hd, hpos, -, ho, -, hform⟩ :=
    selected_solution (c := ε) (D := 1) hε one_pos hμ0 hμ1
  simp only [div_one] at hd hform
  set σ := √(ε / 2) with hσdef
  have hσ : 0 < σ := sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = ε / 2 := sq_sqrt (by positivity)
  have hs0 : -1 < -μ := by linarith
  have hs1 : -1 < -μ + 1 := by linarith
  set K0 := M (-μ) 0 with hK0
  have hK0pos : 0 < K0 := M_pos hs0 0
  set c₀ := H₀ S with hc₀
  have hc₀pos : 0 < c₀ := hpos S
  set H : ℝ → ℝ := fun ξ => H₀ (ξ + S) / c₀ with hH
  set H' : ℝ → ℝ := fun ξ => H₀' (ξ + S) / c₀ with hH'
  have hsol : IsSol (fun ξ => ξ + S) ε μ H H' := fun t _ => by
    have hs := (hasDerivAt_id t).add_const S
    constructor
    · have h := ((hd (t + S)).1.comp t hs).div_const c₀
      exact (h.congr_deriv (by simp [hH'])).hasDerivWithinAt
    · have h := ((hd (t + S)).2.1.comp t hs).div_const c₀
      refine (h.congr_deriv ?_).hasDerivWithinAt
      have hode := (hd (t + S)).2.2
      simp only [mul_one, hH, hH']
      field_simp
      linear_combination hode
  have hH0 : H 0 = 1 := by simp only [hH, zero_add]; exact div_self hc₀pos.ne'
  -- zero slow-mode amplitude
  have hfast : H =o[atTop] fun ξ => (ξ + S) ^ (-μ) := by
    have h0 : Tendsto (fun ξ => (ξ + 0) ^ μ * H₀ ξ) atTop (𝓝 0) :=
      isLittleO_iff_tendsto.mp (by simpa using ho)
    simp only [add_zero] at h0
    have h1 := (h0.comp (tendsto_atTop_add_const_right _ S tendsto_id)).div_const c₀
    rw [zero_div] at h1
    exact isLittleO_iff_tendsto.mpr (h1.congr fun ξ => by simp only [Function.comp, id, hH]; ring)
  -- the explicit form
  have hEpos : ∀ y, 0 < exp (-(σ ^ 2 * y ^ 2)) * M (-μ) (σ * y) := fun y =>
    mul_pos (exp_pos _) (M_pos hs0 _)
  have hformH : ∀ ξ, H ξ = exp (-(σ ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) * M (-μ) (σ * (ξ + S)) /
      M (-μ) (σ * S) := fun ξ => by
    have e : exp (-(σ ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) =
        exp (-(σ ^ 2 * (ξ + S) ^ 2)) / exp (-(σ ^ 2 * S ^ 2)) := by
      rw [← Real.exp_sub]; ring_nf
    have hMS := M_pos hs0 (σ * S)
    simp only [hH, hc₀]
    rw [hform, hform, e]
    field_simp
  -- `H₀'(S)` from the explicit form
  have hE : HasDerivAt (fun ξ => exp (-(σ ^ 2 * ξ ^ 2)))
      (-(2 * σ ^ 2 * S) * exp (-(σ ^ 2 * S ^ 2))) S := by
    have := ((hasDerivAt_pow 2 S).const_mul (σ ^ 2)).fun_neg.exp
    refine this.congr_deriv ?_
    simp; ring
  have hMc : HasDerivAt (fun ξ => M (-μ) (σ * ξ)) (-2 * M (-μ + 1) (σ * S) * σ) S := by
    have := (hasDerivAt_M hs0 (σ * S)).comp S ((hasDerivAt_id S).const_mul σ)
    refine this.congr_deriv ?_
    simp
  have hexp := (hE.fun_mul hMc).div_const K0
  have hH₀eq : H₀ = fun ξ => exp (-(σ ^ 2 * ξ ^ 2)) * M (-μ) (σ * ξ) / K0 := funext hform
  have hH₀'S : H₀' S = (-(2 * σ ^ 2 * S) * exp (-(σ ^ 2 * S ^ 2)) * M (-μ) (σ * S) +
      exp (-(σ ^ 2 * S ^ 2)) * (-2 * M (-μ + 1) (σ * S) * σ)) / K0 := by
    have h1 := (hd S).1
    rw [hH₀eq] at h1
    exact h1.unique hexp
  have hsq : √(2 * ε) = 2 * σ := by
    rw [show 2 * ε = 2 ^ 2 * (ε / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hMSpos := M_pos hs0 (σ * S)
  have hNu : -D * H' 0 = D * (ε * S + √(2 * ε) * M (1 - μ) (σ * S) / M (-μ) (σ * S)) := by
    simp only [hH', zero_add, hc₀]
    rw [hH₀'S, hform S, hsq, show (1 : ℝ) - μ = -μ + 1 by ring,
      show ε = 2 * σ ^ 2 by rw [hσ2]; ring]
    have := exp_pos (-(σ ^ 2 * S ^ 2))
    field_simp
    ring
  refine ⟨H, H', hsol, hH0, hfast, hformH, hNu, ?_, ?_⟩
  · rw [hNu]
    have hΓ := Gamma_pos_of_pos (show 0 < 1 - μ by linarith)
    have hΓ2 : Gamma (2 - μ) = (1 - μ) * Gamma (1 - μ) := by
      rw [show 2 - μ = (1 - μ) + 1 by ring, Real.Gamma_add_one (by linarith)]
    rw [hermiteH_of_neg (by linarith), hermiteH_of_neg (by linarith)]
    rw [show -(μ - 1 - 1) - 1 = 1 - μ by ring, show -(μ - 1 - 1) = 2 - μ by ring,
      show -(μ - 1) - 1 = -μ by ring, show -(μ - 1) = 1 - μ by ring, hΓ2]
    have h1μ : (1 - μ) ≠ 0 := by linarith
    field_simp
    ring
  · intro G G' hG hG0 hGo t ht
    have huniq := (prop3_selected (drift_linear S) hε hsol (Or.inl (by rw [hH0]; norm_num))
      hfast).2 G G' hG hG0 hGo t ht
    rw [hH0, div_one, div_one] at huniq
    exact huniq

/-- **Proposition 5(1), `1 ≤ μ < 2`, every `S`.** Let `ν = μ - 1 ∈ [0, 1)`, `σ = √(ε/2)`,
`x_S = σS`. The selected problem has a solution if and only if `H_ν(x_S) ≠ 0`. In that case it
is unique, `H_sel = e^{-σ²((ξ+S)² - S²)} H_ν(σ(ξ+S))/H_ν(x_S)`, and
`Nu_* = D[εS - √(2ε) ν H_{ν-1}(x_S)/H_ν(x_S)]`. The fast solution is the derivative of the fast
solution for `μ - 1`: if `G` solves the equation with `μ`, then `G'` solves it with `μ + 1`. -/
theorem prop5_selected_ge_one {ε D μ S : ℝ} (hε : 0 < ε) (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) :
    ((∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-μ))) ↔ hermiteH (μ - 1) (√(ε / 2) * S) ≠ 0) ∧
    (hermiteH (μ - 1) (√(ε / 2) * S) ≠ 0 →
      ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-μ)) ∧
      (∀ ξ, H ξ = exp (-(√(ε / 2) ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) *
        hermiteH (μ - 1) (√(ε / 2) * (ξ + S)) / hermiteH (μ - 1) (√(ε / 2) * S)) ∧
      -D * H' 0 = D * (ε * S - √(2 * ε) * (μ - 1) * hermiteH (μ - 1 - 1) (√(ε / 2) * S) /
        hermiteH (μ - 1) (√(ε / 2) * S)) ∧
      -D * H' 0 = D * (ε * S - ε * (μ - 1) * M (1 - μ) (√(ε / 2) * S) /
        (2 * √(ε / 2) * (√(ε / 2) * S * M (1 - μ) (√(ε / 2) * S) + M (2 - μ) (√(ε / 2) * S)))) ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => (ξ + S) ^ (-μ)) → ∀ t ∈ Ici (0 : ℝ), G t = H t ∧ G' t = H' t) := by
  obtain ⟨H₀, H₀', H₀'', -, hd, hpos, -, ho, -, hform⟩ :=
    selected_solution (c := ε) (D := 1) (μ := μ - 1) hε one_pos (by linarith) (by linarith)
  simp only [div_one] at hd hform
  set σ := √(ε / 2) with hσdef
  have hσ : 0 < σ := sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = ε / 2 := sq_sqrt (by positivity)
  have hs0 : -1 < -(μ - 1) := by linarith
  set K0 := M (-(μ - 1)) 0 with hK0
  have hK0pos : 0 < K0 := M_pos hs0 0
  -- the explicit `H₀'`
  have hH₀eq : H₀ = fun ξ => exp (-(σ ^ 2 * ξ ^ 2)) * M (-(μ - 1)) (σ * ξ) / K0 := funext hform
  have hH₀' : ∀ y, H₀' y = (-(2 * σ ^ 2 * y) * exp (-(σ ^ 2 * y ^ 2)) * M (-(μ - 1)) (σ * y) +
      exp (-(σ ^ 2 * y ^ 2)) * (-2 * M (-(μ - 1) + 1) (σ * y) * σ)) / K0 := fun y => by
    have hE : HasDerivAt (fun ξ => exp (-(σ ^ 2 * ξ ^ 2)))
        (-(2 * σ ^ 2 * y) * exp (-(σ ^ 2 * y ^ 2))) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (σ ^ 2)).fun_neg.exp
      refine this.congr_deriv ?_
      simp; ring
    have hMc : HasDerivAt (fun ξ => M (-(μ - 1)) (σ * ξ))
        (-2 * M (-(μ - 1) + 1) (σ * y) * σ) y := by
      have := (hasDerivAt_M hs0 (σ * y)).comp y ((hasDerivAt_id y).const_mul σ)
      refine this.congr_deriv ?_
      simp
    have h1 := (hd y).1
    rw [hH₀eq] at h1
    exact h1.unique ((hE.fun_mul hMc).div_const K0)
  -- Hermite forms of `H₀` and `H₀'`
  have hΓ := Gamma_pos_of_pos (show 0 < 1 - (μ - 1) by linarith)
  have hH₀'herm : ∀ y, H₀' y = -(σ * Gamma (1 - (μ - 1)) * exp (-(σ ^ 2 * y ^ 2)) *
      hermiteH (μ - 1) (σ * y)) / K0 := fun y => by
    rw [hH₀' y]; unfold hermiteH
    rw [show -(μ - 1) + 1 = 1 - (μ - 1) by ring]
    field_simp; ring
  have hH₀herm : ∀ y, H₀ y = Gamma (1 - (μ - 1)) * exp (-(σ ^ 2 * y ^ 2)) *
      hermiteH (μ - 1 - 1) (σ * y) / K0 := fun y => by
    rw [hform y, hermiteH_of_neg (by linarith)]
    rw [show -(μ - 1 - 1) - 1 = -(μ - 1) by ring, show -(μ - 1 - 1) = 1 - (μ - 1) by ring]
    field_simp
  -- `H₀''` is differentiable, and `H₀'` solves the equation with `μ`
  have hode0 : ∀ y, H₀'' y = -(ε * y * H₀' y) - (μ - 1) * ε * H₀ y := fun y => by
    linarith [(hd y).2.2]
  have hH₀''d : ∀ y, HasDerivAt H₀''
      (-(ε * 1 * H₀' y + ε * y * H₀'' y) - (μ - 1) * ε * H₀' y) y := fun y =>
    (((((hasDerivAt_id' y).const_mul ε).fun_mul (hd y).2.1).fun_neg).fun_sub
      ((hd y).1.const_mul ((μ - 1) * ε))).congr_of_eventuallyEq (Eventually.of_forall hode0)
  have hf : IsSol (fun ξ => ξ + S) ε μ (fun ξ => H₀' (ξ + S)) (fun ξ => H₀'' (ξ + S)) :=
    fun t _ => by
      have hs := (hasDerivAt_id t).add_const S
      constructor
      · exact (((hd (t + S)).2.1.comp t hs).congr_deriv (by simp)).hasDerivWithinAt
      · refine (((hH₀''d (t + S)).comp t hs).congr_deriv ?_).hasDerivWithinAt
        ring
  -- `H₀` is fast for `μ - 1`
  have h0 : Tendsto (fun ξ => (ξ + 0) ^ (μ - 1) * H₀ ξ) atTop (𝓝 0) :=
    isLittleO_iff_tendsto.mp (by simpa using ho)
  -- `H₀'` is fast for `μ`
  have hfo : Tendsto (fun ξ => (ξ + S) ^ μ * H₀' (ξ + S)) atTop (𝓝 0) := by
    obtain ⟨ℓ, hℓ, hℓ'⟩ := slow_limit (drift_linear 0) hε (μ := μ - 1) (H := H₀) (H' := H₀')
      (H'' := H₀'') (fun x _ => (hd x).1) (fun x _ => (hd x).2.1)
      (fun x _ => by linear_combination (hd x).2.2)
    rw [tendsto_nhds_unique hℓ h0, mul_zero, neg_zero, show μ - 1 + 1 = μ by ring] at hℓ'
    simp only [add_zero] at hℓ'
    exact hℓ'.comp (tendsto_atTop_add_const_right _ S tendsto_id)
  -- the fast solution is nontrivial
  have hfn : H₀' (0 + S) ≠ 0 ∨ H₀'' (0 + S) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have z := hf.eq_zero (drift_linear S).cont hcon.1 hcon.2
    have hc : ∀ y, S ≤ y → H₀ y = H₀ S := fun y hy =>
      constant_of_has_deriv_right_zero (f := H₀) (a := S) (b := y)
        (fun x _ => (hd x).1.continuousAt.continuousWithinAt)
        (fun x hx => by
          have h0' : H₀' x = 0 := by
            have := (z (x - S) (mem_Ici.mpr (by linarith [hx.1]))).1
            simpa using this
          rw [← h0']; exact (hd x).1.hasDerivWithinAt) y ⟨hy, le_rfl⟩
    have hlim : Tendsto H₀ atTop (𝓝 0) := by
      simp only [add_zero] at h0
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun y _ => (hpos y).le⟩)
        (eventually_atTop.mpr ⟨1, fun y hy => ?_⟩) h0
      have := Real.one_le_rpow hy (show 0 ≤ μ - 1 by linarith)
      nlinarith [hpos y]
    have hconst : Tendsto H₀ atTop (𝓝 (H₀ S)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨S, fun y hy => (hc y hy).symm⟩)
    exact (hpos S).ne' (tendsto_nhds_unique hconst hlim)
  have hiff : H₀' S ≠ 0 ↔ hermiteH (μ - 1) (σ * S) ≠ 0 := by
    constructor
    · intro h hh; exact h (by rw [hH₀'herm S, hh]; ring)
    · intro hh
      rw [hH₀'herm S]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ.ne' hΓ.ne')
        (exp_pos _).ne') hh)) hK0pos.ne'
  have hsel := prop3_selected (drift_linear S) hε hf hfn (isLittleO_iff_tendsto.mpr hfo)
  refine ⟨hsel.1.trans (by rw [zero_add]; exact hiff), fun hh => ?_⟩
  have hc₀ : H₀' S ≠ 0 := hiff.mpr hh
  have hsq : √(2 * ε) = 2 * σ := by
    rw [show 2 * ε = 2 ^ 2 * (ε / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hεσ : ε = 2 * σ ^ 2 := by rw [hσ2]; ring
  have hexp := exp_pos (-(σ ^ 2 * S ^ 2))
  refine ⟨_, _, hf.div_const (H₀' S), by simp [hc₀], ?_, fun ξ => ?_, ?_, ?_,
    fun G G' hG hG0 hGo t ht => ?_⟩
  · rw [isLittleO_iff_tendsto]
    simpa [mul_div_assoc] using hfo.div_const (H₀' S)
  · have e : exp (-(σ ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) =
        exp (-(σ ^ 2 * (ξ + S) ^ 2)) / exp (-(σ ^ 2 * S ^ 2)) := by
      rw [← Real.exp_sub]; ring_nf
    change H₀' (ξ + S) / H₀' S = _
    rw [hH₀'herm, hH₀'herm, e]
    field_simp
  · show -D * (H₀'' (0 + S) / H₀' S) = _
    have hsplit : H₀'' (0 + S) / H₀' S = -(ε * S) - (μ - 1) * ε * (H₀ S / H₀' S) := by
      rw [zero_add, hode0 S]; field_simp
    set h₁ := hermiteH (μ - 1 - 1) (σ * S) with hh₁
    set h₀ := hermiteH (μ - 1) (σ * S) with hh₀
    have hratio : H₀ S / H₀' S = -(h₁ / h₀) / σ := by
      rw [hH₀herm S, hH₀'herm S, ← hh₁, ← hh₀]
      field_simp
    rw [hsplit, hratio, hsq, hεσ]
    field_simp
    ring
  · show -D * (H₀'' (0 + S) / H₀' S) = _
    have hsplit : H₀'' (0 + S) / H₀' S = -(ε * S) - (μ - 1) * ε * (H₀ S / H₀' S) := by
      rw [zero_add, hode0 S]; field_simp
    set m₁ := M (1 - μ) (σ * S) with hm₁
    set m₂ := M (2 - μ) (σ * S) with hm₂
    have hden : σ * S * m₁ + m₂ ≠ 0 := by
      intro h0'; apply hc₀
      rw [hH₀' S, show -(μ - 1) = 1 - μ by ring, show 1 - μ + 1 = 2 - μ by ring, ← hm₁, ← hm₂]
      have : -(2 * σ ^ 2 * S) * exp (-(σ ^ 2 * S ^ 2)) * m₁ +
          exp (-(σ ^ 2 * S ^ 2)) * (-2 * m₂ * σ) =
          -(2 * σ * exp (-(σ ^ 2 * S ^ 2))) * (σ * S * m₁ + m₂) := by ring
      rw [this, h0', mul_zero, zero_div]
    have hratio : H₀ S / H₀' S = -(m₁ / (2 * σ * (σ * S * m₁ + m₂))) := by
      rw [hform S, hH₀' S, show -(μ - 1) = 1 - μ by ring, show 1 - μ + 1 = 2 - μ by ring,
        ← hm₁, ← hm₂]
      have hm₁pos : 0 < m₁ := M_pos (by linarith) _
      have hden' : -(σ * S * m₁) - m₂ ≠ 0 := fun h => hden (by linarith)
      field_simp
      rw [div_eq_iff (fun h => hden' (by linarith))]
      ring
    rw [hsplit, hratio]
    ring
  · have h := hsel.2 G G' hG hG0 hGo t ht
    simpa using h

/-- **Proposition 5(1),(2) at `S = 0` for `1 ≤ μ < 2`.** With `ε = c/D`, the selected problem has a
unique solution. Its Nusselt number is `0` at `μ = 1` and equals the closed form
`Nu_* = √(2cD) Γ(1 - μ/2)/Γ((1 - μ)/2)` for `1 < μ < 2`, which is negative there
(`Exact.NuStar_neg`): the interior is hotter than the wall. -/
theorem prop5_S0_ge_one {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) :
    ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) ∧
      (μ = 1 → -D * H' 0 = 0) ∧ (1 < μ → -D * H' 0 = NuStar c D μ) ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) (c / D) μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) → ∀ t ∈ Ici (0 : ℝ), G t = H t ∧ G' t = H' t := by
  have hε : 0 < c / D := div_pos hc hD
  have hne : hermiteH (μ - 1) (√(c / D / 2) * 0) ≠ 0 := by
    unfold hermiteH
    rw [mul_zero, zero_mul, zero_add]
    exact (div_pos (mul_pos two_pos (M_pos (by linarith) 0))
      (Gamma_pos_of_pos (by linarith))).ne'
  obtain ⟨H, H', hH, hH0, hHo, -, -, hNu, huniq⟩ :=
    (prop5_selected_ge_one (D := D) (S := 0) hε hμ1 hμ2).2 hne
  refine ⟨H, H', hH, hH0, hHo, fun h1 => ?_, fun h1 => ?_, huniq⟩
  · rw [hNu, h1]; ring
  · rw [hNu]
    set σ := √(c / D / 2) with hσdef
    have hσ : 0 < σ := sqrt_pos.mpr (by positivity)
    have hσ2 : σ ^ 2 = c / D / 2 := sq_sqrt (by positivity)
    have e1 : M (1 - μ) 0 = 1 / 2 * Gamma (1 - μ / 2) := by
      rw [M_zero (by linarith)]; congr 2; ring
    have e2 : M (2 - μ) 0 = 1 / 2 * ((1 - μ) / 2 * Gamma ((1 - μ) / 2)) := by
      rw [M_zero (by linarith), show (2 - μ + 1) / 2 = (1 - μ) / 2 + 1 by ring,
        Real.Gamma_add_one (by intro h; linarith)]
    have hG := Gamma_neg_of_mem (show -1 < (1 - μ) / 2 by linarith)
      (show (1 - μ) / 2 < 0 by linarith)
    have hsq : √(2 * c * D) = 2 * D * σ := by
      rw [show 2 * c * D = (2 * D * σ) ^ 2 by rw [mul_pow, hσ2]; field_simp]
      exact sqrt_sq (by positivity)
    simp only [NuStar, mul_zero, zero_mul, zero_add]
    rw [e1, e2, hsq, show c / D = 2 * σ ^ 2 by rw [hσ2]; ring]
    have h1μ : 1 - μ ≠ 0 := by linarith
    field_simp
    ring

end Nanofluid.Shifted
