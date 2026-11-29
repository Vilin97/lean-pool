/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.ExactSelected
public import LeanPool.NanofluidFormal.Digamma

/-!
Formalization of `paper/main.tex`, Proposition 5(3) (conductivity reversal at fixed `B`), for the
closed form `Nu* = √(2A₅Pr D) Γ(1-μ/2)/Γ((1-μ)/2)` (`S = 0`) of `ExactSelected.lean`.

At fixed `B` (and fixed `A₁, A₂, A₅, Pr, Ra`) one has `μ = k A₆` with `k = A₁B/(A₂A₅Pr) > 0`.  We
prove
* `∂ ln Nu*/∂ ln A₆ = A₆/(2D) - g(μ)/2`, `g(μ) = μ [ψ(1 - μ/2) - ψ((1-μ)/2)]`;
* `g` is continuous and strictly increasing on `[0, 1)`, `g(0) = 0`, `g → ∞` as `μ → 1⁻`;
* hence for every `A₆/D > 0` there is a unique `μ* ∈ (0, 1)` with `g(μ*) = A₆/D`, and a higher
  conductivity lowers `Nu*` iff `μ > μ*`.
The quoted numerical values `μ* = 0.3967, 0.3198, 0.2546` are not formalized.
As in `ExactSelected.lean`, the closed form itself is taken as a definition.
-/

@[expose] public section

open Filter Topology Set Real

namespace Nanofluid.Exact

open Nanofluid.Digamma

/-- `g(μ) = μ [ψ(1 - μ/2) - ψ((1 - μ)/2)]`. -/
noncomputable def gfun (μ : ℝ) : ℝ := μ * (psi (1 - μ / 2) - psi ((1 - μ) / 2))

lemma gfun_eq (μ : ℝ) : gfun μ = μ * halfShift ((1 - μ) / 2) := by
  simp only [gfun, halfShift]; ring_nf

@[simp] lemma gfun_zero : gfun 0 = 0 := by simp [gfun]

/-- `g` is strictly increasing on `[0, 1)`. -/
theorem gfun_strictMonoOn : StrictMonoOn gfun (Ico 0 1) := by
  intro μ₁ h₁ μ₂ h₂ h
  rw [gfun_eq, gfun_eq]
  have hb₁ : 0 < (1 - μ₁) / 2 := by linarith [h₁.2]
  have hb₂ : 0 < (1 - μ₂) / 2 := by linarith [h₂.2]
  have hlt := halfShift_strictAntiOn (mem_Ioi.mpr hb₂) (mem_Ioi.mpr hb₁) (by linarith)
  have hpos := halfShift_pos hb₂
  calc μ₁ * halfShift ((1 - μ₁) / 2) ≤ μ₁ * halfShift ((1 - μ₂) / 2) :=
        mul_le_mul_of_nonneg_left hlt.le h₁.1
    _ < μ₂ * halfShift ((1 - μ₂) / 2) := mul_lt_mul_of_pos_right h hpos

theorem gfun_continuousOn : ContinuousOn gfun (Ico 0 1) := by
  have h : ContinuousOn (fun μ : ℝ => μ * halfShift ((1 - μ) / 2)) (Ico 0 1) :=
    continuousOn_id.mul (halfShift_continuousOn.comp
      ((continuousOn_const.sub continuousOn_id).div_const 2)
      fun μ hμ => mem_Ioi.mpr (by have := hμ.2; linarith))
  exact h.congr fun μ _ => gfun_eq μ

/-- `g(μ) → ∞` as `μ → 1⁻`. -/
theorem gfun_tendsto_one : Tendsto gfun (𝓝[<] 1) atTop := by
  have hb : Tendsto (fun μ : ℝ => (1 - μ) / 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun μ : ℝ => (1 - μ) / 2) (𝓝 1) (𝓝 ((1 - 1) / 2)) :=
        ((continuous_const.sub continuous_id).div_const 2).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      exact mem_Ioi.mpr (by have := mem_Iio.mp hμ; linarith)
  have h1 : Tendsto (fun μ : ℝ => μ) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 1)
  have := h1.pos_mul_atTop one_pos (halfShift_tendsto_zero.comp hb)
  exact this.congr fun μ => (gfun_eq μ).symm

/-- **Existence and uniqueness of the threshold.** For every `r > 0` there is a unique
`μ* ∈ (0, 1)` with `g(μ*) = r`. -/
theorem exists_unique_threshold {r : ℝ} (hr : 0 < r) : ∃! μ, μ ∈ Ioo (0 : ℝ) 1 ∧ gfun μ = r := by
  obtain ⟨μ₁, hμ₁, hg₁⟩ : ∃ μ₁ ∈ Ioo (0 : ℝ) 1, r < gfun μ₁ := by
    have hev := (gfun_tendsto_one.eventually_gt_atTop r).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨μ, hμ1, hμ2⟩ := hev.exists
    exact ⟨μ, hμ2, hμ1⟩
  have hsub : Icc 0 μ₁ ⊆ Ico 0 1 := fun μ hμ => ⟨hμ.1, by linarith [hμ.2, hμ₁.2]⟩
  obtain ⟨μ, hμ, hgμ⟩ := intermediate_value_Icc hμ₁.1.le (gfun_continuousOn.mono hsub)
    ⟨by simp [hr.le], hg₁.le⟩
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hgμ; linarith
  refine ⟨μ, ⟨⟨lt_of_le_of_ne hμ.1 (Ne.symm hμ0), by linarith [hμ.2, hμ₁.2]⟩, hgμ⟩, ?_⟩
  rintro ν ⟨hν, hgν⟩
  exact gfun_strictMonoOn.injOn ⟨hν.1.le, hν.2⟩ (hsub hμ) (hgν.trans hgμ.symm)

/-- **Proposition 5(3), elasticity at fixed `B`.** With `μ = k A₆`, `k > 0`, `0 < k A₆ < 1`:
`∂ ln Nu*/∂ ln A₆ = A₆/(2D) - g(μ)/2`. -/
theorem elasticity_fixedB {c Ra k A₆ : ℝ} (hc : 0 < c) (hRa : 0 ≤ Ra)
    (hA₆ : 0 < A₆) (hμ : k * A₆ < 1) :
    HasDerivAt (fun a => log (NuStar c (a + Ra) (k * a)))
      (1 / (2 * (A₆ + Ra)) - gfun (k * A₆) / (2 * A₆)) A₆ ∧
    A₆ * (1 / (2 * (A₆ + Ra)) - gfun (k * A₆) / (2 * A₆)) =
      A₆ / (2 * (A₆ + Ra)) - gfun (k * A₆) / 2 := by
  have hD : 0 < A₆ + Ra := by linarith
  refine ⟨?_, by field_simp⟩
  -- the three logarithmic pieces
  have hu1 : 0 < 1 - k * A₆ / 2 := by linarith
  have hu2 : 0 < (1 - k * A₆) / 2 := by linarith
  have h1 : HasDerivAt (fun a => log (2 * c * (a + Ra)) / 2) (1 / (2 * (A₆ + Ra))) A₆ := by
    have := ((((hasDerivAt_id A₆).add_const Ra).const_mul (2 * c)).log
      (show 2 * c * (id A₆ + Ra) ≠ 0 from (mul_pos (by positivity) hD).ne')).div_const 2
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  have h2 : HasDerivAt (fun a => log (Gamma (1 - k * a / 2)))
      (psi (1 - k * A₆ / 2) * (-(k / 2))) A₆ := by
    have hin : HasDerivAt (fun a : ℝ => 1 - k * a / 2) (-(k / 2)) A₆ := by
      have := ((hasDerivAt_id A₆).const_mul k).div_const 2 |>.const_sub 1
      refine this.congr_deriv ?_; ring
    have hG : HasDerivAt Gamma (deriv Gamma ((fun a : ℝ => 1 - k * a / 2) A₆))
        ((fun a : ℝ => 1 - k * a / 2) A₆) := hasDerivAt_Gamma hu1
    have hc : HasDerivAt (Gamma ∘ fun a : ℝ => 1 - k * a / 2)
        (deriv Gamma ((fun a : ℝ => 1 - k * a / 2) A₆) * (-(k / 2))) A₆ := hG.comp A₆ hin
    have := hc.log (show (Gamma ∘ fun a : ℝ => 1 - k * a / 2) A₆ ≠ 0 from
      (Gamma_pos_of_pos hu1).ne')
    refine this.congr_deriv ?_
    simp only [psi, Function.comp_def]; ring
  have h3 : HasDerivAt (fun a => log (Gamma ((1 - k * a) / 2)))
      (psi ((1 - k * A₆) / 2) * (-(k / 2))) A₆ := by
    have hin : HasDerivAt (fun a : ℝ => (1 - k * a) / 2) (-(k / 2)) A₆ := by
      have := (((hasDerivAt_id A₆).const_mul k).const_sub 1).div_const 2
      refine this.congr_deriv ?_; ring
    have hG : HasDerivAt Gamma (deriv Gamma ((fun a : ℝ => (1 - k * a) / 2) A₆))
        ((fun a : ℝ => (1 - k * a) / 2) A₆) := hasDerivAt_Gamma hu2
    have hc : HasDerivAt (Gamma ∘ fun a : ℝ => (1 - k * a) / 2)
        (deriv Gamma ((fun a : ℝ => (1 - k * a) / 2) A₆) * (-(k / 2))) A₆ := hG.comp A₆ hin
    have := hc.log (show (Gamma ∘ fun a : ℝ => (1 - k * a) / 2) A₆ ≠ 0 from
      (Gamma_pos_of_pos hu2).ne')
    refine this.congr_deriv ?_
    simp only [psi, Function.comp_def]; ring
  have h := (h1.fun_add h2).fun_sub h3
  have hev : (fun a => log (NuStar c (a + Ra) (k * a))) =ᶠ[𝓝 A₆]
      fun a => log (2 * c * (a + Ra)) / 2 + log (Gamma (1 - k * a / 2)) -
        log (Gamma ((1 - k * a) / 2)) := by
    have hopen : IsOpen {a : ℝ | 0 < a + Ra ∧ k * a < 1} :=
      (isOpen_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun a => a + Ra) continuous_const
        (continuous_id.add continuous_const)).inter
        (isOpen_lt (f := fun a : ℝ => k * a) (g := fun _ => (1 : ℝ))
          (continuous_const.mul continuous_id) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hD, hμ⟩] with a ha
    obtain ⟨ha1, ha2⟩ := ha
    have hp1 : 0 < 2 * c * (a + Ra) := by positivity
    have hg1 := Gamma_pos_of_pos (show 0 < 1 - k * a / 2 by linarith)
    have hg2 := Gamma_pos_of_pos (show 0 < (1 - k * a) / 2 by linarith)
    simp only [NuStar]
    rw [log_div (by positivity) hg2.ne', log_mul (sqrt_pos.mpr hp1).ne' hg1.ne',
      log_sqrt hp1.le]
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [gfun]
  field_simp
  ring

/-- **Proposition 5(3), reversal criterion.** For `D = A₆ + Ra` there is a unique `μ* ∈ (0, 1)`
with `g(μ*) = A₆/D`, and on the positive-flux branch `0 ≤ μ < 1` the elasticity
`A₆/(2D) - g(μ)/2` is negative (a higher conductivity lowers `Nu*`) iff `μ > μ*`. -/
theorem reversal_threshold {A₆ Ra : ℝ} (hA₆ : 0 < A₆) (hRa : 0 ≤ Ra) :
    ∃ μs ∈ Ioo (0 : ℝ) 1, gfun μs = A₆ / (A₆ + Ra) ∧
      ∀ μ ∈ Ico (0 : ℝ) 1, (A₆ / (2 * (A₆ + Ra)) - gfun μ / 2 < 0 ↔ μs < μ) := by
  have hr : 0 < A₆ / (A₆ + Ra) := div_pos hA₆ (by linarith)
  obtain ⟨μs, ⟨hμs, hg⟩, -⟩ := exists_unique_threshold hr
  refine ⟨μs, hμs, hg, fun μ hμ => ?_⟩
  have e : A₆ / (2 * (A₆ + Ra)) = (A₆ / (A₆ + Ra)) / 2 := by
    field_simp
  rw [e, ← hg, sub_neg, div_lt_div_iff_of_pos_right two_pos]
  exact gfun_strictMonoOn.lt_iff_lt ⟨hμs.1.le, hμs.2⟩ hμ

end Nanofluid.Exact
