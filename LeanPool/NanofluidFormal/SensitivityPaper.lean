/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.SensitivityBound

/-!
Paper-facing statements of Proposition 1 and Corollary 1 (`paper/main.tex`, Section 3), for the
flat limit and for the curved stretching sheet, starting from the boundary-value problem

* flat:   `D H'' + A₅ Pr F H' = 0`,
* curved: `D (H'' + H'/R) + A₅ Pr (κ/R) F H' = 0`, `R = ξ + κ`,

with `H(0) = 1`, `H(∞) = 0`, `D = A₆ + Ra`, `Nu = -D H'(0)`.  The flow `F` is fixed (it does not
depend on `A₆`), continuous, nondecreasing and non-constant on `[0, ∞)` with `F(0) ≥ 0`; this is
implied by the paper's hypotheses `F(0) ≥ 0`, `F' ≥ 0`, `F' ≢ 0`.  We write `c = A₅ Pr > 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace Nanofluid.Sensitivity

/-- Hypotheses on the fixed flow `F` on `[0, ∞)` (Proposition 1). -/
structure FlowHyp (F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F (Ici 0)
  mono : MonotoneOn F (Ici 0)
  nonneg : 0 ≤ F 0
  nonconst : ∃ x ∈ Ici (0 : ℝ), F 0 < F x

/-! ### Flat limit -/

/-- `u(ξ) = ε ∫₀^ξ F`. -/
noncomputable def uFlat (F : ℝ → ℝ) (ε x : ℝ) : ℝ := ε * ∫ t in (0 : ℝ)..x, F t

/-- `I = ∫₀^∞ e^{-u}`. -/
noncomputable def IFlat (F : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), exp (-uFlat F ε x)

/-- `⟨u⟩ = ∫₀^∞ u e^{-u} / ∫₀^∞ e^{-u}`. -/
noncomputable def meanFlat (F : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), uFlat F ε x * exp (-uFlat F ε x)) / IFlat F ε

/-- `Nu(A₆) = D / I(c/D)` with `D = A₆ + Ra`. -/
noncomputable def NuFlat (F : ℝ → ℝ) (c Ra a : ℝ) : ℝ := (a + Ra) / IFlat F (c / (a + Ra))

variable {F : ℝ → ℝ}

/-- The continuous, globally monotone extension used in the core argument. -/
lemma FlowHyp.drift (hF : FlowHyp F) : Drift (fun x => F (max x 0)) where
  cont := hF.cont.comp_continuous (continuous_id.max continuous_const)
    (fun x => mem_Ici.mpr (le_max_right _ _))
  mono := fun x y hxy => hF.mono (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
    (max_le_max hxy le_rfl)
  nonneg := by simpa using hF.nonneg
  nonconst := by
    obtain ⟨x, hx, hFx⟩ := hF.nonconst
    exact ⟨x, by simpa [max_eq_left (mem_Ici.mp hx)] using hFx⟩

lemma Φ_flat (x : ℝ) (hx : 0 ≤ x) :
    Φ (fun x => F (max x 0)) x = ∫ t in (0 : ℝ)..x, F t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx] at ht
  simp [max_eq_left ht.1]

lemma I_flat (ε : ℝ) : I (fun x => F (max x 0)) ε = IFlat F ε := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [uFlat, Φ_flat x (le_of_lt hx)]

lemma mean_flat (ε : ℝ) : meanU (fun x => F (max x 0)) ε = meanFlat F ε := by
  unfold meanU meanFlat J
  rw [I_flat, ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [uFlat, Φ_flat x (le_of_lt hx)]
  ring

lemma Nu_flat (c Ra : ℝ) : Nu (fun x => F (max x 0)) c Ra = NuFlat F c Ra := by
  funext a; simp only [Nu, NuFlat, I_flat]

/-- **Proposition 1, quadrature formula (flat limit).** Every solution of the source-free flat
energy equation `D H'' + c F H' = 0` on `[0, ∞)` with `H(0) = 1` and `H(∞) = 0` has
`Nu = -D H'(0) = D / ∫₀^∞ e^{-u}`, `u = (c/D) ∫₀^ξ F`. -/
theorem prop1_flat_nusselt (hF : FlowHyp F) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' x) (Ici 0) x)
    (hH' : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H' (H'' x) (Ici 0) x)
    (hode : ∀ x ∈ Ici (0 : ℝ), D * H'' x + c * F x * H' x = 0)
    (h0 : H 0 = 1) (hinf : Tendsto H atTop (𝓝 0)) :
    -D * H' 0 = D / IFlat F (c / D) := by
  have h := hF.drift.deriv_zero_of_solution hc hD hH hH'
    (fun x hx => by simpa [max_eq_left (mem_Ici.mp hx)] using hode x hx) h0 hinf
  rw [h, I_flat]
  ring

/-- **Proposition 1 (flat limit).** `∂ ln Nu / ∂ ln A₆ = (A₆/D)(1 - ⟨u⟩)` and
`0 < ∂ ln Nu / ∂ ln A₆ < A₆/D`. -/
theorem prop1_flat (hF : FlowHyp F) {c Ra A₆ : ℝ} (hc : 0 < c) (hRa : 0 ≤ Ra) (hA₆ : 0 < A₆) :
    HasDerivAt (fun a => log (NuFlat F c Ra a))
      ((1 - meanFlat F (c / (A₆ + Ra))) / (A₆ + Ra)) A₆ ∧
    A₆ * deriv (fun a => log (NuFlat F c Ra a)) A₆ =
      A₆ / (A₆ + Ra) * (1 - meanFlat F (c / (A₆ + Ra))) ∧
    0 < A₆ / (A₆ + Ra) * (1 - meanFlat F (c / (A₆ + Ra))) ∧
    A₆ / (A₆ + Ra) * (1 - meanFlat F (c / (A₆ + Ra))) < A₆ / (A₆ + Ra) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF.drift.elasticity hc hRa hA₆
  rw [Nu_flat, mean_flat] at h1
  rw [mean_flat] at h2 h3 h4
  exact ⟨h1, by rw [h1.deriv, h2], h3, h4⟩

/-- **Corollary 1 (flat limit).** If two closures give `A₆ˢ > A₆ᶜ > 0` at the same flow, then
`0 < ln(Nuˢ/Nuᶜ) < ln((A₆ˢ + Ra)/(A₆ᶜ + Ra))`. -/
theorem cor1_flat (hF : FlowHyp F) {c Ra As Ac : ℝ} (hc : 0 < c) (hRa : 0 ≤ Ra)
    (hAc : 0 < Ac) (hlt : Ac < As) :
    0 < log (NuFlat F c Ra As / NuFlat F c Ra Ac) ∧
    log (NuFlat F c Ra As / NuFlat F c Ra Ac) < log ((As + Ra) / (Ac + Ra)) := by
  have := hF.drift.finite_difference hc hRa hAc hlt
  rwa [Nu_flat] at this

/-! ### Curved stretching sheet -/

/-- The drift in the variable `s = ln(R/κ)`: `f(s) = κ F(κ(eˢ - 1))`. -/
noncomputable def fCurv (F : ℝ → ℝ) (κ s : ℝ) : ℝ := κ * F (κ * (exp s - 1))

/-- `u(s) = ε κ ∫₀ˢ F(ξ(s')) ds'`. -/
noncomputable def uCurv (F : ℝ → ℝ) (κ ε s : ℝ) : ℝ := ε * ∫ t in (0 : ℝ)..s, fCurv F κ t

/-- `I = ∫₀^∞ e^{-u(s)} ds`. -/
noncomputable def ICurv (F : ℝ → ℝ) (κ ε : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), exp (-uCurv F κ ε s)

/-- The mean `⟨u⟩ = ∫₀^∞ u e^{-u} ds / ∫₀^∞ e^{-u} ds` in the curved case. -/
noncomputable def meanCurv (F : ℝ → ℝ) (κ ε : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), uCurv F κ ε s * exp (-uCurv F κ ε s)) / ICurv F κ ε

/-- `Nu(A₆) = D / (κ I(c/D))`. -/
noncomputable def NuCurv (F : ℝ → ℝ) (κ c Ra a : ℝ) : ℝ := (a + Ra) / (κ * ICurv F κ (c / (a + Ra)))

lemma xi_nonneg {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) : 0 ≤ κ * (exp s - 1) :=
  mul_nonneg hκ.le (by linarith [one_le_exp hs])

lemma FlowHyp.drift_curv (hF : FlowHyp F) {κ : ℝ} (hκ : 0 < κ) :
    Drift (fun s => κ * F (max (κ * (exp s - 1)) 0)) where
  cont := continuous_const.mul (hF.cont.comp_continuous
    ((continuous_const.mul (continuous_exp.sub continuous_const)).max continuous_const)
    (fun x => mem_Ici.mpr (le_max_right _ _)))
  mono := fun s t hst => mul_le_mul_of_nonneg_left
    (hF.mono (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
      (max_le_max (mul_le_mul_of_nonneg_left (by linarith [exp_le_exp.mpr hst]) hκ.le) le_rfl))
    hκ.le
  nonneg := by simpa using mul_nonneg hκ.le hF.nonneg
  nonconst := by
    obtain ⟨x, hx, hFx⟩ := hF.nonconst
    have hx0 := mem_Ici.mp hx
    refine ⟨log (1 + x / κ), ?_⟩
    have h1 : 0 < 1 + x / κ := by positivity
    have h2 : κ * (exp (log (1 + x / κ)) - 1) = x := by
      rw [exp_log h1]; field_simp; ring
    simp only [exp_zero, sub_self, mul_zero, max_self, h2, max_eq_left hx0]
    exact mul_lt_mul_of_pos_left hFx hκ

lemma Φ_curv {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (hs : 0 ≤ s) :
    Φ (fun s => κ * F (max (κ * (exp s - 1)) 0)) s = ∫ t in (0 : ℝ)..s, fCurv F κ t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hs] at ht
  simp [fCurv, max_eq_left (xi_nonneg hκ ht.1)]

lemma I_curv {κ : ℝ} (hκ : 0 < κ) (ε : ℝ) :
    I (fun s => κ * F (max (κ * (exp s - 1)) 0)) ε = ICurv F κ ε := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [uCurv, Φ_curv hκ x (le_of_lt hx)]

lemma mean_curv {κ : ℝ} (hκ : 0 < κ) (ε : ℝ) :
    meanU (fun s => κ * F (max (κ * (exp s - 1)) 0)) ε = meanCurv F κ ε := by
  unfold meanU meanCurv J
  rw [I_curv hκ, ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [uCurv, Φ_curv hκ x (le_of_lt hx)]
  ring

lemma Nu_curv {κ : ℝ} (hκ : 0 < κ) (c Ra : ℝ) :
    NuCurv F κ c Ra = fun a => Nu (fun s => κ * F (max (κ * (exp s - 1)) 0)) c Ra a / κ := by
  funext a
  simp only [Nu, NuCurv, I_curv hκ]
  rw [div_div, mul_comm]

/-- **Proposition 1, quadrature formula (curved sheet).** Every solution of the source-free curved
energy equation `D (H'' + H'/R) + c (κ/R) F H' = 0` on `[0, ∞)` with `H(0) = 1`, `H(∞) = 0` has
`Nu = -D H'(0) = D / (κ I)` with `I = ∫₀^∞ e^{-u(s)} ds`, `s = ln(R/κ)`,
`u(s) = (c/D) κ ∫₀ˢ F`. -/
theorem prop1_curved_nusselt (hF : FlowHyp F) {κ c D : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hD : 0 < D) {H H' H'' : ℝ → ℝ}
    (hH : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' x) (Ici 0) x)
    (hH' : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H' (H'' x) (Ici 0) x)
    (hode : ∀ x ∈ Ici (0 : ℝ),
      D * (H'' x + H' x / (x + κ)) + c * (κ / (x + κ)) * F x * H' x = 0)
    (h0 : H 0 = 1) (hinf : Tendsto H atTop (𝓝 0)) :
    -D * H' 0 = D / (κ * ICurv F κ (c / D)) := by
  set ξ : ℝ → ℝ := fun s => κ * (exp s - 1) with hξdef
  have hξd : ∀ s, HasDerivAt ξ (κ * exp s) s := fun s => by
    have := ((hasDerivAt_exp s).sub_const 1).const_mul κ
    exact this
  have hmaps : MapsTo ξ (Ici 0) (Ici 0) := fun s hs => mem_Ici.mpr (xi_nonneg hκ (mem_Ici.mp hs))
  have hξ0 : ξ 0 = 0 := by simp [hξdef]
  have hR : ∀ s, ξ s + κ = κ * exp s := fun s => by simp only [hξdef]; ring
  set K' : ℝ → ℝ := fun s => κ * exp s * H' (ξ s) with hK'def
  set K'' : ℝ → ℝ := fun s =>
    κ * exp s * H' (ξ s) + κ * exp s * (H'' (ξ s) * (κ * exp s)) with hK''def
  have hK : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (H ∘ ξ) (K' s) (Ici 0) s := fun s hs => by
    have := (hH (ξ s) (hmaps hs)).comp s (hξd s).hasDerivWithinAt hmaps
    refine this.congr_deriv ?_
    simp only [hK'def]; ring
  have hK' : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt K' (K'' s) (Ici 0) s := fun s hs => by
    have h1 := (hH' (ξ s) (hmaps hs)).comp s (hξd s).hasDerivWithinAt hmaps
    have h2 := (((hasDerivAt_exp s).const_mul κ).hasDerivWithinAt (s := Ici 0)).fun_mul h1
    refine h2.congr_deriv ?_
    simp only [hK''def, Function.comp_def]
  have hodeK : ∀ s ∈ Ici (0 : ℝ), D * K'' s +
      c * (fun s => κ * F (max (κ * (exp s - 1)) 0)) s * K' s = 0 := fun s hs => by
    have hξs := mem_Ici.mp (hmaps hs)
    have h := hode (ξ s) (hmaps hs)
    have hRpos : 0 < ξ s + κ := by linarith
    rw [hR s] at h hRpos
    simp only [hK''def, hK'def]
    have he := exp_pos s
    field_simp at h
    simp only [hξdef] at h ⊢
    rw [max_eq_left (xi_nonneg hκ (mem_Ici.mp hs))]
    linear_combination (κ * exp s) * h
  have hK0 : (H ∘ ξ) 0 = 1 := by simp [hξ0, h0]
  have hKinf : Tendsto (H ∘ ξ) atTop (𝓝 0) := by
    refine hinf.comp ?_
    have := (tendsto_atTop_add_const_right _ (-1) tendsto_exp_atTop).const_mul_atTop hκ
    exact this.congr fun s => by simp only [hξdef]; ring
  have h := (hF.drift_curv hκ).deriv_zero_of_solution hc hD hK hK' hodeK hK0 hKinf
  rw [I_curv hκ] at h
  simp only [hK'def, exp_zero, mul_one, hξ0] at h
  have hI : 0 < ICurv F κ (c / D) := by
    rw [← I_curv hκ]; exact (hF.drift_curv hκ).I_pos (div_pos hc hD)
  have : H' 0 = -1 / (κ * ICurv F κ (c / D)) := by
    field_simp
    field_simp at h
    linarith
  rw [this]
  field_simp

/-- **Proposition 1 (curved sheet).** `∂ ln Nu / ∂ ln A₆ = (A₆/D)(1 - ⟨u⟩) ∈ (0, A₆/D)`. -/
theorem prop1_curved (hF : FlowHyp F) {κ c Ra A₆ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hRa : 0 ≤ Ra)
    (hA₆ : 0 < A₆) :
    HasDerivAt (fun a => log (NuCurv F κ c Ra a))
      ((1 - meanCurv F κ (c / (A₆ + Ra))) / (A₆ + Ra)) A₆ ∧
    A₆ * deriv (fun a => log (NuCurv F κ c Ra a)) A₆ =
      A₆ / (A₆ + Ra) * (1 - meanCurv F κ (c / (A₆ + Ra))) ∧
    0 < A₆ / (A₆ + Ra) * (1 - meanCurv F κ (c / (A₆ + Ra))) ∧
    A₆ / (A₆ + Ra) * (1 - meanCurv F κ (c / (A₆ + Ra))) < A₆ / (A₆ + Ra) := by
  have hdr := hF.drift_curv hκ
  obtain ⟨h1, h2, h3, h4⟩ := hdr.elasticity hc hRa hA₆
  rw [mean_curv hκ] at h1 h2 h3 h4
  have hD : 0 < A₆ + Ra := by linarith
  have hderiv : HasDerivAt (fun a => log (NuCurv F κ c Ra a))
      ((1 - meanCurv F κ (c / (A₆ + Ra))) / (A₆ + Ra)) A₆ := by
    have hev : (fun a => log (NuCurv F κ c Ra a)) =ᶠ[𝓝 A₆]
        fun a => log (Nu (fun s => κ * F (max (κ * (exp s - 1)) 0)) c Ra a) - log κ := by
      filter_upwards [Ioi_mem_nhds (show -Ra < A₆ by linarith)] with b hb
      have hb' : 0 < b + Ra := by simp only [mem_Ioi] at hb; linarith
      rw [Nu_curv hκ]
      exact log_div (hdr.Nu_pos hc hb').ne' hκ.ne'
    exact ((h1.sub_const (log κ)).congr_of_eventuallyEq hev)
  exact ⟨hderiv, by rw [hderiv.deriv, h2], h3, h4⟩

/-- **Corollary 1 (curved sheet).** -/
theorem cor1_curved (hF : FlowHyp F) {κ c Ra As Ac : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hRa : 0 ≤ Ra) (hAc : 0 < Ac) (hlt : Ac < As) :
    0 < log (NuCurv F κ c Ra As / NuCurv F κ c Ra Ac) ∧
    log (NuCurv F κ c Ra As / NuCurv F κ c Ra Ac) < log ((As + Ra) / (Ac + Ra)) := by
  have := (hF.drift_curv hκ).finite_difference hc hRa hAc hlt
  rw [Nu_curv hκ]
  have hκ' := hκ.ne'
  rwa [div_div_div_cancel_right₀ hκ']

end Nanofluid.Sensitivity
