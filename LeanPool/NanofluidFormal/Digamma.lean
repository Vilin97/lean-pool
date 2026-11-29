/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv

/-!
The real digamma function `ψ = Γ'/Γ` on `(0, ∞)`.

Mathlib provides `Complex.digamma` but no real-variable theory.  We prove, without any series
manipulation of `Γ` itself:

* `psi_add_one`: `ψ(x + 1) = ψ(x) + 1/x`;
* `psi_monotoneOn`: `ψ` is nondecreasing on `(0, ∞)` (from log-convexity of `Γ`);
* `psi_continuousOn`: `ψ` is continuous on `(0, ∞)` (via the holomorphy of `Γ`);
* `tendsto_halfShift_sum`: for `b > 0`,
  `ψ(b + ½) - ψ(b) = lim_n Σ_{k<n} (1/(b+k) - 1/(b+k+½))`;
* `halfShift_strictAntiOn`, `halfShift_ge`: `b ↦ ψ(b + ½) - ψ(b)` is strictly decreasing and
  bounded below by `1/b - 1/(b + ½)`.

These are general facts about the digamma function, independent of the physical application.
-/

@[expose] public section

open Filter Topology Set Real

namespace Nanofluid.Digamma

/-- The real digamma function `ψ(x) = Γ'(x)/Γ(x)`. -/
noncomputable def psi (x : ℝ) : ℝ := deriv Gamma x / Gamma x

lemma not_neg_nat {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -m := fun m h => by
  have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith

lemma hasDerivAt_Gamma {x : ℝ} (hx : 0 < x) : HasDerivAt Gamma (deriv Gamma x) x :=
  (differentiableAt_Gamma (not_neg_nat hx)).hasDerivAt

/-- `ψ(x + 1) = ψ(x) + 1/x`. -/
theorem psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  have h1 : HasDerivAt (fun y => Gamma (y + 1)) (deriv Gamma (x + 1)) x :=
    (hasDerivAt_Gamma (by linarith : 0 < x + 1)).comp_add_const x 1
  have h2 : HasDerivAt (fun y => y * Gamma y) (1 * Gamma x + x * deriv Gamma x) x :=
    (hasDerivAt_id x).fun_mul (hasDerivAt_Gamma hx)
  have hev : (fun y => Gamma (y + 1)) =ᶠ[𝓝 x] fun y => y * Gamma y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Gamma_add_one (ne_of_gt hy)
  have key := h1.unique (h2.congr_of_eventuallyEq hev)
  have hG := (Gamma_pos_of_pos hx).ne'
  simp only [psi]
  rw [key, Gamma_add_one hx.ne']
  field_simp
  ring

/-- `ψ(x + n) = ψ(x) + Σ_{k<n} 1/(x + k)`. -/
theorem psi_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← psi_add_one hxn]
    push_cast; ring_nf

/-- `ψ` is nondecreasing on `(0, ∞)`. -/
theorem psi_monotoneOn : MonotoneOn psi (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (log ∘ Gamma) (psi x) x := fun x hx =>
    (hasDerivAt_Gamma hx).log (Gamma_pos_of_pos hx).ne'
  have hmono := convexOn_log_Gamma.monotoneOn_deriv fun x hx => (hd x hx).differentiableAt
  intro a ha b hb hab
  have := hmono ha hb hab
  rwa [(hd a ha).deriv, (hd b hb).deriv] at this

/-- `ψ` is continuous on `(0, ∞)`. -/
theorem psi_continuousOn : ContinuousOn psi (Ioi 0) := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma U := fun s hs =>
    (Complex.differentiableAt_Gamma s fun m h => by
      have h' := congrArg Complex.re h
      simp at h'
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      simp only [hU, mem_ofPred_eq] at hs
      linarith).differentiableWithinAt
  have hcd : ContinuousOn (deriv Complex.Gamma) U :=
    (hdiff.contDiffOn (n := 1) hUo).continuousOn_deriv_of_isOpen hUo le_rfl
  -- the real derivative is the real part of the complex one
  have hreal : ∀ x ∈ Ioi (0 : ℝ), deriv Gamma x = (deriv Complex.Gamma (x : ℂ)).re := by
    intro x hx
    have hs : (x : ℂ) ∈ U := by simp [hU, mem_Ioi.mp hx]
    have h := ((hdiff _ hs).differentiableAt (hUo.mem_nhds hs)).hasDerivAt.real_of_complex
    have e : (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) = Gamma := by
      funext y; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [e] at h
    exact h.deriv
  have hc1 : ContinuousOn (fun x : ℝ => (deriv Complex.Gamma (x : ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      (hcd.comp Complex.continuous_ofReal.continuousOn fun x hx => by simp [hU, mem_Ioi.mp hx])
  have hc2 : ContinuousOn (fun x => deriv Gamma x) (Ioi 0) := hc1.congr hreal
  have hG : ContinuousOn Gamma (Ioi 0) := differentiableOn_Gamma_Ioi.continuousOn
  exact hc2.div hG fun x hx => (Gamma_pos_of_pos hx).ne'

/-- `ψ(y + ½) - ψ(y) → 0` as `y → ∞`. -/
theorem tendsto_psi_halfShift : Tendsto (fun y => psi (y + 1 / 2) - psi y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    have := psi_monotoneOn (mem_Ioi.mpr hy) (mem_Ioi.mpr (by linarith : 0 < y + 1 / 2))
      (by linarith)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with y hy
    have h1 := psi_monotoneOn (mem_Ioi.mpr (by linarith : 0 < y + 1 / 2))
      (mem_Ioi.mpr (by linarith : 0 < y + 1)) (by linarith)
    rw [psi_add_one hy] at h1
    rw [inv_eq_one_div]
    linarith

/-- The `k`-th term `1/(b+k) - 1/(b+k+½)` of the half-shift series. -/
noncomputable def term (b : ℝ) (k : ℕ) : ℝ := 1 / (b + k) - 1 / (b + k + 1 / 2)

lemma term_eq {b : ℝ} (hb : 0 < b) (k : ℕ) : term b k = 1 / (2 * ((b + k) * (b + k + 1 / 2))) := by
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : b + k ≠ 0 := by linarith
  have h2 : b + k + 1 / 2 ≠ 0 := by linarith
  simp only [term]; field_simp; ring

lemma term_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < term b k := by
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [term_eq hb]; apply div_pos one_pos; positivity

lemma term_strictAnti {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (h : b₁ < b₂) (k : ℕ) :
    term b₂ k < term b₁ k := by
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [term_eq hb₁, term_eq (hb₁.trans h)]
  apply one_div_lt_one_div_of_lt (by positivity)
  have h1 : 0 < b₁ + k := by linarith
  nlinarith

/-- **Series for the half shift.** For `b > 0`,
`Σ_{k<n} (1/(b+k) - 1/(b+k+½)) → ψ(b + ½) - ψ(b)`. -/
theorem tendsto_halfShift_sum {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, term b k) atTop
      (𝓝 (psi (b + 1 / 2) - psi b)) := by
  have hb2 : 0 < b + 1 / 2 := by linarith
  have hS : ∀ n : ℕ, ∑ k ∈ Finset.range n, term b k =
      (psi (b + 1 / 2) - psi b) - (psi ((b + n) + 1 / 2) - psi (b + n)) := by
    intro n
    have h1 := psi_add_nat hb n
    have h2 := psi_add_nat hb2 n
    have e : b + n + 1 / 2 = b + 1 / 2 + n := by ring
    rw [e, h2, h1]
    simp only [term, Finset.sum_sub_distrib]
    have : ∑ k ∈ Finset.range n, 1 / (b + 1 / 2 + k) = ∑ k ∈ Finset.range n, 1 / (b + k + 1 / 2) :=
      Finset.sum_congr rfl fun k _ => by ring_nf
    rw [this]; ring
  have htail : Tendsto (fun n : ℕ => psi ((b + n) + 1 / 2) - psi (b + n)) atTop (𝓝 0) :=
    tendsto_psi_halfShift.comp (tendsto_atTop_add_const_left _ b tendsto_natCast_atTop_atTop)
  have := (tendsto_const_nhds (x := psi (b + 1 / 2) - psi b)).sub htail
  rw [sub_zero] at this
  exact this.congr fun n => (hS n).symm

/-- The half shift `D(b) = ψ(b + ½) - ψ(b)`. -/
noncomputable def halfShift (b : ℝ) : ℝ := psi (b + 1 / 2) - psi b

lemma sum_ge_term0 {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    term b 0 ≤ ∑ k ∈ Finset.range n, term b k := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => term b k)
    (s := Finset.range 1) (t := Finset.range n)
    (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega) (fun k _ _ => (term_pos hb k).le)
  simpa using h

/-- `ψ(b + ½) - ψ(b) ≥ 1/b - 1/(b + ½)`; in particular it is positive. -/
theorem halfShift_ge {b : ℝ} (hb : 0 < b) : 1 / b - 1 / (b + 1 / 2) ≤ halfShift b := by
  have h := tendsto_halfShift_sum hb
  have : term b 0 = 1 / b - 1 / (b + 1 / 2) := by simp [term]
  rw [← this]
  exact ge_of_tendsto h (eventually_atTop.mpr ⟨1, fun n hn => sum_ge_term0 hb hn⟩)

theorem halfShift_pos {b : ℝ} (hb : 0 < b) : 0 < halfShift b := by
  have := halfShift_ge hb
  have : 0 < 1 / b - 1 / (b + 1 / 2) := by
    have h := term_pos hb 0; simpa [term] using h
  linarith

/-- `b ↦ ψ(b + ½) - ψ(b)` is strictly decreasing on `(0, ∞)`. -/
theorem halfShift_strictAntiOn : StrictAntiOn halfShift (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ h
  have hb₁' : 0 < b₁ := hb₁
  have hb₂' : 0 < b₂ := hb₂
  have hlim := (tendsto_halfShift_sum hb₁').sub (tendsto_halfShift_sum hb₂')
  have hbound : ∀ n : ℕ, 1 ≤ n → term b₁ 0 - term b₂ 0 ≤
      ∑ k ∈ Finset.range n, term b₁ k - ∑ k ∈ Finset.range n, term b₂ k := by
    intro n hn
    rw [← Finset.sum_sub_distrib]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => term b₁ k - term b₂ k)
      (s := Finset.range 1) (t := Finset.range n)
      (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega)
      (fun k _ _ => (sub_pos.mpr (term_strictAnti hb₁' h k)).le)
    simpa using h1
  have := ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hbound⟩)
  have h0 := term_strictAnti hb₁' h 0
  simp only [halfShift]
  linarith

theorem halfShift_continuousOn : ContinuousOn halfShift (Ioi 0) := by
  have h1 : ContinuousOn (fun b => psi (b + 1 / 2)) (Ioi 0) :=
    psi_continuousOn.comp (continuousOn_id.add continuousOn_const)
      fun b hb => mem_Ioi.mpr (by have := mem_Ioi.mp hb; linarith)
  exact h1.sub psi_continuousOn

/-- `ψ(b + ½) - ψ(b) → ∞` as `b → 0⁺`. -/
theorem halfShift_tendsto_zero : Tendsto halfShift (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun b : ℝ => 1 / b + -2) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-2) (by
      exact (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop).congr
        fun x => (one_div x).symm)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb0 : 0 < b := hb
  have h2 := halfShift_ge hb0
  have h3 : 1 / (b + 1 / 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

end Nanofluid.Digamma
