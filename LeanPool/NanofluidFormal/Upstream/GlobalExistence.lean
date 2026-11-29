/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Order.Compact

/-!
# Global existence for ODEs with vector fields that are Lipschitz uniformly in time

The Picard–Lindelöf theorem (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`) gives
solutions on a time interval whose length depends on a bound for the vector field on a ball around
the initial point. If a time-dependent vector field `v : ℝ → E → E` is `K`-Lipschitz in the state
variable for all `t ∈ [a, b]` and continuous in `t`, then `‖v t x‖ ≤ K ‖x‖ + B`, and the
existence time `1 / (2K + 1)` does not depend on the initial point. Concatenating local solutions
therefore yields solutions on the whole of `[a, b]`; uniqueness glues these into solutions on
`[a, ∞)`.

## Main results

* `ODE.exists_isIntegralCurveOn_Icc_of_lipschitzWith`: if `v t` is `K`-Lipschitz for all
  `t ∈ [a, b]` and `t ↦ v t x` is continuous on `[a, b]`, every initial value at `a` has an
  integral curve on `[a, b]`.
* `ODE.exists_isIntegralCurveOn_Ici_of_lipschitzWith`: the same on `[a, ∞)`, assuming a Lipschitz
  constant on every `[a, T]`.
* `ODE.exists_isIntegralCurveOn_Ici_linear`: the linear system `x' = A t x + b t` with `A, b`
  continuous on `[a, ∞)` has a solution on `[a, ∞)` for every initial value.

## Implementation notes

The vector field is time-dependent and need not be bounded. For autonomous globally Lipschitz
vector fields a global flow is constructed in `Mathlib/Analysis/ODE/LipschitzFlow.lean`
(PR #44680); the results here cover time-dependent fields, in particular linear systems with
variable coefficients, which are not autonomous.

## Tags

differential equation, initial value problem, global existence, Picard-Lindelöf, linear ODE
-/

@[expose] public section

open Metric Set
open scoped NNReal Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One Picard–Lindelöf step of a length `h` that does not depend on the initial point. -/
private lemma exists_step {f : ℝ → E → E} {s h : ℝ} {K : ℝ≥0} {B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hstep : (2 * K + 1) * h ≤ 1)
    (hlip : ∀ t ∈ Icc s (s + h), LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (f · x) (Icc s (s + h)))
    (hgr : ∀ t ∈ Icc s (s + h), ∀ x, ‖f t x‖ ≤ K * ‖x‖ + B) (x₀ : E) :
    ∃ α : ℝ → E, α s = x₀ ∧
      ∀ t ∈ Icc s (s + h), HasDerivWithinAt α (f t (α t)) (Icc s (s + h)) t := by
  set a : ℝ≥0 := ⟨‖x₀‖ + B + 1, by positivity⟩ with ha
  set L : ℝ≥0 := ⟨(2 * K + 1) * (‖x₀‖ + B + 1), by positivity⟩ with hL
  have hs : s ∈ Icc s (s + h) := ⟨le_rfl, by linarith⟩
  have hf : IsPicardLindelof f (⟨s, hs⟩ : Icc s (s + h)) x₀ a 0 L K := by
    refine ⟨fun t ht => (hlip t ht).lipschitzOnWith, fun x _ => hcont x, ?_, ?_⟩
    · intro t ht x hx
      have hx' : ‖x‖ ≤ ‖x₀‖ + (‖x₀‖ + B + 1) := by
        have h1 : ‖x - x₀‖ ≤ ‖x₀‖ + B + 1 := by
          have := mem_closedBall.mp hx
          rw [dist_eq_norm] at this
          exact this
        linarith [norm_le_insert' x x₀]
      have hK : (0 : ℝ) ≤ K := K.2
      calc ‖f t x‖ ≤ K * ‖x‖ + B := hgr t ht x
        _ ≤ K * (‖x₀‖ + (‖x₀‖ + B + 1)) + B := by gcongr
        _ ≤ (2 * K + 1) * (‖x₀‖ + B + 1) := by nlinarith [norm_nonneg x₀]
    · simp only [hL, ha, NNReal.coe_zero, sub_zero]
      have hmax : max (s + h - s) (s - s) = h := by simp [hh]
      rw [hmax]
      change (2 * (K : ℝ) + 1) * (‖x₀‖ + B + 1) * h ≤ ‖x₀‖ + B + 1
      have : (0 : ℝ) ≤ ‖x₀‖ + B + 1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hstep this]
  obtain ⟨α, hα0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

omit [CompleteSpace E] in
/-- Gluing two solutions at a common point. -/
private lemma glue {f : ℝ → E → E} {a c c' : ℝ} (hac : a ≤ c) (hcc : c ≤ c') {α β : ℝ → E}
    (hα : ∀ t ∈ Icc a c, HasDerivWithinAt α (f t (α t)) (Icc a c) t)
    (hβ : ∀ t ∈ Icc c c', HasDerivWithinAt β (f t (β t)) (Icc c c') t) (hαβ : β c = α c) :
    ∀ t ∈ Icc a c', HasDerivWithinAt (fun t => if t ≤ c then α t else β t)
      (f t (if t ≤ c then α t else β t)) (Icc a c') t := by
  set γ : ℝ → E := fun t => if t ≤ c then α t else β t with hγ
  have hγα : EqOn γ α (Icc a c) := fun t ht => by simp [hγ, ht.2]
  have hγβ : EqOn γ β (Icc c c') := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hγ, hαβ]
    · simp [hγ, not_le.mpr h]
  intro t ht
  rcases lt_trichotomy t c with h | h | h
  · have h1 : HasDerivWithinAt γ (f t (γ t)) (Icc a c) t := by
      rw [hγα ⟨ht.1, h.le⟩]
      exact (hα t ⟨ht.1, h.le⟩).congr hγα (hγα ⟨ht.1, h.le⟩)
    refine h1.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, h, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
  · subst h
    have h1 : HasDerivWithinAt γ (f t (γ t)) (Icc a t) t := by
      rw [hγα ⟨hac, le_rfl⟩]
      exact (hα t ⟨hac, le_rfl⟩).congr hγα (hγα ⟨hac, le_rfl⟩)
    have h2 : HasDerivWithinAt γ (f t (γ t)) (Icc t c') t := by
      rw [hγα ⟨hac, le_rfl⟩, ← hαβ]
      exact (hβ t ⟨le_rfl, hcc⟩).congr hγβ (hγβ ⟨le_rfl, hcc⟩)
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hac hcc] at this
  · have h2 : HasDerivWithinAt γ (f t (γ t)) (Icc c c') t := by
      rw [hγβ ⟨h.le, ht.2⟩]
      exact (hβ t ⟨h.le, ht.2⟩).congr hγβ (hγβ ⟨h.le, ht.2⟩)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, h, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩

/-- **Global existence on a compact interval.** If `f t` is `K`-Lipschitz for every
`t ∈ [a, b]` and `t ↦ f t x` is continuous on `[a, b]` for every `x`, then for every initial value
there is a solution of `x' = f(t, x)` on the whole interval `[a, b]`. -/
theorem exists_isIntegralCurveOn_Icc_of_lipschitzWith {f : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (f · x) (Icc a b)) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ IsIntegralCurveOn α f (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 0)
  set B := max C 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  have hgr : ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ K * ‖x‖ + B := fun t ht x => by
    have h1 := (hlip t ht).dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 := norm_le_insert' (f t x) (f t 0)
    have h3 := (hC t ht).trans (le_max_left C 0)
    linarith
  set h : ℝ := 1 / (2 * K + 1) with hhdef
  have hpos : (0 : ℝ) < 2 * K + 1 := by positivity
  have hh : 0 < h := by positivity
  have hstep : (2 * K + 1) * h ≤ 1 := by rw [hhdef, mul_one_div_cancel hpos.ne']
  -- induction on the number of steps
  have key : ∀ n : ℕ, ∀ x₀ : E, ∃ α : ℝ → E, α a = x₀ ∧
      ∀ t ∈ Icc a (min b (a + n * h)),
        HasDerivWithinAt α (f t (α t)) (Icc a (min b (a + n * h))) t := by
    intro n
    induction n with
    | zero =>
      intro x₀
      obtain ⟨α, hα0, hα⟩ := exists_step (s := a) (h := 0) (f := f) le_rfl hB (by simp)
        (fun t ht => hlip t ⟨ht.1, by linarith [ht.2]⟩)
        (fun x => (hcont x).mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
        (fun t ht => hgr t ⟨ht.1, by linarith [ht.2]⟩) x₀
      refine ⟨α, hα0, ?_⟩
      have e : min b (a + ((0 : ℕ) : ℝ) * h) = a + 0 := by simp [hab]
      rw [e]
      exact hα
    | succ n ih =>
      intro x₀
      obtain ⟨α, hα0, hα⟩ := ih x₀
      set c := min b (a + n * h) with hc
      have hac : a ≤ c := le_min hab (by have : (0 : ℝ) ≤ n * h := (by positivity); linarith)
      set c' := min b (a + (n + 1 : ℕ) * h) with hc'
      have hcc : c ≤ c' := min_le_min le_rfl (by push_cast; linarith [hh.le])
      have hcb : c' ≤ b := min_le_left _ _
      have hlen : c' - c ≤ h := by
        rcases le_total b (a + n * h) with h1 | h1
        · rw [hc, min_eq_left h1]; linarith [min_le_left b (a + (n + 1 : ℕ) * h)]
        · rw [hc, min_eq_right h1]
          have h2 : c' ≤ a + (n + 1 : ℕ) * h := min_le_right _ _
          push_cast at h2; linarith
      set d := c' - c with hd
      have hd0 : 0 ≤ d := by linarith
      have hcd : c + d = c' := by rw [hd]; ring
      have hsub : Icc c (c + d) ⊆ Icc a b := fun t ht => ⟨hac.trans ht.1, by linarith [ht.2]⟩
      obtain ⟨β, hβ0, hβ⟩ := exists_step (s := c) (h := d) (f := f) hd0 hB
        (by nlinarith [hstep]) (fun t ht => hlip t (hsub ht))
        (fun x => (hcont x).mono hsub) (fun t ht => hgr t (hsub ht)) (α c)
      rw [hcd] at hβ
      refine ⟨fun t => if t ≤ c then α t else β t, by simp [hac, hα0], ?_⟩
      exact glue hac hcc hα hβ hβ0
  -- enough steps reach `b`
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / h)
  obtain ⟨α, hα0, hα⟩ := key n x₀
  have e : min b (a + n * h) = b := by
    apply min_eq_left
    rw [div_le_iff₀ hh] at hn
    linarith
  rw [e] at hα
  exact ⟨α, hα0, hα⟩

/-- **Global existence on a half-line.** If for every `T` the field `f t` is uniformly Lipschitz
for `t ∈ [a, T]`, and `t ↦ f t x` is continuous on `[a, ∞)`, then for every initial value there
is a solution of `x' = f(t, x)` on `[a, ∞)`. -/
theorem exists_isIntegralCurveOn_Ici_of_lipschitzWith {f : ℝ → E → E} {a : ℝ}
    (hlip : ∀ T, ∃ K : ℝ≥0, ∀ t ∈ Icc a T, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (f · x) (Ici a)) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ IsIntegralCurveOn α f (Ici a) := by
  have hsol : ∀ n : ℕ, ∃ α : ℝ → E, α a = x₀ ∧
      ∀ t ∈ Icc a (a + n), HasDerivWithinAt α (f t (α t)) (Icc a (a + n)) t := fun n => by
    obtain ⟨K, hK⟩ := hlip (a + n)
    exact exists_isIntegralCurveOn_Icc_of_lipschitzWith
      (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hK
      (fun x => (hcont x).mono Icc_subset_Ici_self) x₀
  choose α hα0 hα using hsol
  -- uniqueness: the solutions agree on their common interval
  have huniq : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc a (a + n)) := by
    intro n m hnm
    obtain ⟨K, hK⟩ := hlip (a + n)
    have hsub : Icc a (a + n) ⊆ Icc a (a + m) := Icc_subset_Icc le_rfl (by
      have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm; linarith)
    have hnhds : ∀ t ∈ Ico a (a + n), Icc a (a + n) ∈ 𝓝[Ici t] t := fun t ht =>
      mem_nhdsWithin.mpr ⟨Iio (a + n), isOpen_Iio, ht.2,
        fun y hy => ⟨ht.1.trans hy.2, le_of_lt hy.1⟩⟩
    refine ODE_solution_unique_of_mem_Icc_right (v := f) (s := fun _ => univ) (K := K)
      (fun t ht => (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
      (fun t ht => (hα n t ht).continuousWithinAt)
      (fun t ht => ((hα n t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht)))
      (fun _ _ => mem_univ _)
      (fun t ht => ((hα m t (hsub ht)).mono hsub).continuousWithinAt)
      (fun t ht => (((hα m t (hsub (Ico_subset_Icc_self ht))).mono hsub).mono_of_mem_nhdsWithin
        (hnhds t ht)))
      (fun _ _ => mem_univ _) (by rw [hα0, hα0])
  set γ : ℝ → E := fun t => α ⌈t - a⌉₊ t with hγ
  have hγeq : ∀ m : ℕ, EqOn γ (α m) (Icc a (a + m)) := by
    intro m t ht
    have hN : ⌈t - a⌉₊ ≤ m := Nat.ceil_le.mpr (by linarith [ht.2])
    have hmem : t ∈ Icc a (a + ⌈t - a⌉₊) := ⟨ht.1, by linarith [Nat.le_ceil (t - a)]⟩
    exact huniq _ m hN hmem
  refine ⟨γ, by simp [hγ, hα0], fun t ht => ?_⟩
  set m : ℕ := ⌈t - a⌉₊ + 1
  have htm : t < a + m := by
    have := Nat.le_ceil (t - a)
    simp only [m]; push_cast; linarith
  have hmem : t ∈ Icc a (a + m) := ⟨ht, htm.le⟩
  have h1 := (hα m t hmem).congr (hγeq m) (hγeq m hmem)
  rw [← hγeq m hmem] at h1
  exact h1.mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (a + m), isOpen_Iio, htm, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩)

/-- **Linear systems with continuous coefficients.** If `A : ℝ → E →L[ℝ] E` and `b : ℝ → E` are
continuous on `[a, ∞)`, then for every `x₀` there is a solution of `x' = A t x + b t` on `[a, ∞)`
with `x a = x₀`. -/
theorem exists_isIntegralCurveOn_Ici_linear {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {a : ℝ}
    (hA : ContinuousOn A (Ici a)) (hb : ContinuousOn b (Ici a)) (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧ IsIntegralCurveOn γ (fun t x => A t x + b t) (Ici a) := by
  refine exists_isIntegralCurveOn_Ici_of_lipschitzWith (f := fun t x => A t x + b t) (fun T => ?_)
    (fun x => (hA.clm_apply continuousOn_const).add hb) x₀
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := T)).exists_bound_of_continuousOn
    (hA.mono Icc_subset_Ici_self)
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
  exact ((A t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left _ _)) (norm_nonneg _))

end ODE
