/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The zero lemma of Laurent–Mignotte–Nesterenko

Following M. Laurent, M. Mignotte, Yu. Nesterenko, *Formes linéaires en deux logarithmes et
déterminants d'interpolation*, J. Number Theory 55 (1995), §3.

* `Laurent.exists_det_pow_ne_zero` (Lemme 1): for exponents `K₁ < ⋯ < K_n < L` and a set `𝓔` with at
least
  `L` points of a field, some `a₁, …, a_n ∈ 𝓔` give `det (a_j ^ K_i) ≠ 0`.
* `Laurent.zero_lemma` (Proposition 1, Nesterenko's zero lemma).
* `Laurent.rows_independent` (Lemme 5): the rows of Laurent's matrix
  `(binom(r b₂ + s b₁, k) α₁^{ℓ r} α₂^{ℓ s})` are linearly independent.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace BakerLean.Laurent

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- **Lemme 1** of LMN 1995 (generalised Vandermonde). -/
theorem exists_det_pow_ne_zero (E : Finset F) {L : ℕ} (hE : L ≤ E.card) :
    ∀ (n : ℕ) (K : Fin n → ℕ), StrictMono K → (∀ i, K i < L) →
      ∃ a : Fin n → F, (∀ j, a j ∈ E) ∧ det (of fun i j => a j ^ K i) ≠ 0 := by
  classical
  intro n
  induction n with
  | zero => intro K _ _; exact ⟨Fin.elim0, fun j => j.elim0, by simp⟩
  | succ n ih =>
    intro K hK hKL
    obtain ⟨a', ha'E, ha'⟩ := ih (fun i => K i.castSucc) (hK.comp Fin.strictMono_castSucc)
      (fun i => hKL _)
    -- cofactors along the last column
    set c : Fin (n + 1) → F := fun i => (-1) ^ (i + Fin.last n : ℕ) *
      det (of fun (r : Fin n) (s : Fin n) => a' s ^ K (i.succAbove r))
    set p : F[X] := ∑ i, C (c i) * X ^ K i
    have hdet : ∀ z : F, det (of fun i j => (Fin.snoc a' z : Fin (n + 1) → F) j ^ K i) =
        p.eval z := by
      intro z
      rw [det_succ_column _ (Fin.last n)]
      simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c]
      refine sum_congr rfl fun i _ => ?_
      simp only [of_apply, Fin.snoc_last, Fin.succAbove_last]
      have : (of fun i j => (Fin.snoc a' z : Fin (n + 1) → F) j ^ K i).submatrix i.succAbove
          Fin.castSucc = of fun r s => a' s ^ K (i.succAbove r) := by
        ext r s; simp
      rw [this]; ring_nf
    have hcoeff : p.coeff (K (Fin.last n)) = c (Fin.last n) := by
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [sum_eq_single (Fin.last n)]
      · simp
      · intro i _ hi; rw [ite_eq_right (fun h => hi (hK.injective h.symm))]
      · simp
    have hc : c (Fin.last n) ≠ 0 := by
      simp only [c, Fin.succAbove_last]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ha'
    have hp : p ≠ 0 := fun h => hc (by rw [← hcoeff, h, coeff_zero])
    have hdeg : p.natDegree < L := by
      refine lt_of_le_of_lt ?_ (hKL (Fin.last n))
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (hK.monotone (Fin.le_last i))
    -- some point of `E` is not a root
    obtain ⟨z, hzE, hz⟩ : ∃ z ∈ E, p.eval z ≠ 0 := by
      by_contra! h
      have hsub : E ⊆ p.roots.toFinset := fun z hz => by
        simpa [Multiset.mem_toFinset, mem_roots hp] using h z hz
      have := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))
      omega
    refine ⟨Fin.snoc a' z, fun j => ?_, by rw [hdet]; exact hz⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hzE
    · simpa using ha'E j

omit [DecidableEq F] in
lemma coeff_mul_of_natDegree_le' {p q : F[X]} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    rcases lt_trichotomy i m with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < j by omega), mul_zero]
    · exact absurd (Prod.ext h (by simp at hij ⊢; omega)) hne
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), zero_mul]
  · intro h; simp at h

omit [DecidableEq F] in
/-- Top coefficient of a product, with prescribed degree bounds. -/
lemma coeff_prod_sum_of_natDegree_le {ι : Type*} (s : Finset ι) (g : ι → F[X]) (d : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).natDegree ≤ d i) :
    (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, g i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (g i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hg i (mem_insert_of_mem hi)
    have ha := hg a (mem_insert_self a s)
    rw [prod_insert has, sum_insert has, prod_insert has]
    exact ⟨natDegree_mul_le.trans (add_le_add ha h1), by rw [coeff_mul_of_natDegree_le' ha h1, h2]⟩

omit [DecidableEq F] in
/-- Degree and top coefficient of a determinant of polynomials with row-wise degree bounds. -/
lemma det_natDegree_coeff {n : ℕ} (e : Matrix (Fin n) (Fin n) F[X]) (m : Fin n → ℕ)
    (he : ∀ i j, (e i j).natDegree ≤ m i) :
    (det e).natDegree ≤ ∑ i, m i ∧
      (det e).coeff (∑ i, m i) = det (of fun i j => (e i j).coeff (m i)) := by
  have hσ : ∀ σ : Equiv.Perm (Fin n), ∑ i, m (σ i) = ∑ i, m i := fun σ =>
    Equiv.sum_comp σ m
  have hterm := fun σ : Equiv.Perm (Fin n) =>
    coeff_prod_sum_of_natDegree_le univ (fun i => e (σ i) i) (fun i => m (σ i))
      fun i _ => he _ _
  rw [det_apply, det_apply]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine natDegree_mul_le.trans ?_
    rw [← hσ σ]
    have : ((Equiv.Perm.sign σ : ℤ) : F[X]).natDegree = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [this, zero_add]; exact (hterm σ).1
  · rw [finsetSum_coeff]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← hσ σ]
    have : ((Equiv.Perm.sign σ : ℤ) : F[X]) = C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
    rw [this, coeff_C_mul, (hterm σ).2]
    simp

/-- **Proposition 1** of LMN 1995 (Nesterenko's zero lemma). Let `P(X, Y) = ∑_{ℓ < L} q_ℓ(X) Y^ℓ` be
  a
nonzero polynomial with `deg q_ℓ ≤ K - 1`. If `#{α₁^r α₂^s : r < R₁, s < S₁} ≥ L` and
`#{r + s β : r < R₂, s < S₂} > (K - 1) L`, then `P(r + s β, α₁^r α₂^s) ≠ 0` for some
`r < R₁ + R₂ - 1`,
`s < S₁ + S₂ - 1`. -/
theorem zero_lemma (K L R₁ R₂ S₁ S₂ : ℕ) (β α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β).card)
    (q : ℕ → F[X]) (hqK : ∀ ℓ, (q ℓ).natDegree ≤ K - 1) (hqL : ∀ ℓ, L ≤ ℓ → q ℓ = 0)
    (hq : ∃ ℓ, q ℓ ≠ 0) :
    ∃ r < R₁ + R₂ - 1, ∃ s < S₁ + S₂ - 1,
      ∑ ℓ ∈ range L, (q ℓ).eval ((r : F) + s * β) * (α₁ ^ r * α₂ ^ s) ^ ℓ ≠ 0 := by
  by_contra! hzero
  -- the support `K₁ < ⋯ < K_n` of `P` in `Y`
  set T : Finset ℕ := (range L).filter fun ℓ => q ℓ ≠ 0
  set n := T.card
  set Kf : Fin n → ℕ := fun i => T.orderEmbOfFin rfl i
  have hKmono : StrictMono Kf := (T.orderEmbOfFin rfl).strictMono
  have hKmem : ∀ i, Kf i ∈ T := fun i => T.orderEmbOfFin_mem rfl i
  have hKL : ∀ i, Kf i < L := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hKmem i)).1
  have hKq : ∀ i, q (Kf i) ≠ 0 := fun i => (Finset.mem_filter.mp (hKmem i)).2
  have hnL : n ≤ L := by
    simpa using card_le_card (filter_subset (fun ℓ => q ℓ ≠ 0) (range L))
  -- `P` as a sum over the support
  have hP : ∀ x y : F, ∑ ℓ ∈ range L, (q ℓ).eval x * y ^ ℓ = ∑ i, (q (Kf i)).eval x * y ^ Kf i := by
    intro x y
    rw [← sum_filter_of_ne (p := fun ℓ => q ℓ ≠ 0) (fun ℓ _ h hq0 => h (by simp [hq0]))]
    change ∑ ℓ ∈ T, _ = _
    rw [← T.map_orderEmbOfFin_univ rfl, sum_map]
    rfl
  -- Lemme 1 on the set of values `α₁^r α₂^s`
  set E := (range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2
  obtain ⟨a, haE, hB⟩ := exists_det_pow_ne_zero E h1 n Kf hKmono hKL
  choose pr hpr hpra using fun j => mem_image.mp (haE j)
  set x : Fin n → F := fun j => ((pr j).1 : F) + (pr j).2 * β
  -- the polynomial determinant `Δ(X)`
  set e : Matrix (Fin n) (Fin n) F[X] :=
    of fun i j => C (a j ^ Kf i) * taylor (x j) (q (Kf i))
  set m : Fin n → ℕ := fun i => (q (Kf i)).natDegree
  have he : ∀ i j, (e i j).natDegree ≤ m i := fun i j => by
    simp only [e, of_apply, m]
    exact natDegree_C_mul_le _ _ |>.trans (natDegree_taylor _ _).le
  obtain ⟨hdeg, hcoeff⟩ := det_natDegree_coeff e m he
  have hlead : det (of fun i j => (e i j).coeff (m i)) =
      (∏ i, (q (Kf i)).leadingCoeff) * det (of fun i j => a j ^ Kf i) := by
    have : (of fun i j => (e i j).coeff (m i)) =
        of fun i j => (q (Kf i)).leadingCoeff * a j ^ Kf i := by
      ext i j
      simp only [e, of_apply, m, coeff_C_mul, coeff_taylor_natDegree, leadingCoeff]
      ring_nf
    rw [this]
    have h := det_mul_column (fun i => (q (Kf i)).leadingCoeff) (of fun i j => a j ^ Kf i)
    simp only [of_apply] at h
    exact h
  have hΔ0 : det e ≠ 0 := by
    intro h
    rw [h, coeff_zero, hlead] at hcoeff
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (hKq i)) hB
      hcoeff.symm
  -- `Δ` vanishes at every `r₀ + s₀ β`
  have hroot : ∀ r₀ < R₂, ∀ s₀ < S₂, (det e).eval ((r₀ : F) + s₀ * β) = 0 := by
    intro r₀ hr₀ s₀ hs₀
    rw [← coe_evalRingHom, RingHom.map_det]
    rw [← exists_vecMul_eq_zero_iff]
    refine ⟨fun i => (α₁ ^ r₀ * α₂ ^ s₀) ^ Kf i, ?_, ?_⟩
    · intro h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact absurd hq (by
          push Not; intro ℓ
          by_contra hℓ
          by_cases hℓL : ℓ < L
          · have : ℓ ∈ T := by simp [T, hℓL, hℓ]
            have : 0 < n := card_pos.mpr ⟨ℓ, this⟩
            omega
          · exact hℓ (hqL ℓ (not_lt.mp hℓL)))
      · have := congrFun h ⟨0, hn⟩
        simp only [Pi.zero_apply] at this
        exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hα₁) (pow_ne_zero _ hα₂)) this
    · funext j
      simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply, e, of_apply,
        coe_evalRingHom, eval_mul, eval_C, taylor_eval, Pi.zero_apply]
      have hj := hzero ((pr j).1 + r₀) (by
          have := (mem_product.mp (hpr j)).1; simp at this; omega)
        ((pr j).2 + s₀) (by have := (mem_product.mp (hpr j)).2; simp at this; omega)
      rw [hP] at hj
      rw [← hj]
      refine sum_congr rfl fun i _ => ?_
      rw [← hpra j]
      simp only [x]
      push_cast
      ring
  -- too many roots
  set Z := (range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β
  have hsub : Z ⊆ (det e).roots.toFinset := by
    intro z hz
    obtain ⟨⟨r₀, s₀⟩, hrs, rfl⟩ := mem_image.mp hz
    simp only [mem_product, mem_range] at hrs
    simp [Multiset.mem_toFinset, mem_roots hΔ0, IsRoot, hroot r₀ hrs.1 s₀ hrs.2]
  have hcard := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have hsum : ∑ i, m i ≤ (K - 1) * L := by
    calc ∑ i, m i ≤ ∑ _i : Fin n, (K - 1) := sum_le_sum fun i _ => hqK _
      _ = n * (K - 1) := by simp
      _ ≤ (K - 1) * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hnL
  omega

/-! ### Lemme 5: the rank of Laurent's matrix -/

/-- `X ↦ binom(b X, k)` as a polynomial. -/
noncomputable def binomPoly (b : F) (k : ℕ) : F[X] :=
  (descPochhammer F k).comp (C b * X) * C ((k.factorial : F)⁻¹)

omit [DecidableEq F] in
lemma natDegree_binomPoly_le (b : F) (k : ℕ) : (binomPoly b k).natDegree ≤ k := by
  unfold binomPoly
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero]
  refine natDegree_comp_le.trans ?_
  have : (C b * X).natDegree ≤ 1 := (natDegree_C_mul_le b X).trans natDegree_X_le
  calc (descPochhammer F k).natDegree * (C b * X).natDegree ≤ k * 1 := by
        gcongr; exact (descPochhammer_natDegree F k).le
    _ = k := mul_one k

omit [DecidableEq F] in
lemma coeff_binomPoly {b : F} (hb : b ≠ 0) (k : ℕ) :
    (binomPoly b k).coeff k = b ^ k * (k.factorial : F)⁻¹ := by
  unfold binomPoly
  rw [coeff_mul_C]
  congr 1
  have h1 : (C b * X).natDegree = 1 := natDegree_C_mul_X b hb
  have hdeg : ((descPochhammer F k).comp (C b * X)).natDegree = k := by
    rw [natDegree_comp, h1, descPochhammer_natDegree, mul_one]
  rw [show ((descPochhammer F k).comp (C b * X)).coeff k =
      ((descPochhammer F k).comp (C b * X)).leadingCoeff by rw [leadingCoeff, hdeg],
    leadingCoeff_comp (by rw [h1]; norm_num), (monic_descPochhammer F k).leadingCoeff, one_mul,
    descPochhammer_natDegree, leadingCoeff_C_mul_X]

omit [DecidableEq F] in
lemma eval_binomPoly [CharZero F] {b : F} (n k : ℕ) (x : F) (hx : b * x = n) :
    (binomPoly b k).eval x = (n.choose k : F) := by
  unfold binomPoly
  rw [eval_mul, eval_comp, eval_C, eval_mul, eval_C, eval_X, hx,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ this, one_mul]

/-- **Lemme 5** of LMN 1995: under the counting hypotheses, the rows of the `KL × RS` matrix
`(binom(r b₂ + s b₁, k) α₁^{ℓ r} α₂^{ℓ s})` are linearly independent. -/
theorem rows_independent [CharZero F] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).card)
    (c : ℕ → ℕ → F)
    (hc : ∀ r < R₁ + R₂ - 1, ∀ s < S₁ + S₂ - 1, ∑ ℓ ∈ range L, ∑ k ∈ range K,
      c k ℓ * ((r * b₂ + s * b₁).choose k : F) * (α₁ ^ r * α₂ ^ s) ^ ℓ = 0) :
    ∀ k < K, ∀ ℓ < L, c k ℓ = 0 := by
  by_contra! hne
  obtain ⟨k₀, hk₀, ℓ₀, hℓ₀, hc₀⟩ := hne
  have hb : (b₂ : F) ≠ 0 := by exact_mod_cast hb₂.ne'
  set β : F := b₁ / b₂
  set q : ℕ → F[X] := fun ℓ =>
    if ℓ < L then ∑ k ∈ range K, C (c k ℓ) * binomPoly (b₂ : F) k else 0
  have hqK : ∀ ℓ, (q ℓ).natDegree ≤ K - 1 := by
    intro ℓ
    simp only [q]
    split_ifs
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_binomPoly_le _ k).trans ?_)
      simp at hk; omega
    · simp
  have hqL : ∀ ℓ, L ≤ ℓ → q ℓ = 0 := fun ℓ h => by simp [q, not_lt.mpr h]
  have hq : ∃ ℓ, q ℓ ≠ 0 := by
    refine ⟨ℓ₀, fun h0 => ?_⟩
    set A := (range K).filter fun k => c k ℓ₀ ≠ 0
    have hA : A.Nonempty := ⟨k₀, by simp [A, hk₀, hc₀]⟩
    set km := A.max' hA
    have hkm : km ∈ A := A.max'_mem hA
    simp only [A, mem_filter, mem_range] at hkm
    have hcoeff := congrArg (fun p => p.coeff km) h0
    simp only [q, ite_eq_left hℓ₀, finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
    rw [sum_eq_single km] at hcoeff
    · rw [coeff_binomPoly hb] at hcoeff
      exact mul_ne_zero hkm.2 (mul_ne_zero (pow_ne_zero _ hb)
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) hcoeff
    · intro k hk hkne
      rcases lt_or_gt_of_ne hkne with h | h
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_binomPoly_le _ k).trans_lt h), mul_zero]
      · have : c k ℓ₀ = 0 := by
          by_contra hck
          have : k ≤ km := A.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using
              hk), hck⟩)
          omega
        rw [this, zero_mul]
    · intro h; simp at h; omega
  -- the counting hypothesis for `r + s β`
  have h2' : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β).card := by
    have : ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β) =
        (((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).image
          fun x : F => x / (b₂ : F)) := by
      rw [image_image]
      refine image_congr fun p _ => ?_
      simp only [Function.comp, β]
      push_cast
      field_simp
    rw [this, card_image_of_injective _ (fun x y h => (div_left_inj' hb).mp h)]
    exact h2
  obtain ⟨r, hr, s, hs, hP⟩ := zero_lemma K L R₁ R₂ S₁ S₂ β α₁ α₂ hα₁ hα₂ h1 h2' q hqK hqL hq
  apply hP
  rw [← hc r hr s hs]
  refine sum_congr rfl fun ℓ hℓ => ?_
  simp only [q, ite_eq_left (mem_range.mp hℓ), eval_finsetSum, eval_mul, eval_C, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_binomPoly (r * b₂ + s * b₁) k _ (by simp only [β]; push_cast; field_simp)]

end BakerLean.Laurent
