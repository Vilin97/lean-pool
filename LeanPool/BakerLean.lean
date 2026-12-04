/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.General

/-!
# An effective lower bound for linear forms in two logarithms

Source: url:https://github.com/tox5tox5/BakerLean/tree/010113b797e172a6e18679400e650771dc77dd7b
Authors: tox5tox5
Status: verified
Main declarations: `BakerLean.Laurent.linearForm_lower_bound_effective`
Tags: transcendence, linear-forms-in-logarithms, interpolation-determinant
MSC: 11J86
-/

/-!
Laurent's interpolation-determinant method, carried out in full. Let `α₁, α₂` be nonzero
elements of a number field of degree `D`, not roots of unity, `λ₁, λ₂` logarithms of their
images at an infinite place, and `b₁, b₂ ∈ ℕ` with `Λ = b₂ λ₂ - b₁ λ₁ ≠ 0`. If
`aᵢ ≥ max (log H(αᵢ), |λᵢ| + 1)`, `E ≥ 0` and `M bᵢ ≤ e^E` with `M = 451 (4 + DE) a₁ a₂`,
then `|Λ| ≥ exp (-(1015 (4 + DE)² a₁ a₂ + 2 M (a₁ + a₂) + D + 1))`.

Every constant is explicit but not optimised; it is far weaker than
Laurent–Mignotte–Nesterenko's.
-/
