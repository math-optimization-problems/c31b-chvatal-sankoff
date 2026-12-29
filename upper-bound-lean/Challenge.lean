module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Four-Letter Chvátal–Sankoff Constant (`C_31b`): Upper Bound Challenge

Defines the longest common subsequence length `lcsLen` of two words over a
four-letter alphabet `Fin 4`, the uniform expectation `expectedLcs4 n`, and the
Chvátal–Sankoff constant `c31b`, and states Fekete convergence together with
`c31b ≤ 20 / 29`.
-/

@[expose] public section

namespace Chvatal31b

/-- Length of the longest common subsequence of two lists. -/
def lcsLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys =>
      if a = b then lcsLen xs ys + 1
      else max (lcsLen xs (b :: ys)) (lcsLen (a :: xs) ys)

/-- Expected LCS length of two independent uniformly random strings of length `n` over `Fin 4`. -/
noncomputable def expectedLcs4 (n : ℕ) : ℝ :=
  (∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)) /
    ((Fintype.card (Fin n → Fin 4) : ℝ) * (Fintype.card (Fin n → Fin 4) : ℝ))

/-- The four-letter Chvátal–Sankoff constant `C_31b = sup_{n ≥ 1} E[L_n] / n = lim_{n → ∞} E[L_n] / n`. -/
noncomputable def c31b : ℝ :=
  sSup (Set.range (fun n : ℕ => expectedLcs4 (n + 1) / ((n + 1 : ℕ) : ℝ)))

/-- Fekete convergence to `c31b` and upper bound `c31b ≤ 20 / 29`. -/
theorem upper_bound :
    Filter.Tendsto (fun n : ℕ => expectedLcs4 n / (n : ℝ)) Filter.atTop (nhds c31b) ∧
    c31b ≤ (20 : ℝ) / 29 := by
  sorry

end Chvatal31b
