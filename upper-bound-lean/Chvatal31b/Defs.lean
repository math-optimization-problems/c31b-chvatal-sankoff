module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas


@[expose] public section

namespace Chvatal31b

def lcsLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys =>
      if a = b then lcsLen xs ys + 1
      else max (lcsLen xs (b :: ys)) (lcsLen (a :: xs) ys)

noncomputable def expectedLcs4 (n : ℕ) : ℝ :=
  (∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)) /
    ((Fintype.card (Fin n → Fin 4) : ℝ) * (Fintype.card (Fin n → Fin 4) : ℝ))

noncomputable def c31b : ℝ :=
  sSup (Set.range (fun n : ℕ => expectedLcs4 (n + 1) / ((n + 1 : ℕ) : ℝ)))

end Chvatal31b
