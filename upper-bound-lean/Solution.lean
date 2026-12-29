module

public import Chvatal31b.Defs
import Chvatal31b.Covering


@[expose] public section

namespace Chvatal31b

theorem upper_bound :
    Filter.Tendsto (fun n : ℕ => expectedLcs4 n / (n : ℝ)) Filter.atTop (nhds c31b) ∧
    c31b ≤ (20 : ℝ) / 29 :=
  ⟨expectedLcs4_tendsto_c31b, bound_from_covering covering_ineq⟩

end Chvatal31b
