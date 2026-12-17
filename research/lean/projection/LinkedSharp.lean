import IndexedTree
import AllScales

/-!
# Two-sided bounds in the full range with no tree hypothesis
-/
namespace Robust
open Flagship.Projected Filter
noncomputable section

theorem all_scales (k : ℕ) (hk : 2 ≤ k) : Upper.Sharp k :=
  (Upper.Original.uniform_tree k hk).complete hk

theorem upper_partitions (k : ℕ) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ s : ℝ, 0 ≤ s → s ≤ c*n → Upper.Sparse k n s C :=
  (Upper.Original.uniform_tree k hk).sparse hk

end
end Robust
