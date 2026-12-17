import UpperBook

/-!
# Two uniform two-sided results for the entire sparsification range
-/
namespace Robust.Upper
open Finset Filter Scale Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ C : ℝ}

open Typical

def Bounds (k n : ℕ) (s b B d D : ℝ) :=
  1 ≤ level n s ∧
  Hard n k s b ∧ Library k n s B ∧
  (∃ H : Graph n k, Cube.Occurs H ∧ Budget.Necessary H s d) ∧ Compiles k n s D

def Sharp (k : ℕ) :=
  ∃ c b B d D : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ 0 < B ∧ 0 < d ∧ 0 < D ∧
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ c*n → Bounds k n s b B d D

theorem Tree.complete (ht : Tree k) (hk : 2 ≤ k) : Sharp k := by
  obtain ⟨c,b,hc,hc',hb,_,h⟩ := global_lower hk
  obtain ⟨a,d,ha,_,hd,h₁⟩ := Robust.Budget.fixed_lower hk
  obtain ⟨u,C,hu,_,hC,h₂⟩ := ht.sparse hk
  refine ⟨min c (min a u),b,dictConstant k C,d,overheadBound k C,
    lt_min hc (lt_min ha hu),(min_le_left _ _).trans hc',hb,dict_pos _ hC,hd,
    overhead_pos _ hC,?_⟩
  filter_upwards [h,h₁,eventually_gt_atTop 0] with n hn hn' hp
  intro s hs he
  have ha' := fun {z : ℝ} (hz : min c (min a u) ≤ z) =>
    he.trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg n))
  obtain ⟨hx,_,hh⟩ := hn s (ha' (min_le_left _ _))
  have ht₁ := hn' s (ha' ((min_le_right _ _).trans (min_le_left _ _)))
  have ht₂ := h₂ n hp s hs (ha' ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨hx,hh,ht₂.library hp hk hx hC,ht₁.2,ht₂.compiles hp hk hx⟩

end
end Robust.Upper
