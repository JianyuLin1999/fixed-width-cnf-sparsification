import BlockCount
import LibrarySizes

/-!
# A uniform reduction from the full range of union sizes to the physical block parameters
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

structure Placement (k n t w : ℕ) (s α C : ℝ) : Prop where
  names : (k+2)*t*widthUnit k w + k ≤ n
  count : (n:ℝ)/level n s ≤ t
  reach : (n:ℝ) ≤ C*t*h k w
  height : Scale.level n s ≤ C*h k w
  budget : s+1+Real.log n ≤ α*(t*w)

theorem geometry (k W : ℕ) (ht : 1 ≤ T) (hα : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Y : ℝ, 1 ≤ Y ∧ ∀ (n : ℕ) (s : ℝ),
      2*k ≤ n → 1 ≤ ratio n s → Y ≤ level n s →
      ∃ (t w : ℕ), T ≤ t ∧ W ≤ w ∧ Placement k n t w s α C := by
  let b := reserve k
  let z := coeff k
  let a := max (max 1 (2*b*T)) (4*b*z/α)
  have ha : 1 ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have ha' : 2*b*T ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have ha'' : 4*b*z ≤ α*a := by
    rw [mul_comm α]
    exact (div_le_iff₀ hα).mp (le_max_right _ _)
  let C := max (max 1 (2*b)) (a*jump k)
  have h₀ : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : 2*b ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨Y,hy,hY⟩ := enough k W ha
  refine ⟨C,h₀,Y,hy,?_⟩
  intro n s hn hr hx
  obtain ⟨w,hw,ha₁,ha₂,hlog⟩ := hY _ hx
  obtain ⟨t,hT,hq,hl,hu⟩ := count (reserve_pos k) (positive k w) ht (level_le n s) ha' ha₁
  refine ⟨t,w,hT,hw,named hn hu,hq,?_,?_,budget (reserve_pos k) (positive k w)
    (both hr) (hy.trans hx) hα hlog hl ha₁ ha''⟩
  · exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (Nat.cast_nonneg t)) (positive k w).le)
  exact ha₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (positive k w).le)

theorem scaled {a b d : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hn : (n:ℝ) ≤ a*b*d) (hx' : x ≤ a*d) :
    cost n k x ≤ a^k*(b*d^k) := by
  refine le_trans (mul_le_mul hn (pow_le_pow_left₀ hx hx' (k-1)) (by positivity) (by positivity)) ?_
  rw [mul_pow]
  conv => rhs; rw [← Nat.sub_add_cancel hk,pow_succ,pow_succ]
  exact le_of_eq (by ring)

theorem Placement.cost_le (h₀ : Placement k n t w s α C) (hk : 1 ≤ k)
    (hc : 1 ≤ C) (hx : 1 ≤ level n s) :
    cost n k (level n s) ≤ C^k*(t*h k w^k) :=
  scaled hk (zero_le_one.trans hc) (Nat.cast_nonneg _) (positive _ _).le
    (zero_le_one.trans hx) h₀.reach h₀.height

theorem Placement.depth_le (h₀ : Placement k n t w s α C) (hx : 1 ≤ level n s)
    (ht : 1 ≤ Real.log t) : depth n (level n s) ≤ 2*Real.log t := by
  have hp := zero_lt_one.trans_le hx
  have hn := hp.trans_le (level_le n s)
  have hh := Real.log_le_log (div_pos hn hp) h₀.count
  unfold depth
  linarith only [hh,ht]

end
end Robust.Scale
