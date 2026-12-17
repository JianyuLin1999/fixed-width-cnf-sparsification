import BudgetChoice

/-!
# The finite projection theorem at every auxiliary budget

For P = n x^(k-1), D = 1 + log(n/x), R = log(1 + min(a,n^k)/n),
the size is O_k((P + |F|) D / (D + R)). The conclusion is semantic
on all original assignments and ensures unique witnesses for k ≥ 3.
-/
namespace Flagship.Grouping
open Projected
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {F : CNF X} {n k a p : ℕ} {x : ℝ}

theorem paid (hw : Width F k) (hk : 2 ≤ k)
    (hx : 1 ≤ x) (hxn : x ≤ Fintype.card X) (a : ℕ) :
    ∃ m, Realizes F k a m ∧
      ((max 1 (length (Fintype.card X) k a x):ℕ):ℝ)*m ≤ bill (Fintype.card X) F.card k x := by
  by_cases hp : 0 < length (Fintype.card X) k a x
  · rw [max_eq_right hp]
    have hs := length_le hk hx hxn a
    exact compress_at hw hk hx hxn hp (fits_x hk Fintype.card_pos hx hxn hp hs)
      (fits_aux hk Fintype.card_pos hx hxn hp hs)
  refine ⟨F.card,unchanged hw a,?_⟩
  rw [max_eq_left (by omega : length (Fintype.card X) k a x ≤ 1),Nat.cast_one,one_mul]
  exact bill_ge hx _ _ _

def constant (k : ℕ) : ℝ := 1+8*(k:ℝ)^2

theorem all_budgets (hw : Width F k) (hk : 2 ≤ k)
    (hx : 1 ≤ x) (hxn : x ≤ Fintype.card X) (a : ℕ) :
    ∃ m, Realizes F k a m ∧
      (m:ℝ)*(depth (Fintype.card X) x + extra (Fintype.card X) k a) ≤
        constant k * depth (Fintype.card X) x * bill (Fintype.card X) F.card k x := by
  obtain ⟨m,hm,hs⟩ := paid hw hk hx hxn a
  refine ⟨m,hm,?_⟩
  rw [mul_comm (m:ℝ)]
  refine (mul_le_mul_of_nonneg_right (length_ge hk hx hxn a)
    (Nat.cast_nonneg (α:=ℝ) m)).trans ?_
  rw [mul_assoc _ (_:ℝ) (m:ℝ)]
  have hd := zero_lt_one.trans_le (depth_ge hx hxn)
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem piece_size {C : ℝ} (hw : Width F k) (hk : 2 ≤ k)
    (hx : 1 ≤ x) (hxn : x ≤ Fintype.card X)
    (hm : (F.card:ℝ) ≤ C*cost (Fintype.card X) k x) (a : ℕ) :
    ∃ m, Realizes F k a m ∧
      (m:ℝ)*(depth (Fintype.card X) x + extra (Fintype.card X) k a) ≤
        constant k*(C+overhead k)*cost (Fintype.card X) k x*depth (Fintype.card X) x := by
  obtain ⟨m,hs,hb⟩ := all_budgets hw hk hx hxn a
  refine ⟨m,hs,hb.trans ?_⟩
  have hd := zero_lt_one.trans_le (depth_ge hx hxn)
  have hc : 0 ≤ constant k := by unfold constant; positivity
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hc hd.le)]

end
end Flagship.Grouping
