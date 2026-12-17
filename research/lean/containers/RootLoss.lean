import ChainFree

/-!
# A finite depth recursion for nested intersections
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

/-- Adding a compulsory point of intensity a above a family of loss b. -/
def jointLoss (a b : ℝ) := -Real.log (1 - chance a * chance b)

def sequence (a q : ℝ) : ℕ → ℝ
  | 0 => a/q
  | n+1 => jointLoss a (sequence a q n) / q

theorem chance_order : chance a ≤ chance b ↔ a ≤ b := by
  rw [chance,chance,sub_le_sub_iff_left,Real.exp_le_exp,neg_le_neg_iff]

theorem joint_ok (ha : 0 ≤ a) (b : ℝ) : 0 < 1 - chance a * chance b :=
  sub_pos.mpr ((mul_le_of_le_one_right (chance_nn ha) (chance_top b).le).trans_lt
    (chance_top _))

theorem joint_exact (ha : 0 ≤ a) (b : ℝ) :
    chance (jointLoss a b) = chance a * chance b := by
  rw [jointLoss,chance,neg_neg,Real.exp_log (joint_ok ha b),sub_sub_cancel]

theorem joint_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ jointLoss a b := by
  rw [←chance_order,joint_exact ha]
  simpa [show chance 0 = 0 by simp [chance]] using mul_nonneg (chance_nn ha) (chance_nn hb)

theorem joint_le (ha : 0 ≤ a) (b : ℝ) : jointLoss a b ≤ a := by
  rw [←chance_order,joint_exact ha]
  exact mul_le_of_le_one_right (chance_nn ha) (chance_top b).le

theorem seq_nonneg (ha : 0 ≤ a) (hq : 0 < q) (n : ℕ) :
    0 ≤ sequence a q n := by
  induction n with
  | zero => rw [sequence]; positivity
  | succ n ih => rw [sequence]; exact div_nonneg (joint_nn ha ih) hq.le

theorem seq_cap (ha : 0 ≤ a) (hq : 0 < q) (n : ℕ) :
    sequence a q n * q ≤ a := by
  cases n with
  | zero => rw [sequence,div_mul_cancel₀ _ hq.ne']
  | succ n =>
    rw [sequence,div_mul_cancel₀ _ hq.ne']
    exact joint_le ha _

theorem joint_scaled (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : b*x ≤ y) :
    jointLoss a b * x ≤ jointLoss a y := by
  rw [←chance_order,joint_exact ha _]
  rw [mul_comm (chance a)]
  exact (scale_one hx hx' (chance_nn ha) (chance_top _).le
    (by rw [joint_exact ha,mul_comm] : chance (jointLoss a b) ≤ chance b * chance a)).trans
      (mul_le_mul_of_nonneg_right (chance_increasing hy) (chance_nn ha))

end Shadow

end
end Flagship.Containers.Routing
