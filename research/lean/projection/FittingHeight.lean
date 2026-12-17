import UnionScale

/-!
# Choosing an available exponential block size below a prescribed level
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

def h (k w : ℕ) : ℝ := widthUnit k w
def jump (k : ℕ) : ℝ := unitRatio k
def coeff (k : ℕ) : ℝ := 1+4*step k

theorem positive (k w : ℕ) : 0 < h k w := Nat.cast_pos.mpr (height_pos _ _)
theorem base (k w : ℕ) : (w:ℝ)+1 ≤ h k w := by rw [h]; exact_mod_cast unit_ge k w
theorem one (k w : ℕ) : 1 ≤ h k w := by linarith only [base k w,Nat.cast_nonneg (α:=ℝ) w]
theorem next (k w : ℕ) : h k (w+1) = jump k*h k w := by rw [h,h,jump,unit_next,Nat.cast_mul]

theorem fit (hc : 1 ≤ c) (hx : c*h k W ≤ x) :
    ∃ w ≥ W, c*h k w ≤ x ∧ x ≤ c*jump k*h k w := by
  let P := fun w => c*h k w ≤ x
  have bound (u : ℕ) (hu : P u) : u ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    linarith only [(le_mul_of_one_le_left (positive k u).le hc).trans hu,base k u]
  let w := Nat.findGreatest P ⌊x⌋₊
  have hW := bound W hx
  refine ⟨w,Nat.le_findGreatest hW hx,Nat.findGreatest_spec (P:=P) hW hx,?_⟩
  rw [mul_assoc,← next]
  exact le_of_not_ge (fun ha => Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self w) (bound _ ha) ha)

theorem log_elementary {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hh : Real.log x ≤ a*(b+1)*Real.log 2+a*(b+1)*Real.log 2) : 1+Real.log x ≤ (1+4*a)*b := by
  have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh,hb,mul_le_of_le_one_right (by linarith only [mul_le_mul_of_nonneg_left hb ha,ha] : 0 ≤ a*(b+1)) hl,mul_le_mul_of_nonneg_left hb ha]

theorem log_control (hw : 1 ≤ w) (hc : c*jump k ≤ h k w) (hx : 1 ≤ x)
    (hu : x ≤ c*jump k*h k w) :
    1+Real.log x ≤ coeff k*w := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hh := Real.log_le_log (zero_lt_one.trans_le hx)
    (hu.trans (mul_le_mul_of_nonneg_right hc (positive k w).le))
  rw [Real.log_mul (positive k w).ne' (positive k w).ne',h,log_unit] at hh
  exact log_elementary (Nat.cast_nonneg _) hw' hh

theorem enough (k : ℕ) (W : ℕ) (hc : 1 ≤ c) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ x : ℝ, Y ≤ x →
      ∃ w ≥ W, c*h k w ≤ x ∧ x ≤ c*jump k*h k w ∧ 1+Real.log x ≤ coeff k*w := by
  obtain ⟨a,ha⟩ := exists_nat_gt (c*jump k)
  let u := max (max W 1) a
  have hh : 1 ≤ c*h k u := one_le_mul_of_one_le_of_one_le hc (one _ _)
  refine ⟨_,hh,fun x hx => ?_⟩
  obtain ⟨w,hw,h₁,h₂⟩ := fit hc hx
  have he : a ≤ w := (le_max_right _ _).trans hw
  have hw' : max W 1 ≤ w := (le_max_left _ _).trans hw
  refine ⟨w,(le_max_left _ _).trans hw',h₁,h₂,log_control ((le_max_right _ _).trans hw') ?_
    (hh.trans hx) h₂⟩
  linarith only [base k w,ha,Nat.cast_le (α:=ℝ) |>.mpr he]

end
end Robust.Scale
