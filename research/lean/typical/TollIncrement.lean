import TracePropagate

/-!
# A telescoping upper bound on the hazard from all ranks
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem between_powers (hy : 0 ≤ y) (he : y ≤ x) (s : ℕ) :
    ((s:ℝ)+1)*y^s*(x-y) ≤ x^(s+1)-y^(s+1) ∧
    x^(s+1)-y^(s+1) ≤ ((s:ℝ)+1)*x^s*(x-y) := by
  rw [←geom_sum₂_mul]
  have hh {z : ℝ} : (∑ _i ∈ range (s+1), z^s) = ((s:ℝ)+1)*z^s := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  have h₁ := hy.trans he
  rw [←hh,←hh (z:=x)]
  constructor
  · refine mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => ?_) (by linarith)
    rw [Nat.add_sub_cancel]
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy he i) (pow_nonneg hy (s-i)))
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => ?_) (by linarith)
  rw [Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy he (s-i)) (pow_nonneg h₁ i)).trans
  rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

def tick (F : Finset (Point n)) (i : ℕ) := toll ((i:ℝ)/n) F
def changeAt (F : Finset (Point n)) (i : ℕ) := tick F (i+1) - tick F i

theorem tick_growth (F : Finset (Point n)) (i : ℕ) : 0 ≤ changeAt F i := by
  rw [changeAt,sub_nonneg,tick,tick,toll,toll]
  refine sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ (factor_pos _).le
  gcongr
  omega

theorem tick_zero (hf : Ranked h F) : tick F 0 = 0 := by
  apply sum_eq_zero
  intro E he
  simp [Nat.ne_of_gt (hf E he).1]

theorem step_upper (hn : 0 < n) (hi : i < j) (hs : s < h) :
    (j:ℝ)*((((i:ℝ)+1)/n)^(s+1) - ((i:ℝ)/n)^(s+1)) ≤ h*((j:ℝ)/n)^(s+1) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  have hl := (between_powers (by positivity : 0 ≤ (i:ℝ)/n)
    (show (i:ℝ)/n ≤ ((i:ℝ)+1)/n by gcongr;linarith) s).2
  have hd : ((i:ℝ)+1)/n - (i:ℝ)/n = 1/n := by ring
  rw [hd] at hl
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ (j:ℝ)*(h*((j:ℝ)/n)^s*(1/n)) := by
      have hh : (s:ℝ)+1 ≤ h := by exact_mod_cast hs
      gcongr
    _ = _ := by rw [pow_succ]; ring

theorem tick_upper (hn : 0 < n) (hi : i < j) (hf : Ranked h F) :
    (j:ℝ)*changeAt F i ≤ h*tick F j := by
  rw [changeAt,tick,tick,tick,toll,toll,toll,←sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun E he => ?_
  obtain ⟨hr,ht⟩ := hf E he
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [hs,Nat.cast_succ,←mul_sub,mul_left_comm,mul_left_comm (h:ℝ)]
  exact mul_le_mul_of_nonneg_left (step_upper hn hi (by omega)) (factor_pos _).le

end
end Typical.Survival
