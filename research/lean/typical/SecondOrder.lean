import AreaEstimate

/-!
# Second-order cost with a uniform finite remainder
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def second (p : ℝ) (j : ℕ) :=
  p*j*((j:ℝ)-1)/2 + p^2*j*((j:ℝ)-1)*(2*j-1)/12

theorem second_sum (p : ℝ) (j : ℕ) :
    second p j = ∑ i ∈ range j, ((i:ℝ)*p+((i:ℝ)*p)^2/2) := by
  induction j with
  | zero => simp [second]
  | succ j ih =>
    rw [sum_range_succ,←ih,second,second,Nat.cast_succ]
    ring

theorem third_cost (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    |Real.log (1-x)+(x+x^2/2)| ≤ 2*x^3 := by
  have he := Real.abs_log_sub_add_sum_range_le (x:=x)
    (by rw [abs_of_nonneg hx];linarith) 2
  rw [abs_of_nonneg hx,add_comm] at he
  norm_num [sum_range_succ] at he
  exact he.trans ((div_le_iff₀ (by linarith : 0 < 1-x)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^3)]))

theorem second_bound (hp : 0 ≤ p) (hu : p*j ≤ 1/2) :
    |Real.log (envelope 1 p j) + second p j| ≤ 2*j*(p*j)^3 := by
  have h (i) (hi : i ∈ range j) : 0 < line 1 p i :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (base_small hp hu hi)
  rw [envelope,Real.log_prod (fun i hi => (h i hi).ne'),second_sum,←sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (i) (hi : i ∈ range j) :
      |Real.log (line 1 p i) + ((i:ℝ)*p+((i:ℝ)*p)^2/2)| ≤ 2*(p*j)^3 := by
    have hk : (i:ℝ)*p ≤ p*j := (mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hi).le) hp)
    exact (third_cost (by positivity) (hk.trans hu)).trans (by gcongr)
  apply (sum_le_sum he).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem rectangle (hp : 0 ≤ p) (hu : p*j ≤ 1/2)
    (hh : |Real.log x - Real.log (envelope 1 p j)| ≤ e) :
    |Real.log x + j*area (p*j)| ≤ e+2*(p*j) ∧
      |Real.log x + second p j| ≤ e+2*j*(p*j)^3 := by
  have he (a b : ℝ) (ht : |Real.log (envelope 1 p j)+a| ≤ b) :
      |Real.log x+a| ≤ e+b := by
    rw [← sub_add_cancel (Real.log x) (Real.log (envelope 1 p j)),add_assoc]
    exact (abs_add_le _ _).trans (add_le_add hh ht)
  exact ⟨he _ _ (area_bound hp hu),he _ _ (second_bound hp hu)⟩

end
end Typical.Survival
