import PacketFraction

/-!
# The product-section union bound with explicit parameters
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {P C T Q A H M U R : ℝ}

theorem fan_fee (hp : 4 ≤ P) (hq : 0 ≤ Q) (he : Q*P^K*P^6 = 1)
    (hc : 0 ≤ C) (hc' : C ≤ P) (ha : 0 ≤ A) (ha' : A ≤ P^K)
    (hm : M ≤ (P^K)^2) (hu : U ≤ P) :
    Q*(U*P^K) + M*(Q*((C*P)^2*Q) + Q*(C*P*A*Q)^K) < 1 := by
  have hp' : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have ht : 1 ≤ P^K := one_le_pow₀ hp1
  have h₀ := small_fraction hp hq he (z:=U*P^K) (by
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left (hu.trans (by
      simpa using pow_le_pow_right₀ hp1 (show 1 ≤ 5 by norm_num))) (by positivity))
  have h₁ : C*P*A*Q*P ≤ 1 := by
    calc
      _ ≤ P*P*P^K*Q*P := by gcongr
      _ = Q*P^K*P^3 := by ring
      _ ≤ Q*P^K*P^6 := by gcongr; norm_num
      _ = 1 := he
  have h₂ : P^K*(C*P)^2*Q ≤ 1 := by
    calc
      _ ≤ P^K*(P*P)^2*Q := by gcongr
      _ = Q*P^K*P^4 := by ring
      _ ≤ Q*P^K*P^6 := by gcongr; norm_num
      _ = 1 := he
  have h₃ : (C*P*A*Q)^K*P^K ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) h₁
  have h₄ := small_fraction hp hq he (z:=P^K)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp1))
  have h₅ : M*(Q*((C*P)^2*Q) + Q*(C*P*A*Q)^K) ≤ Q*P^K*(1+1) := by
    calc
      _ ≤ (P^K)^2*(Q*((C*P)^2*Q) + Q*(C*P*A*Q)^K) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = Q*P^K*(P^K*(C*P)^2*Q + (C*P*A*Q)^K*P^K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by positivity)
  linarith only [h₀,h₄,h₅]


end
end Flagship.Folded
