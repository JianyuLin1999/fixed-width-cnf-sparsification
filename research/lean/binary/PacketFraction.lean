import PacketFees

/-!
# All conditional prices are small at order p to the power −K−6
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {P C T Q A H M U R : ℝ}

theorem small_fraction (hp : 4 ≤ P) (hq : 0 ≤ Q)
    (he : Q*T*P^6 = 1) {z : ℝ} (hz : z ≤ T*P^5) : Q*z ≤ 1/4 := by
  have hp' : 0 < P := by linarith
  have hh : Q*(T*P^5)*P = 1 := by linarith only [he]
  refine (mul_le_mul_of_nonneg_left hz hq).trans ?_
  apply le_of_mul_le_mul_right _ hp'
  linarith only [hh,hp]

theorem easy_fees (hp : 4 ≤ P) (ht : 1 ≤ T) (hq : 0 ≤ Q)
    (he : Q*T*P^6 = 1) (hc : 0 ≤ C) (hc' : C ≤ P) (ha : 0 ≤ A) (ha' : A ≤ T)
    (hr' : R ≤ P) (hh : H ≤ T*P) :
    2*Q*(C*P*A) < 1 ∧ Q*(T+H*(C*P)^2) < 1 ∧ Q*(T+R*P*(C*P*A)) < 1 := by
  have hp' : 0 < P := by linarith
  have ht' : 0 < T := by linarith
  have hp1 : 1 ≤ P := by linarith
  have h₀ := small_fraction hp hq he
    (le_mul_of_one_le_right ht'.le (one_le_pow₀ (n:=5) hp1))
  have h₁ : C*P*A ≤ T*P^5 := by
    calc
      _ ≤ P*P*T := by gcongr
      _ = T*P^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h₂ : H*(C*P)^2 ≤ T*P^5 := by
    calc
      _ ≤ T*P*(P*P)^2 := by gcongr
      _ = _ := by ring
  have h₃ : R*P*(C*P*A) ≤ T*P^5 := by
    calc
      _ ≤ P*P*(P*P*T) := by gcongr
      _ = T*P^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  exact ⟨by linarith only [small_fraction hp hq he h₁],
    by linarith only [small_fraction hp hq he h₂,h₀],
    by linarith only [small_fraction hp hq he h₃,h₀]⟩


end
end Flagship.Folded
