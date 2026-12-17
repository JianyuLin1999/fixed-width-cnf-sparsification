import PacketRates

/-!
# The few nonseparated neighbors cost a vanishing density
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

def proximity (p K C : ℕ) := C*p*p^(K-4)*(p*(C*p))+1

theorem proximity_count (hk : 4 ≤ K) (hp : 1 ≤ p) (hh : p^(K+1) ≤ 2^(K+1)*h) :
    proximity p K C * p ≤ (C^2+1)*2^(K+1)*h := by
  have h₁ : p^(K-4)*p^3 ≤ p^K := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right hp (by omega)
  have h₂ : proximity p K C ≤ (C^2+1)*p^K := by
    rw [proximity,add_mul,one_mul]
    have h₃ : C*p*p^(K-4)*(p*(C*p)) = C^2 * (p^(K-4)*p^3) := by ring
    rw [h₃]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.one_le_pow K p hp)
  refine (Nat.mul_le_mul_right _ h₂).trans ?_
  rw [mul_assoc,←pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ hh

theorem proximity_small (hk : 4 ≤ K) (hp : 1 ≤ p) (hh : p^(K+1) ≤ 2^(K+1)*h)
    (hd : δ < 1) (hc : 2*((C:ℝ)^2+1)*2^(K+1) ≤ δ*p) :
    proximity p K C < h ∧ 2*(proximity p K C:ℝ) ≤ δ*h := by
  have h₁ : (proximity p K C:ℝ) * p ≤ ((C:ℝ)^2+1)*2^(K+1)*h := by
    exact_mod_cast proximity_count hk hp hh
  have h₂ : 2*(proximity p K C:ℝ) ≤ δ*h := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hp)
    linarith only [h₁,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) h)]
  have h₃ : 0 < h := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (pow_pos hp (K+1)) hh)
  refine ⟨?_,h₂⟩
  have h₄ : (proximity p K C:ℝ) < h := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (proximity p K C),h₂,
      mul_lt_mul_of_pos_right hd (Nat.cast_pos (α:=ℝ) |>.mpr h₃)]
  exact_mod_cast h₄


end
end Flagship.Folded
