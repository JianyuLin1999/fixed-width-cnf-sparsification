import PacketFan

/-!
# A price whose logarithm is within eleven powers of the block scale
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

def degreeCount (K : ℕ) := K+(K-4)
def price (p K : ℕ) : ℝ := (p:ℝ)^(K-10)
def loss (p K : ℕ) : ℝ := price p K / (p^degreeCount K:ℕ)

theorem price_one (hp : 0 < p) : 1 ≤ price p K :=
  one_le_pow₀ (by exact_mod_cast hp)

theorem loss_identity (hk : 10 ≤ K) (hp : 0 < p) :
    loss p K * p^K * (p:ℝ)^6 = 1 := by
  unfold loss price degreeCount
  rw [Nat.cast_pow]
  have he : K+(K-4) = K-10+K+6 := by omega
  rw [he,pow_add,pow_add]
  have : (0:ℝ) < p := by positivity
  field_simp

theorem fees (hk : 10 ≤ K) (hp : 4 ≤ p) (hc : C ≤ p)
    (hr : R ≤ p) (hu : 2^R ≤ p) (hh : h ≤ p^(K+1)) :
    Fees K h (p^degreeCount K) C p (p^(K-4)) R (loss p K) := by
  have hp' : 0 < p := by omega
  have hp₀ : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp'
  have hq : 0 ≤ loss p K := by unfold loss price; positivity
  have h₀ := loss_identity hk hp'
  have h₁ : (C:ℝ) ≤ p := by exact_mod_cast hc
  have h₂ : (p:ℝ)^(K-4) ≤ (p:ℝ)^K := pow_le_pow_right₀ hp₁ (Nat.sub_le ..)
  have h₃ : (R:ℝ) ≤ p := by exact_mod_cast hr
  have h₄ : (h:ℝ) ≤ (p:ℝ)^K*p := by rw [←pow_succ]; exact_mod_cast hh
  have h₅ : (p:ℝ)^degreeCount K ≤ ((p:ℝ)^K)^2 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ hp₁ (by unfold degreeCount; omega)
  obtain ⟨h₆,h₇,h₈⟩ := easy_fees hp₀ (one_le_pow₀ hp₁) hq h₀ (by positivity) h₁
    (by positivity) h₂ h₃ h₄
  have h₉ := fan_fee hp₀ hq h₀ (by positivity) h₁ (by positivity) h₂ h₅
    (show (2:ℝ)^R ≤ p by exact_mod_cast hu)
  refine ⟨hq,?_,?_,?_,?_⟩ <;> push_cast
  · exact h₆
  · exact h₇
  · exact h₈
  exact h₉


end
end Flagship.Folded
