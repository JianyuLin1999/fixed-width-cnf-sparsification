import LiftBins
import PacketRates

/-!
# A polynomial list allowance independent of the number of repetitions
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

structure Tolls (K h M C p a t : ℕ) (q : ℝ) : Prop where
  fixed : Fees K h M C p a 0 q
  shared : q*((p^K+C*p*(C*p*a):ℕ):ℝ) < 1
  many : ∀ F : ℕ, F ≤ max (t*(C*p)*p^K) (4*h*K) →
    q*(F:ℝ) + M*(q*(((C*p)^2:ℕ)*q) + q*(((C*p*a:ℕ):ℝ)*q)^K) < 1

theorem tolls (hk : 10 ≤ K) (hp : 4 ≤ p) (hc : C ≤ p) (ht : t ≤ p)
    (hK : K ≤ p) (hh : h ≤ p^(K+1)) :
    Tolls K h (p^degreeCount K) C p (p^(K-4)) t (loss p K) := by
  have hp' : 0 < p := by omega
  have hp₀ : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp'
  have hq : 0 ≤ loss p K := by unfold loss price; positivity
  have h₀ := loss_identity hk hp'
  have h₁ : (C:ℝ) ≤ p := by exact_mod_cast hc
  have h₂ : (p:ℝ)^(K-4) ≤ (p:ℝ)^K := pow_le_pow_right₀ hp₁ (Nat.sub_le ..)
  have h₄ : (h:ℝ) ≤ (p:ℝ)^K*p := by rw [←pow_succ]; exact_mod_cast hh
  have h₅ : 2*(p:ℝ)^degreeCount K ≤ ((p:ℝ)^K)^2 := by
    calc
      _ ≤ (p:ℝ)^degreeCount K * p := by rw [mul_comm]; gcongr; linarith
      _ ≤ _ := by
        rw [← pow_succ,← pow_mul]
        exact pow_le_pow_right₀ hp₁ (by unfold degreeCount; omega)
  refine ⟨fees hk hp hc (Nat.zero_le _) (by simpa using (show 1 ≤ p by omega)) hh,?_,?_⟩
  · push_cast
    exact (easy_fees hp₀ (one_le_pow₀ hp₁) hq h₀ (by positivity) h₁
      (by positivity) h₂ h₁ h₄).2.2
  intro F hF
  have hf : (F:ℝ) ≤ (p:ℝ)^K*(p:ℝ)^5 := by
    apply le_trans (Nat.cast_le.mpr hF)
    push_cast
    have ht' : (t:ℝ) ≤ p := by exact_mod_cast ht
    have hk' : (K:ℝ) ≤ p := by exact_mod_cast hK
    apply max_le <;> apply le_trans (b := (p:ℝ)^K*(p:ℝ)^3)
    · calc
        _ ≤ (p:ℝ)*(p*p)*(p:ℝ)^K := by gcongr
        _ = _ := by ring
    · gcongr; norm_num
    · calc
        _ ≤ (p:ℝ)*((p:ℝ)^K*p)*p := by gcongr
        _ = _ := by ring
    · gcongr; norm_num
  have he := small_fraction hp₀ hq h₀ hf
  have hm := fan_fee hp₀ hq h₀ (by positivity) h₁ (by positivity) h₂ h₅
    (show (0:ℝ) ≤ p by positivity)
  push_cast
  linarith only [he,hm]

end
end Flagship.Folded
