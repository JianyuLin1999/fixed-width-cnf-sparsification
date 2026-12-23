import PacketSystem

/-!
# A direction budget that grows with the field
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

theorem width_growth (K : ℕ) (ht : 0 < t) :
    widthCount K t ≤ widthCount K 1*t := by
  unfold widthCount halfDirections
  linarith only [ht]

theorem direction_growth (K : ℕ) (hl : 0 < l)
    (h₁ : widthCount K 1 ≤ l)
    (h₂ : 2*factor K*(widthCount K 1)^2 ≤ l)
    (hp : l^19 ≤ p) :
    widthCount K (l^9) ≤ p ∧
      2*factor K*halfDirections K (l^9)*widthCount K (l^9) ≤ p := by
  have h₃ := width_growth K (pow_pos hl 9)
  have h₄ : halfDirections K (l^9) ≤ widthCount K (l^9) := by
    unfold widthCount
    omega
  constructor
  · calc
      _ ≤ widthCount K 1*l^9 := h₃
      _ ≤ l*l^9 := Nat.mul_le_mul_right _ h₁
      _ = l^10 := by ring
      _ ≤ l^19 := Nat.pow_le_pow_right hl (by decide)
      _ ≤ p := hp
  calc
    _ ≤ 2*factor K*(widthCount K 1*l^9)*(widthCount K 1*l^9) := by
      gcongr
      exact h₄.trans h₃
    _ = 2*factor K*(widthCount K 1)^2*l^18 := by ring
    _ ≤ l*l^18 := Nat.mul_le_mul_right _ h₂
    _ = l^19 := by ring
    _ ≤ p := hp

theorem direction_density (K : ℕ) (hd : 0 < δ) (hl : 0 < l)
    (hc : 2*((widthCount K 1:ℝ)^2+1)*2^(K+1)/δ ≤ l)
    (hp : l^19 ≤ p) :
    2*((widthCount K (l^9):ℝ)^2+1)*2^(K+1) ≤ δ*p := by
  have hh : (widthCount K (l^9):ℝ) ≤ widthCount K 1*(l:ℝ)^9 := by
    exact_mod_cast width_growth K (pow_pos hl 9)
  have hu : (widthCount K (l^9):ℝ)^2+1 ≤ ((widthCount K 1:ℝ)^2+1)*(l:ℝ)^18 := by
    have hr : 1 ≤ (l:ℝ)^18 := one_le_pow₀ (by exact_mod_cast hl)
    linarith only [hr,pow_le_pow_left₀ (by positivity) hh 2]
  calc
    _ ≤ 2*(((widthCount K 1:ℝ)^2+1)*(l:ℝ)^18)*2^(K+1) := by gcongr
    _ = (2*((widthCount K 1:ℝ)^2+1)*2^(K+1))*(l:ℝ)^18 := by ring
    _ ≤ ((l:ℝ)*δ)*(l:ℝ)^18 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hc)
      (by positivity)
    _ = δ*(l:ℝ)^19 := by ring
    _ ≤ δ*p := mul_le_mul_of_nonneg_left (by exact_mod_cast hp) hd.le

end
end Flagship.Folded
