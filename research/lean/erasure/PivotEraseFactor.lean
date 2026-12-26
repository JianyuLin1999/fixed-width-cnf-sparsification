import PivotEraseCost

/-!
# The numerical cost of a long difference
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def draw (q : ℝ) := 2^(56:ℕ)*q

theorem draw_pos (hq : 0 < q) : 0 < draw q := by unfold draw; positivity

theorem long_factor (hq : 0 < q) (hj : k < j) (hl : m = n+(j-1)) (hm : m ≤ 2*k) :
    q^j * (draw q)^n ≤ q/(2:ℝ)^(5*(2*k)) * (draw q/2^(23:ℕ))^m := by
  have he : (2:ℝ)^(5*(2*k))*((2:ℝ)^(23:ℕ))^m ≤ ((2:ℝ)^(56:ℕ))^(j-1) := by
    rw [←pow_mul,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp := draw_pos hq
  rw [div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  rw [hl,pow_add,show q^j = q*q^(j-1) by
    conv_lhs => rw [show j = 1+(j-1) by omega,pow_add,pow_one]]
  unfold draw
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem long_compare (hq : 0 < q) (hj : k < j) (hl : m = n+(j-1)) (hm : m ≤ 2*k)
    (hx : 0 ≤ x)
    (hc : (draw q/2^(23:ℕ))^m * x ≤ (draw q)^n * y) :
    q^j*x ≤ (q/(2:ℝ)^(5*(2*k))) * y := by
  have hp := draw_pos hq
  apply le_of_mul_le_mul_right _ (pow_pos hp n)
  calc
    _ = q^j * (draw q)^n * x := by ring
    _ ≤ q/(2:ℝ)^(5*(2*k)) * (draw q/2^(23:ℕ))^m * x :=
      mul_le_mul_of_nonneg_right (long_factor hq hj hl hm) hx
    _ = q/(2:ℝ)^(5*(2*k)) * ((draw q/2^(23:ℕ))^m * x) := by ring
    _ ≤ q/(2:ℝ)^(5*(2*k)) * ((draw q)^n * y) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end
end Flagship.Containers.Routing.Erasure
