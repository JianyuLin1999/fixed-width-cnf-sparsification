import EraseDensity

/-!
# Linear identities for a density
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

theorem ex_plus (W : Finset V) (p : ℝ) (f g h : Finset V → ℝ) :
    ex W p f (fun X => g X + h X) = ex W p f g + ex W p f h := by
  simp only [ex,mul_add,avg_plus]

theorem ex_minus (W : Finset V) (p : ℝ) (f g h : Finset V → ℝ) :
    ex W p f (fun X => g X - h X) = ex W p f g - ex W p f h := by
  simp only [ex,mul_sub,avg_minus]

theorem ex_scale (W : Finset V) (p : ℝ) (f : Finset V → ℝ) (x : ℝ) (g : Finset V → ℝ) :
    ex W p f (fun X => x * g X) = x * ex W p f g := by
  simp only [ex,←avg_scale]
  exact avg_congr (fun _ _ => mul_left_comm _ _ _) p

theorem ex_mul (W : Finset V) (p : ℝ) (f : Finset V → ℝ) (x : ℝ) (g : Finset V → ℝ) :
    ex W p f (fun X => g X * x) = ex W p f g * x := by
  simp only [ex,←mul_assoc,avg_mul]

theorem ex_div (W : Finset V) (p : ℝ) (f : Finset V → ℝ) (x : ℝ) (g : Finset V → ℝ) :
    ex W p f (fun X => g X / x) = ex W p f g / x := by
  simp only [ex,←mul_div_assoc,avg_div]

theorem ex_sum (W : Finset V) (p : ℝ) (f : Finset V → ℝ) (J : Finset I)
    (φ : Finset V → I → ℝ) :
    ex W p f (fun X => ∑ j ∈ J, φ X j) = ∑ j ∈ J, ex W p f (fun X => φ X j) := by
  simp only [ex,avg,mul_sum]
  rw [sum_comm]

theorem avg_ex (W : Finset V) (p : ℝ) (f : Finset V → ℝ) : ex W p (fun _ => 1) f =
    avg W p f := by simp [ex]

end
end Flagship.Containers.Routing.Erasure
