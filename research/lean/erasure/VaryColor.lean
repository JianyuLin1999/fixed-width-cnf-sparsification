import EraseLinear

/-!
# A product sample and its random subcollection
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

def color (W : Finset V) (p a : ℝ) (φ : Finset V → Finset V → ℝ) :=
  avg W p (fun X => avg X a (φ X))

theorem avg_comm (W X : Finset V) (a b : ℝ) (φ : Finset V → Finset V → ℝ) :
    avg W a (fun S => avg X b (φ S)) = avg X b (fun T => avg W a (fun S => φ S T)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem color_lin (W : Finset V) (p a x y : ℝ)
    (φ ψ : Finset V → Finset V → ℝ) :
    color W p a (fun X T => x*φ X T+y*ψ X T) =
      x*color W p a φ + y*color W p a ψ := by
  simp only [color,avg_lin]

theorem color_fixed (W : Finset V) (p : ℝ) (φ : Finset V → Finset V → ℝ) :
    color W p 1 φ = avg W p (fun X => φ X X) := by
  have h : ∀ (X : Finset V) (f : Finset V → ℝ), avg X 1 f = f X := by
    classical
    intro X
    induction X using Finset.induction_on with
    | empty => simp
    | insert v X hv ih => intro f; rw [avg_insert hv,ih,ih]; ring
  simp only [color,h]

theorem color_zero (W : Finset V) (p : ℝ) (φ : Finset V → Finset V → ℝ) :
    color W p 0 φ = avg W p (fun X => φ X ∅) := by
  have h : ∀ (X : Finset V) (f : Finset V → ℝ), avg X 0 f = f ∅ := by
    classical
    intro X
    induction X using Finset.induction_on with
    | empty => simp
    | insert v X hv ih => intro f; rw [avg_insert hv,ih]; ring
  simp only [color,h]

theorem color_insert [DecidableEq V] (hi : i ∉ W) (p a : ℝ)
    (φ : Finset V → Finset V → ℝ) :
    color (insert i W) p a φ = (1-p)*color W p a φ + p*((1-a)*
      color W p a (fun X T => φ (insert i X) T) +
      a*color W p a (fun X T => φ (insert i X) (insert i T))) := by
  unfold color
  rw [avg_insert hi,←avg_lin W p (1-a) a]
  congr 2
  apply avg_congr
  intro X hx
  exact avg_insert (show i ∉ X from fun h => hi (hx h)) a _

end
end Flagship.Containers.Routing.Erasure
