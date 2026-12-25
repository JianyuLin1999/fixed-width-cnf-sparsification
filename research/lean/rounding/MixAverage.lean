import Dual
import MixGlobal

/-!
# Uniform variance for functions of oscillation at most one
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {α : Type} [Fintype α] [Nonempty α]

theorem average_const (c : ℝ) : Dual.avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [Dual.avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h

omit [Nonempty α] in
theorem average_add (f g : α → ℝ) :
    Dual.avg (fun x => f x + g x) = Dual.avg f + Dual.avg g := by
  simp only [Dual.avg,sum_add_distrib,add_div]

theorem average_shift (c : ℝ) (f : α → ℝ) :
    Dual.avg (fun x => f x + c) = Dual.avg f + c := by
  rw [average_add,average_const]

theorem centered (f : α → ℝ) :
    Dual.avg (fun x => (f x - Dual.avg f)^2) = Dual.avg (fun x => f x^2) - Dual.avg f ^ 2 := by
  simp only [sub_sq]
  unfold Dual.avg
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem oscillation (f : α → ℝ) (h : ∀ x y, f x ≤ f y + 1) :
    Dual.avg (fun x => f x^2) ≤ Dual.avg f ^ 2 + 1 := by
  have hl : ∀ x, Dual.avg f ≤ f x + 1 := fun x => by
    simpa only [average_const] using Dual.avg_mono (g:=fun _ => f x + 1) (fun y => h y x)
  have hu : ∀ x, f x ≤ Dual.avg f + 1 := fun x => by
    simpa only [average_const,average_shift] using
      Dual.avg_mono (f:=fun _ => f x) (g:=fun y => f y + 1) (fun y => h x y)
  rw [add_comm (Dual.avg f ^ 2),←sub_le_iff_le_add,←centered,←average_const (α:=α) 1]
  exact Dual.avg_mono fun x => by nlinarith [hl x,hu x]

end
end Flagship.Containers.Routing.Rounding.Mixture
