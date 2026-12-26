import VaryColor

/-!
# The union law for two nested samples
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

theorem combine_bit (hp : p = a+(1-a)*b) (hc : p*c = a*α+(1-a*α)*(b*β)) (x y z : ℝ) :
    (1-a)*((1-b)*x+b*((1-β)*y+β*z)) +
      a*((1-α)*((1-b)*y+b*((1-β)*y+β*z)) + α*((1-b)*z+b*((1-β)*z+β*z))) =
      (1-p)*x+p*((1-c)*y+c*z) := by
  linear_combination (x-y)*hp + (y-z)*hc

theorem combine [DecidableEq V] (hp : p = a+(1-a)*b) (hc : p*c = a*α+(1-a*α)*(b*β))
    (W : Finset V) (φ : Finset V → Finset V → ℝ) :
    color W a α (fun X S => color W b β (fun Y T => φ (X ∪ Y) (S ∪ T))) =
      color W p c φ := by
  induction W using Finset.induction_on generalizing φ with
  | empty => simp [color]
  | @insert i W hi ih =>
    simp only [color_insert hi,insert_union,union_insert,insert_idem,color_lin]
    rw [← ih,←ih (fun X S => φ (insert i X) S),←ih (fun X S => φ (insert i X) (insert i S))]
    exact combine_bit hp hc _ _ _

theorem pair_union [DecidableEq V] (hp : p = a+(1-a)*b) (W : Finset V)
    (f : Finset V → ℝ) :
    avg W a (fun X => avg W b (fun Y => f (X ∪ Y))) = avg W p f := by
  have he := combine (α:=0) (β:=0) (c:=0) hp (by ring) W (fun X _ => f X)
  simpa only [color_zero] using he

theorem cut_union [DecidableEq V] (hp : p = a+(1-a)*b) (hc : p*c = a) (W : Finset V)
    (φ : Finset V → Finset V → ℝ) :
    avg W a (fun X => avg W b (fun Y => φ (X ∪ Y) X)) = color W p c φ := by
  have he := combine (α:=1) (β:=0) hp (by simpa using hc) W φ
  simpa only [color_zero,color_fixed,union_empty] using he

end
end Flagship.Containers.Routing.Erasure
