import VaryPower
import EraseHolder

/-!
# An exponential moment for a thinned product law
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

theorem product_eight (hp : 0 < p) (hp' : p < 1) (hb : 0 < β) (hb' : β ≤ 1/8)
    (W : Finset V) (l : Finset V → ℝ) :
    avg W p (fun X => exp (8*avg X β l)) ≤
      exp (8*log (avg W (p*β) (fun X => exp (l X)))) := by
  classical
  have ha : p*β < 1 := mul_lt_one_of_nonneg_of_lt_one_left hp.le hp' (by linarith)
  have h₀ := mul_pos hp hb
  induction W using Finset.induction_on generalizing l with
  | empty => simp
  | @insert i W hi ih =>
    rw [avg_insert hi,avg_insert hi]
    refine le_trans ?_ (eighth_bit hp.le hp'.le hb.le hb'
      (avg_pos h₀ ha (fun _ _ => exp_pos _)) (avg_pos h₀ ha (fun _ _ => exp_pos _)))
    refine add_le_add (mul_le_mul_of_nonneg_left (ih l) (by linarith))
      (mul_le_mul_of_nonneg_left ?_ hp.le)
    let l' := fun X => l (insert i X)
    refine le_trans ?_ (exp_holder (f:=fun X => 8 * avg X β l)
      (g:=fun X => 8 * avg X β l') hp.le hp'.le hb.le (by linarith) (ih l) (ih l'))
    refine le_of_eq (avg_congr (fun X hx => ?_) _)
    rw [avg_insert (show i ∉ X from fun h => hi (hx h))]
    unfold l'
    congr 1
    ring

end
end Flagship.Containers.Routing.Erasure
