import EraseDensity

/-!
# Jensen bounds on product samples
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

theorem exp_below_avg (hp : 0 ≤ p) (hp' : p ≤ 1) (W : Finset V) (g : Finset V → ℝ) :
    exp (avg W p g) ≤ avg W p (fun X => exp (g X)) := by
  have he := avg_le (W:=W) (f:=fun X => (g X-avg W p g)+1)
    (g:=fun X => exp (g X-avg W p g)) hp hp' (fun _ _ => add_one_le_exp _)
  rw [avg_plus,avg_minus,avg_const,avg_const,sub_self,zero_add] at he
  simp only [exp_sub,avg_div,one_le_div (exp_pos _)] at he
  exact he

theorem avg_log (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : ∀ X ⊆ W, 0 < g X) :
    avg W p (fun X => log (g X)) ≤ log (avg W p g) := by
  have hh := exp_below_avg hp hp' W (fun X => log (g X))
  rw [avg_congr (W:=W) (f:=fun X => exp (log (g X))) (g:=g)
    (fun X hx => exp_log (hg X hx)) p] at hh
  rwa [←exp_le_exp,exp_log ((exp_pos _).trans_le hh)]

theorem Density.avg_exp (hf : Density W p f) (g : Finset V → ℝ) :
    exp (ex W p f g) ≤ ex W p f (fun X => exp (g X)) := by
  have he := hf.le (g:=fun X => g X-ex W p f g+1)
    (h:=fun X => exp (g X-ex W p f g)) (fun _ _ _ => add_one_le_exp _)
  have hz : ex W p f (fun X => g X-ex W p f g+1) = 1 := by
    simp only [ex,mul_add,mul_sub,mul_one,avg_plus,avg_minus,avg_mul,hf.one,one_mul,
      sub_self,zero_add]
  rw [hz] at he
  unfold ex at *
  simp only [exp_sub,←mul_div_assoc,avg_div,one_le_div (exp_pos _)] at he
  exact he

end
end Flagship.Containers.Routing.Erasure
