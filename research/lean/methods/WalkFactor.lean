import WalkPower

/-!
# The product of the block probabilities and the factorial gain
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates

theorem factorial_product (k : ℕ) :
    ∏ u : Fin k, ((u.val:ℝ)+1) = k.factorial := by
  have h : ∏ u : Fin k, (u.val+1) = k.factorial :=
    (Fin.prod_univ_eq_prod_range (fun z => z+1) k).trans (prod_range_add_one_eq_factorial k)
  exact_mod_cast h

theorem product_bound (hm : 0 < m) (hk : 0 < k)
    (ha : a ≤ k*(n*zero m)) (hx : 0 ≤ x) (hx' : x ≤ 1-exp (-a)) :
    (x / exp 1)^k ≤ collapse m n k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h : (k:ℝ)^k ≤ k.factorial * exp k := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp k hk'.le k)
  have h' : ((k:ℝ)/exp 1)^k ≤ k.factorial := by
    rw [div_pow,div_le_iff₀ (by positivity),←exp_nat_mul,mul_one]
    exact h
  calc
    _ = ((k:ℝ)/exp 1)^k * (x/k)^k := by rw [←mul_pow];congr 1;field_simp
    _ ≤ (k.factorial:ℝ)*(x/k)^k := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = ∏ u : Fin k, (((u.val:ℝ)+1) * (x/k)) := by
      rw [prod_mul_distrib,factorial_product,prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun u _ => at_label hm hk ha hx' u)

theorem joint (hm : 0 < m) (hk : 0 < k)
    (ha : a ≤ k*(n*zero m)) (hd : exp (1-d) ≤ 1-exp (-a)) :
    exp (-((k+1:ℝ)*d)) ≤ (k:ℝ)*(n*zero m) * collapse m n k := by
  have h₀ : exp (-d) ≤ k*(n*zero m) :=
    (exp_le_exp.mpr (show -d ≤ 1-d by linarith)).trans
      (hd.trans ((show 1-exp (-a) ≤ a by linarith only [add_one_le_exp (-a)]).trans ha))
  have h₁ := product_bound hm hk ha (exp_pos _).le hd
  rw [←exp_sub,show 1-d-1 = -d by ring,←exp_nat_mul] at h₁
  rw [show -((k+1:ℝ)*d) = -d+k*(-d) by ring,exp_add]
  exact mul_le_mul h₀ h₁ (exp_pos _).le ((exp_pos _).le.trans h₀)

end Gates

end
end Flagship.Containers.Routing.Half.Walk
