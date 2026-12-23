import WalkRounding

/-!
# A bound with an additive error on the reciprocal price times log m
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates
variable {j : ℕ}

def expense (m r : ℕ) := tax (load m r (labels (log m)))
def remainder (m : ℕ) := (m:ℝ)*exp (-(m:ℝ))

theorem valid (hm : 0 < m)
    (hl : 8 ≤ log m) (ht : log m/2 ≤ base (log m))
    (hs : (log m)^5 ≤ m) (hr : ((log m)^2+2)^2 ≤ r)
    (hd : 0 ≤ d) (hu : d ≤ 2*(log m)^2) (he : expense m r ≤ d) :
    threshold m r ≤ cap (log m) d + remainder m := by
  let k := labels (log m)
  have hr' : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hp : 0 < log m := by linarith
  obtain ⟨hk,hh,hb⟩ := labels_bound hl
  obtain ⟨j,hj,h₁,h₂⟩ := rounding hl ht hd hu hh hb
  have hq : (k+1)*(k+1) ≤ r := by
    have hh' : ((k:ℝ)+1)^2 ≤ r := (pow_le_pow_left₀ (by positivity) hb 2).trans hr
    rw [sq] at hh'
    exact_mod_cast hh'
  have hm' : k ≤ m := by
    have h : (k:ℝ) ≤ (log m)^5 := calc
      _ ≤ (log m)^3 := by
        have hi := mul_le_mul_of_nonneg_right hl (sq_nonneg (log m))
        change (k:ℝ)+1 ≤ _ at hb
        nlinarith [sq_nonneg (log m - 8)]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast h.trans hs
  have he' : exp (1-d) ≤ 1-exp (-load m r k) := by
    have hi : 0 < load m r k := by
      have hz := zero_pos m
      unfold load
      unfold k
      positivity
    exact (exp_le_exp.mpr (sub_le_sub_left he _)).trans_eq (tax_rule hi)
  have eq : exp (base (log m)) * (log m)^5 = m := by
    rw [base,exp_sub,exp_log (by positivity : (0:ℝ) < m),
      show (5:ℝ) = ↑(5:ℕ) by norm_num,exp_nat_mul,exp_log hp,div_mul_cancel₀ _ (by positivity)]
  exact (finite hm hk hm' hq (by exact_mod_cast hj.trans hs) hj eq he' h₁).trans
    (add_le_add h₂ le_rfl)

end Gates

end
end Flagship.Containers.Routing.Half.Walk
