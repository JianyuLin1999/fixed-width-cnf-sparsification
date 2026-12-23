import WalkFactor
import WalkScale

/-!
# Combining a binomial atom with the block probabilities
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

theorem atom (hj : 2*j ≤ m)
    (hx : (2:ℝ)*j ≤ x) (ht : exp t * x = m) :
    exp (j*t)*zero m ≤ rare m j := by
  have hf : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have hd : divisor j ≤ x^j := by
    refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ (2:ℝ)^j by positivity)).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hx j
  refine le_trans ?_ (exact_j m j)
  have hp : exp (j*t) * divisor j ≤ divisor j * m.choose j := by
    refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans ?_
    rw [exp_nat_mul,←mul_pow,ht]
    exact choose_lower hj
  rw [mul_comm (exp _)] at hp
  exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left hp (divisor_pos j)) (zero_pos _).le

theorem scale (hm : 0 < m) (hk : 0 < k) (ha : a ≤ k*(n*zero m))
    (hd : exp (1-d) ≤ 1-exp (-a)) (ht : exp (j*t)*zero m ≤ rare m j) :
    exp (j*t-(k+1:ℝ)*d) ≤ (k:ℝ)*(n*success m n k j) := by
  rw [sub_eq_add_neg,exp_add]
  refine (mul_le_mul_of_nonneg_left (joint hm hk ha hd) (exp_pos _).le).trans ?_
  have hc := (collapse_range hm n k).1
  unfold success
  calc
    _ = (k:ℝ)*(n*(exp (j*t)*zero m * collapse m n k)) := by ring
    _ ≤ _ := by gcongr

theorem many (hm : 0 < m) (hk : k ≤ m) (hk' : 0 < k)
    (ha : a ≤ k*(n*zero m)) (hd : exp (1-d) ≤ 1-exp (-a))
    (ht : exp (j*t)*zero m ≤ rare m j) (hh : (k+1:ℝ)*d + 2*log m ≤ j*t) :
    (m:ℝ) ≤ n*success m n k j := by
  have h := (exp_le_exp.mpr (show 2*log m ≤ j*t-(k+1:ℝ)*d by linarith)).trans
    (scale hm hk' ha hd ht)
  rw [two_mul,exp_add,exp_log (by positivity : (0:ℝ) < m)] at h
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)).trans h) (by positivity : (0:ℝ) < k)

end Gates

end
end Flagship.Containers.Routing.Half.Walk
