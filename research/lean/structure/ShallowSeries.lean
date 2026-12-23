import ShallowRemainder

/-!
# A quadratic bound for traces with three or more points
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem square_sum (hx : 0 ≤ x) (hc : x ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range n, x^(2+j) ≤ 2*x^2 := by
  simp only [pow_add,←mul_sum]
  have hm : 0 ≤ ∑ j ∈ range n, x^j := sum_nonneg (fun _ _ => by positivity)
  have h : (∑ j ∈ range n, x^j) ≤ 2 := by
    nlinarith [geometric hx n]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem after_pair (hg : LinearPairs H d) (hd : 0 < d) (he : E ∈ H) (hs : C ⊆ E)
    (hy : 0 ≤ y) (hc : 72*d*y ≤ 1/2) :
    (∑ j ∈ range C.card, ((layer H C (2+j+1)).card : ℝ)*coeff y (2+j)) ≤
      C.card*(2*(72*d*y)^2) := by
  have h (j : ℕ) :
      ((layer H C (2+j+1)).card : ℝ)*coeff y (2+j) ≤
      C.card*(72*d*y)^(2+j) := by
    rw [coeff,if_neg (by omega),if_neg (by omega)]
    refine (mul_le_mul_of_nonneg_right (expansion hg hd E he C hs (2+j))
      (show 0 ≤ (3*y)^(2+j) by positivity)).trans_eq ?_
    rw [mul_assoc,←mul_pow]
    ring
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (square_sum (by positivity) hc _) (by positivity)

theorem two_terms (hg : LinearPairs H d) (hd : 0 < d) (he : E ∈ H) (hs : C ⊆ E)
    (hy : 0 ≤ y) (hc : 72*d*y ≤ 1/2) :
    (∑ T ∈ view H C, coeff y (T.card-1)) ≤
      C.card*(d*y + 10368*(d*y)^2) := by
  rw [by_size H C _ (2+C.card) (by omega),sum_range_add]
  have hh : ((layer H C 2).card : ℝ) ≤ d*(C.card : ℝ) := by exact_mod_cast hg E he C hs
  refine (add_le_add ?_ (after_pair hg hd he hs hy hc)).trans
    (le_of_eq (show d*(C.card : ℝ)*y + C.card*(2*(72*d*y)^2) =
      C.card*(d*y + 10368*(d*y)^2) by ring))
  simpa [sum_range_succ,coeff] using mul_le_mul_of_nonneg_right hh hy

end
end Flagship.Containers.Routing.Traces
