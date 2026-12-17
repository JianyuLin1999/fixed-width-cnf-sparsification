import PivotCharges

/-!
# The two budgets after excluding heavy points
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem pile_dom (z : Fin m) (v : Fin n) (hj : J ⊆ pairs m) (hd : Deg J Δ)
    (hl : Valid L) (hb : Disjoint W (heavy m Δ L)) :
    bill (atDom v) (pile z J W L) ≤ 1/32 := by
  by_cases hv : v ∈ W
  · have ht : incident m Δ L v ≤ 1/32 :=
      le_of_not_gt fun h => disjoint_left.mp hb hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine le_trans ?_ ht
    refine (bill_over _ _ _).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show onSet W L ⊆ L from filter_subset ..) ?_)
    · refine sum_le_sum fun C hc => ?_
      obtain ⟨hn,hs⟩ := hl _ (mem_filter.mp hc).1
      exact (has_parts hn).dom z v hs hj hd
    intro C _ _
    split
    · exact load_nn ..
    exact le_rfl
  unfold bill
  have h (i : Ticket n m) (hi : i ∈ pile z J W L) : ¬atDom v i :=
    fun h => hv ((pile_support hl hi).2 h)
  rw [sum_eq_zero (fun i hi => if_neg (h i hi))]
  norm_num

theorem pile_ran (z a : Fin m) (hm : 0 < m) (hj : J ⊆ pairs m)
    (hd : Deg J Δ) (hl : Valid L) (ht : total m Δ L ≤ m / 32) (W : Finset (Fin n)) :
    bill (atRan a) (pile z J W L) ≤ 1/32 := by
  have h₀ : 0 < (m:ℝ) := by positivity
  refine (bill_over _ _ _).trans ?_
  apply le_of_mul_le_mul_left _ h₀
  rw [mul_one_div,Finset.mul_sum]
  refine le_trans ?_ ht
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show onSet W L ⊆ L from filter_subset ..)
    (fun _ _ _ => price_nn ..))
  refine sum_le_sum fun C hc => ?_
  obtain ⟨hn,hs⟩ := hl _ (mem_filter.mp hc).1
  refine ((has_parts hn).ran z a hs hj hd).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (load_nn ..)

end
end Flagship.Containers.Routing.Universality.Pivot
