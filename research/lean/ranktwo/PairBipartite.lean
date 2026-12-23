import PairProduct
import PairPacking
import ConfidenceBudget

/-!
# The finite-time integral price bound for bipartite graphs
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Profile Precision

theorem cross_legal (hc : Cross H L R) (ha : A ⊆ L) (hb : B ⊆ R) :
    Legal H (A ∪ B) ↔ avoids (fun i j => ({i,j} : Finset V) ∈ H) A B := by
  constructor
  · intro h i hi j hj he
    exact h _ he (insert_subset (mem_union_left _ hi)
      (singleton_subset_iff.mpr (mem_union_right _ hj)))
  intro h E he hs
  obtain ⟨i,hi,j,hj,rfl⟩ := hc.2 _ he
  have hi' := mem_union.mp (hs (mem_insert_self i {j}))
  have hj' := mem_union.mp (hs (mem_insert_of_mem (mem_singleton_self j)))
  exact h i (hi'.resolve_right fun h' => disjoint_left.mp hc.1 hi (hb h'))
    j (hj'.resolve_left fun h' => disjoint_left.mp hc.1 (ha h') hj) he

theorem cross_law (hc : Cross H L R) (w : V → ℝ) (t : ℝ) :
    survive H (L ∪ R) w t =
      mean L w t (fun X => mean R w t
        (fun Y => if avoids (fun i j => ({i,j} : Finset V) ∈ H) X Y then 1 else 0)) := by
  rw [survive,blocks hc.1]
  apply same _ w t
  intro X hx
  apply same _ w t
  intro Y hy
  simp only [okay,cross_legal hc hx hy]

theorem bipartite (hc : Cross H L R) (hw : ∀ i, 0 < w i)
    (ht : 0 ≤ t) (hT : Costly H w T) :
    survive H (L ∪ R) w t ≤ Real.exp (-(rateCurve 2 t * T)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [show rateCurve 2 0 = 0 by simp [rateCurve,chance],zero_mul,neg_zero,Real.exp_zero]
    rw [survive,←fixed (L ∪ R) w 0 1]
    apply Profile.monotone le_rfl (fun i _ => (hw i).le)
    intro X _
    unfold okay
    split <;> norm_num
  obtain ⟨f,G,hf,hg,hv⟩ := packing hc hw
  have hc' : cap H w = (fun i j => @ite ℝ (({i,j} : Finset V) ∈ H)
      (Classical.propDecidable _) (w i * w j) 0) := by
    funext i j
    unfold cap
    by_cases h : ({i,j} : Finset V) ∈ H <;> simp [h]
  rw [hc'] at hf
  rw [cross_law hc]
  refine (product_bound (p:=fun i j => ({i,j} : Finset V) ∈ H) ht
    (fun i _ => hw i) (fun j _ => hw j) hf).trans ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    ((hT G hg).trans hv) (rate_nn (by decide) ht.le)))

end
end Flagship.Containers.Routing.Pair
