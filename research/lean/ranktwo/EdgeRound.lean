import EdgeToss

/-!
# Independent rounding pays the product of the unbought probabilities
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem sample_cost (hb : Based H W) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (X : Finset V) :
    T ≤ (∑ i ∈ W, w i * if i ∈ X then 0 else 1) +
        ∑ E ∈ H, ((∏ i ∈ E, w i) * if E ⊆ X then 1 else 0) := by
  have hh : Hits (H.filter (· ⊆ X)) (outside H (W \ X)) := by
    constructor
    · intro E he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      refine ⟨E,mem_filter.mpr ⟨he,?_⟩,Subset.rfl⟩
      intro v hv
      by_contra hn
      exact disjoint_left.mp hd hv (mem_sdiff.mpr ⟨(hb E he).2 hv,hn⟩)
    intro F hf
    exact (hb F (mem_filter.mp hf).1).1
  refine ((hc _ (recover hh)).trans (union_bill hw _ _)).trans_eq ?_
  rw [sites_price,show W \ X = W.filter (· ∉ X) by ext; simp,
    Fragments.price,sum_filter,sum_filter]
  congr 1
  · exact sum_congr rfl fun _ _ => by simp [mul_ite]
  exact sum_congr rfl fun _ _ => by simp [mul_ite]

theorem round_cost (hb : Based H W) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    {p : V → ℝ} (hp : ∀ v ∈ W, p v ∈ Set.Icc (0:ℝ) 1) :
    T ≤ (∑ i ∈ W, w i * (1-p i)) + Fragments.price (fun i => w i*p i) H := by
  have h := sum_le_sum (s:=W.powerset) fun X hx =>
    mul_le_mul_of_nonneg_left (sample_cost hb hw hc X)
      (toss_nn hp (mem_powerset.mp hx))
  rw [←Finset.sum_mul,toss_one,one_mul] at h
  refine h.trans_eq ?_
  simp only [mul_add,Finset.mul_sum,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp_rw [mul_left_comm (toss W p _) (w i)]
    rw [←Finset.mul_sum,toss_site p hi]
  rw [sum_comm,Fragments.price]
  refine sum_congr rfl fun E he => ?_
  simp_rw [mul_left_comm (toss W p _) (∏ v ∈ E, w v)]
  rw [←Finset.mul_sum,toss_all p (hb E he).2,prod_mul_distrib]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
