import OverlapPair

/-!
# The nonempty-overlap recurrence for an exponential insertion test
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable [Fintype V] [DecidableEq V] {G : Graph V} {A F E E' D : Finset V}


theorem Good.group (h : Good G r p a) (hu : 0 < u)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → u^b * load G p B b ≤ 1)
    (he : E ∈ link G A d) (hD : D ⊆ E \ A) :
    u^d * (∑ E' ∈ link G A d with (E \ A) ∩ (E' \ A) = D, together G p A E E') ≤ p^d*toll u D := by
  have hp := h.pp
  by_cases ht : D.Nonempty
  · have hle := card_le_card hD
    rw [diff_size he] at hle
    have hm := ih (d-D.card) (by have := card_pos.mpr ht;omega)
      (A ∪ D) (ht.mono subset_union_right)
    have hs : (∑ E' ∈ link G A d with (E \ A) ∩ (E' \ A) = D, together G p A E E') ≤
        p^d * load G p (A ∪ D) (d-D.card) := by
      calc
        _ ≤ ∑ _E' ∈ link G A d with (E \ A) ∩ (_E' \ A) = D, p^d * p^(d-D.card) := by
          refine sum_le_sum fun E' hE' => ?_
          obtain ⟨he',hi⟩ := mem_filter.mp hE'
          exact h.pair he he' hi
        _ ≤ ∑ _E' ∈ link G (A ∪ D) (d-D.card), p^d * p^(d-D.card) :=
          sum_le_sum_of_subset_of_nonneg (in_fiber he hD) (fun _ _ _ => by positivity)
        _ = _ := by simp [load];ring
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    rw [toll,if_pos ht]
    have heq : u^d = u^D.card * u^(d-D.card) := by rw [← pow_add,Nat.add_sub_of_le hle]
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ p^d*u^D.card)]
  rw [toll,if_neg ht,mul_zero]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun E' hE' => ?_)
  obtain ⟨he',hi⟩ := mem_filter.mp hE'
  exact h.empty_pair he' hi ht

theorem Good.row (h : Good G r p a) (hu : 0 < u) (hg : 0 < gap r a)
    (hc : 2*d*u ≤ gap r a ^ 2)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → u^b * load G p B b ≤ 1)
    (he : E ∈ link G A d) :
    u^d * ∑ E' ∈ link G A d, together G p A E E' ≤ p^d * gap r a ^ 2 := by
  let key := fun E' => (E \ A) ∩ (E' \ A)
  have hkey : ∀ E' ∈ link G A d, key E' ∈ (E \ A).powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_left
  have hp := h.pp
  have hn := at_most r h.nn h.cap
  have ht := total_toll (E \ A) hu.le (by rw [diff_size he]; exact hc)
    (pow_le_one₀ hg.le hn)
  rw [← sum_fiberwise_of_maps_to hkey,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_pos hp d).le)
  rw [mul_sum]
  exact sum_le_sum fun _ hD => h.group hu ih he (mem_powerset.mp hD)

end
end Flagship.Containers.Test
