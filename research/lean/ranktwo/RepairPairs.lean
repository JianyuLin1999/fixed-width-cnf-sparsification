import RepairPrice
import RepairRectangle

/-!
# An upper bound for the logarithmic price of added pairs
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem cost_of_pair (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (hi : i ∈ W) (hj : j ∈ W) (he : i ≠ j) :
    Dloss ({{i,j}} : Graph V) W w t ≤ t^2 * (∏ x ∈ ({i,j}:Finset V), w x) := by
  have hd : Disjoint ({i} : Finset V) {j} := by simp [he]
  have hs : ({i} : Finset V) ∪ {j} ⊆ W :=
    union_subset (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
  have hh := kernel_floor (mul_nonneg ht (hw i).le) (mul_nonneg ht (hw j).le)
  rw [Dloss,←point_rectangle,extra_sites (rectangle_rank hd).base hs,rectangle_law hd,
    vol,vol,sum_singleton,sum_singleton,prod_pair he]
  have hl := log_le_log (exp_pos _) hh
  rw [log_exp] at hl
  linarith only [hl]

omit [DecidableEq V] in
theorem rank_sub (hr : ranked H W 2) (h : G ⊆ H) : ranked G W 2 :=
  fun E he => hr E (h he)

omit [DecidableEq V] in
theorem free_sub (ho : Loopless H) (h : G ⊆ H) : Loopless G :=
  fun i he => ho i (h he)

theorem pairs_cost (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) :
    Dloss H W w t ≤ t^2 * Fragments.price w H := by
  induction H using Finset.induction_on with
  | empty => simp [Dloss,empty_law,Fragments.price]
  | @insert E G he ih =>
    have hs : G ⊆ insert E G := subset_insert _ _
    have ht' : ({E} : Graph V) ⊆ insert E G := singleton_subset_iff.mpr (mem_insert_self _ _)
    have hi := ih (rank_sub hr hs) (free_sub ho hs)
    have hu := union_loss hw ht (rank_sub hr ht').base (rank_sub hr hs).base
    rw [singleton_union] at hu
    obtain ⟨i,hi'⟩ := (hr E (mem_insert_self _ _)).1
    have hp := (hr E (mem_insert_self _ _)).2.1 hi'
    obtain ⟨j,hj,rfl⟩ := pair_of_mem hr ho (mem_insert_self E G) hi'
    have he' := cost_of_pair hw ht hp (adj_sub _ _ _ hj) (distinct ho hj)
    rw [Fragments.price,sum_insert he]
    unfold Fragments.price at hi
    linarith only [hu,hi,he']

theorem loss_trim (hr : ranked H W 2) (hb : Based G W) (ho : Loopless (H \ G))
    (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) :
    Dloss H W w t ≤ Dloss G W w t + t^2 * Fragments.price w (H \ G) := by
  have hh := rank_sub hr (sdiff_subset : H \ G ⊆ H)
  have hs : H ⊆ G ∪ (H \ G) := by
    intro E he
    by_cases h : E ∈ G
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  apply (loss_le hw ht (union_base hb hh.base) hs).trans
  exact (union_loss hw ht hb hh.base).trans (add_le_add le_rfl (pairs_cost hh ho hw ht))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
