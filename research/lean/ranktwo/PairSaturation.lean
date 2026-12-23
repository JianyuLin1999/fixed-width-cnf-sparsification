import PairSparse

/-!
# When the edge tests themselves minimize the price
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Precision Precision.Dyad
variable {G : Graph V} {E F : Finset V}

theorem one_test (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v)
    (hd : ∀ v ∈ W, deg H W w v ≤ 1) (hf : F.Nonempty) (he : E ∈ H) (hs : F ⊆ E) :
    (∑ D ∈ H, if F ⊆ D then ∏ i ∈ D, w i else 0) ≤ ∏ i ∈ F, w i := by
  have hu : F.card ≤ 2 := (card_le_card hs).trans (hr E he).2.2
  have hl := card_pos.mpr hf
  rcases (show F.card = 1 ∨ F.card = 2 by omega) with h|h
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h
    have hv := (hr E he).2.1 (hs (mem_singleton_self v))
    simp only [singleton_subset_iff,←incident hr ho w,cap_rows,prod_singleton]
    exact mul_le_of_le_one_right (hw v).le (hd v hv)
  have hk : H.filter (F ⊆ ·) = {F} := by
    ext D
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hi⟩
      exact (eq_of_subset_of_card_le hi (h.symm ▸ (hr D hm).2.2)).symm
    · rintro rfl
      have ht := eq_of_subset_of_card_le hs (h.symm ▸ (hr E he).2.2)
      exact ⟨ht.symm ▸ he,Subset.rfl⟩
  rw [←sum_filter,hk,sum_singleton]

theorem saturated (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v)
    (hd : ∀ v ∈ W, deg H W w v ≤ 1) : Costly H w (price w H) := by
  refine lower hw ?_
  intro G hg
  let f (E F : Finset V) := if F ⊆ E then ∏ i ∈ E, w i else 0
  have hf (E F : Finset V) : 0 ≤ f E F := by
    unfold f
    split
    · exact prod_nonneg (fun i _ => (hw i).le)
    · exact le_rfl
  have h (E : Finset V) (he : E ∈ H) : (∏ i ∈ E, w i) ≤ ∑ F ∈ G, f E F := by
    obtain ⟨F,hm,hs⟩ := hg.1 E he
    simpa only [f,if_pos hs] using single_le_sum (f:=f E) (fun D _ => hf E D) hm
  apply le_trans (sum_le_sum h)
  rw [sum_comm]
  apply sum_le_sum
  intro F hm
  obtain ⟨hf',E,he,hs⟩ := hg.2 F hm
  exact one_test hr ho hw hd hf' he hs

end
end Flagship.Containers.Routing.Pair
