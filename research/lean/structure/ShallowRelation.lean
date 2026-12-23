import ShallowBounds
import CrossGraph

/-!
# Crossing lists imply local pair bounds
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem mark_pair (he : E ∈ H) (hs : C ⊆ E)
    (hf : F ∈ layer H C 2) (ht : T ∈ layer H C 2) (hn : F ≠ T) :
    Cross.Clash H F := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hf
  obtain ⟨h₃,h₄⟩ := mem_filter.mp ht
  obtain ⟨_,J,hj,rfl⟩ := mem_view.mp h₁
  obtain ⟨_,K,hk,rfl⟩ := mem_view.mp h₃
  have hi (A : Finset V) : A ∩ C ⊆ E ∩ A :=
    subset_inter (inter_subset_right.trans hs) inter_subset_left
  have hc := card_le_card (hi K)
  refine ⟨by omega,E,he,J,hj,K,hk,hi _,by omega,?_⟩
  rintro (hx|hx)
  · exact hn (eq_of_subset_of_card_le (fun _ h =>
      mem_inter.mpr ⟨(mem_inter.mp (hx (hi _ h))).2,(mem_inter.mp h).2⟩) (h₄.trans h₂.symm).le)
  exact hn.symm (eq_of_subset_of_card_le (fun _ h =>
    mem_inter.mpr ⟨(mem_inter.mp (hx (hi _ h))).2,(mem_inter.mp h).2⟩) (h₂.trans h₄.symm).le)

theorem of_lists (hp : Cross.Sparse H d) : LinearPairs H (max 1 d) := by
  intro E he C hs
  rcases (layer H C 2).eq_empty_or_nonempty with h | ⟨U,hu⟩
  · simp [h]
  have hC := card_le_card (inside (mem_filter.mp hu).1)
  rw [(mem_filter.mp hu).2] at hC
  by_cases h : (layer H C 2).card ≤ 1
  · exact h.trans (le_trans (by omega : 1 ≤ C.card) (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨L,hl,hv⟩ := hp E he
  have ht : layer H C 2 ⊆ C.biUnion (fun v => (L v).image (fun u => ({v,u} : Finset V))) := by
    intro F hf
    obtain ⟨T,hT,hne⟩ : ∃ T ∈ layer H C 2, F ≠ T := by
      by_contra! hn
      exact h (card_le_one.mpr fun A ha B hb => (hn _ ha).symm.trans (hn _ hb))
    have hi := inside (mem_filter.mp hf).1
    obtain ⟨v,h,h'⟩ := hv F (hi.trans hs) (mark_pair he hs hf hT hne)
    have hm : (F.erase v).card = 1 := by rw [card_erase_of_mem h,(mem_filter.mp hf).2]
    obtain ⟨u,he'⟩ := card_eq_one.mp hm
    have hh := insert_erase h
    rw [he'] at hh h'
    exact mem_biUnion.mpr ⟨v,hi h,mem_image.mpr ⟨u,singleton_subset_iff.mp h',hh⟩⟩
  refine (card_le_card ht).trans (card_biUnion_le.trans ?_)
  rw [mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun v _ => card_image_le.trans ((hl v).trans (le_max_right ..))

end
end Flagship.Containers.Routing.Traces
