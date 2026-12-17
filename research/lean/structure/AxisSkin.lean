import AxisRows

/-!
# One possible companion, even with unbounded rank and vertex degrees
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


theorem align (he : E ∈ family I B) (h : 1 < (edge x i a ∩ E).card) :
    ∃ b, E = edge x i b := by
  obtain ⟨y,j,b,rfl⟩ := in_all.mp he
  have hij := shared_coord h
  subst j
  obtain ⟨z,hz⟩ := card_pos.mp (lt_trans Nat.one_pos h)
  exact ⟨b,(center (mem_inter.mp hz).2 b).trans (center (mem_inter.mp hz).1 b).symm⟩

theorem cap (he : E ∈ family I B) (hf : F ∈ family I B) (hne : E ≠ F) :
    (E ∩ F).card ≤ 2 := by
  obtain ⟨x,i,a,rfl⟩ := in_all.mp he
  by_cases hh : 1 < (edge x i a ∩ F).card
  · obtain ⟨b,rfl⟩ := align hf hh
    exact (overlap_card (fun h => hne (congrArg _ h)) x i).le
  · omega

theorem opposite (hy : y ∈ edge x i a) (hy' : y ∈ edge x i b)
    (hz : z ∈ edge x i a) (hz' : z ∈ edge x i b)
    (h : a ≠ b) (hne : z ≠ y) : z = update y i (flip (y i)) := by
  have hy0 := edge_mem.mp hy
  have hz0 := edge_mem.mp hz
  have hdiff : z i ≠ y i := by
    intro he
    apply hne
    funext j
    by_cases hj : j = i
    · exact hj ▸ he
    · exact (hz0.1 j hj).trans (hy0.1 j hj).symm
  funext j
  by_cases hj : j = i
  · subst j
    rw [update_self]
    have hyi := either_way h hy0.2 (edge_mem.mp hy').2
    have hzi := either_way h hz0.2 (edge_mem.mp hz').2
    rcases hyi with hyi | hyi <;> rcases hzi with hzi | hzi <;>
      first | exact (hdiff (hzi.trans hyi.symm)).elim | rw [hyi,hzi] <;> rfl
  · rw [update_of_ne hj]
    exact (hz0.1 j hj).trans (hy0.1 j hj).symm

theorem sparse (I B : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] :
    Sparse (family I B) 1 := by
  intro C hc
  obtain ⟨x,i,a,rfl⟩ := in_all.mp hc
  refine ⟨fun y => {update y i (flip (y i))},by simp,?_⟩
  intro S hS h'
  obtain ⟨hs,E,he,F,hf,G,_,hsub,_,hn⟩ := h'
  have hm : E ≠ F := by
    intro h
    apply hn
    exact Or.inr (by rw [←h,inter_self]; exact inter_subset_left)
  have hh : ∃ D ∈ family I B, edge x i a ≠ D ∧ S ⊆ D := by
    by_cases h : edge x i a = E
    · exact ⟨F,hf,by rwa [h],hsub.trans inter_subset_right⟩
    · exact ⟨E,he,h,hsub.trans inter_subset_left⟩
  obtain ⟨D,hd,hne,hD⟩ := hh
  obtain ⟨b,rfl⟩ := align hd (hs.trans_le (card_le_card (subset_inter hS hD)))
  obtain ⟨v,hv⟩ := card_pos.mp (lt_trans Nat.one_pos hs)
  refine ⟨v,hv,?_⟩
  intro z hz
  obtain ⟨hne',hz'⟩ := mem_erase.mp hz
  exact mem_singleton.mpr (opposite (hS hv) (hD hv) (hS hz') (hD hz')
    (fun h => hne (congrArg _ h)) hne')

end
end Flagship.Containers.Routing.Cross.Axis
