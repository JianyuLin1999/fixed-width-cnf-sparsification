import WalkChoice
import HalfCost

/-!
# Exact reduction to vertex deletions when each test costs at least its first point
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


theorem pick_points {J : Graph V} (hg : Covers G J) :
    ∃ S : Finset V, S.card ≤ G.card ∧ ∀ E ∈ J, ∃ v ∈ E, v ∈ S := by
  have h : ∀ F : Finset V, ∃ s : Finset V, s.card ≤ 1 ∧
      (F ∈ G → ∃ v ∈ F, v ∈ s) := by
    intro F
    by_cases hh : F ∈ G
    · obtain ⟨v,hv⟩ := (hg.2 F hh).1
      exact ⟨{v},by simp,fun _ => ⟨v,hv,mem_singleton_self _⟩⟩
    exact ⟨∅,by simp,fun he => (hh he).elim⟩
  choose f hf using h
  refine ⟨G.biUnion f,card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_sum (fun F (_ : F ∈ G) => (hf F).1)).trans (by simp)
  intro E he
  obtain ⟨F,hm,hs⟩ := hg.1 E he
  obtain ⟨v,hv,hh⟩ := (hf F).2 hm
  exact ⟨v,hs hv,mem_biUnion.mpr ⟨F,hm,hh⟩⟩

theorem equal_edits (hr : ranked H W r) (hy : 1 ≤ y) (X : Finset V) :
    τ y (induced H X) = y * edits H X := by
  have h₀ : 0 ≤ y := zero_le_one.trans hy
  refine le_antisymm (by_edits hr h₀ X) ?_
  obtain ⟨G,hg,hb,-⟩ := optimal (rank_inside hr X).base y
  obtain ⟨S,hc,hs⟩ := pick_points hg
  have hl : Legal H (X \ S) := by
    intro E he hm
    obtain ⟨v,hv,hh⟩ := hs E (mem_filter.mpr ⟨he,hm.trans sdiff_subset⟩)
    exact (mem_sdiff.mp (hm hv)).2 hh
  have he := clean_le hl X
  rw [sdiff_sdiff_self_left] at he
  rw [←hb,bill_sum]
  calc
    _ ≤ y * G.card := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (he.trans ((card_le_card inter_subset_right).trans hc))) h₀
    _ = ∑ _F ∈ G, y := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun F hf => le_self_pow₀ hy (card_pos.mpr (hg.2 F hf).1).ne'

end
end Flagship.Containers.Routing.Half.Walk
