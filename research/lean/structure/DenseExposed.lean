import DensePairs

/-!
# Why the one-point test forces nested large traces on these systems
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A C : Graph V} {S W E F U Z G D : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


theorem outside (h : 1 < (E ∩ F).card) (v : V) (Z : Finset V) :
    ¬ F ⊆ insert v (Z \ E) := by
  intro he
  have hsub : E ∩ F ⊆ {v} := by
    intro w hw
    obtain ⟨he',hf'⟩ := mem_inter.mp hw
    exact mem_singleton.mpr ((mem_insert.mp (he hf')).resolve_right fun h =>
      (mem_sdiff.mp h).2 he')
  have hc := card_le_card hsub
  rw [card_singleton] at hc
  omega

theorem safe (hh : Paired H) (hr : ∀ E ∈ H, 6 ≤ E.card) (hf : F ∈ H)
    (hg : G ∈ H) (h1 : 1 < (E ∩ F).card) (h2 : 1 < (E ∩ G).card) (v : V) :
    Legal H (insert v ((F ∪ G) \ E)) := by
  intro D hd hs
  have hf' : D ≠ F := by rintro rfl; exact outside h1 _ _ hs
  have hg' : D ≠ G := by rintro rfl; exact outside h2 _ _ hs
  have hsub : D ⊆ insert v ((D ∩ F) ∪ (D ∩ G)) := by
    intro w hw
    rcases mem_insert.mp (hs hw) with h|h
    · exact mem_insert.mpr (Or.inl h)
    apply mem_insert_of_mem
    exact mem_union.mpr ((mem_union.mp (mem_sdiff.mp h).1).imp
      (fun h' => mem_inter.mpr ⟨hw,h'⟩) (fun h' => mem_inter.mpr ⟨hw,h'⟩))
  have hm := (card_le_card hsub).trans (card_insert_le ..)
  have hu := (card_union_le (D ∩ F) (D ∩ G)).trans
    (Nat.add_le_add (hh.two hd hf hf') (hh.two hd hg hg'))
  have hl := hr D hd
  omega

theorem compulsory (hf : F ∈ H) (h : Legal H (((F ∪ G) \ E) ∪ E.erase v)) : v ∈ F := by
  by_contra hn
  apply h F hf
  intro w hw
  by_cases he : w ∈ E
  · exact mem_union_right _ (mem_erase.mpr ⟨fun e => hn (e ▸ hw),he⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ hw,he⟩)

theorem Paired.chain (hh : Paired H) (hr : ∀ E ∈ H, 6 ≤ E.card) (hx : Exposed H) :
    ChainOnEdges H := by
  intro E he F hf G hg h1 h2
  by_contra h
  obtain ⟨hn,hn',_⟩ := impossible h
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < E.card by have := hr E he; omega)
  have hl := (safe hh hr hf hg h1 h2 u).mono (subset_insert ..)
  obtain ⟨v,hv,hv'⟩ := hx _ hl E he
  have hp := hv'.resolve_left (not_not.mpr (safe hh hr hf hg h1 h2 v))
  have hf' := compulsory hf hp
  rw [union_comm F G] at hp
  have hg' := compulsory hg hp
  obtain ⟨P,_,hc,hm⟩ := hh E he v hv
  have ht := hm G hg hn' hg'
  have heq : E ∩ G = P := eq_of_subset_of_card_le ht (by omega)
  exact h (Or.inl (by rw [heq]; exact hm F hf hn hf'))

end
end Flagship.Containers.Routing.Cross.Dense
