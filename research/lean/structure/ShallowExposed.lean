import ShallowPattern

/-!
# Subfamilies with a single exposed vertex have nested traces
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


theorem Pattern.cap (hp : Pattern A s) (hs : 1 ≤ s) (he : E ∈ A)
    (hf : F ∈ A) (hn : E ≠ F) : (E ∩ F).card ≤ s := by
  by_cases h : 1 < (E ∩ F).card
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (E ∩ F).card by omega)
    obtain ⟨P,hm,ht⟩ := hp E he v (mem_inter.mp hv).1
    rw [ht F hf hn (mem_inter.mp hv).2 h,hm]
  omega

theorem Pattern.legal {G : Finset V} (hh : Pattern A s) (hs : 1 ≤ s) (hr : ∀ E ∈ A, 2*s+2 ≤ E.card) (hf : F ∈ A)
    (hg : G ∈ A) (h1 : 1 < (E ∩ F).card) (h2 : 1 < (E ∩ G).card) (v : V) :
    Legal A (insert v ((F ∪ G) \ E)) := by
  intro D hd hu₀
  have hf' : D ≠ F := by rintro rfl; exact outside h1 _ _ hu₀
  have hg' : D ≠ G := by rintro rfl; exact outside h2 _ _ hu₀
  have hsub : D ⊆ insert v ((D ∩ F) ∪ (D ∩ G)) := by
    intro w hw
    rcases mem_insert.mp (hu₀ hw) with h|h
    · exact mem_insert.mpr (Or.inl h)
    apply mem_insert_of_mem
    exact mem_union.mpr ((mem_union.mp (mem_sdiff.mp h).1).imp
      (fun h' => mem_inter.mpr ⟨hw,h'⟩) (fun h' => mem_inter.mpr ⟨hw,h'⟩))
  have hm := (card_le_card hsub).trans (card_insert_le ..)
  have hu := (card_union_le (D ∩ F) (D ∩ G)).trans
    (Nat.add_le_add (hh.cap hs hd hf hf') (hh.cap hs hd hg hg'))
  have hl := hr D hd
  omega

theorem Pattern.chain (hp : Pattern A s) (hs : 1 ≤ s)
    (hr : ∀ E ∈ A, 2*s+2 ≤ E.card) (hx : Exposed A) : ChainOnEdges A := by
  intro E he F hf G hg h₁ h₂
  by_contra hn
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < E.card by have := hr E he; omega)
  have hl := (hp.legal hs hr hf hg h₁ h₂ u).mono (subset_insert ..)
  obtain ⟨v,hv,hm⟩ := hx _ hl E he
  have ht := hm.resolve_left (not_not.mpr (hp.legal hs hr hf hg h₁ h₂ v))
  have hf' := compulsory hf ht
  rw [union_comm F G] at ht
  have hg' := compulsory hg ht
  exact hn (hp.laminar E he F hf G hg (not_disjoint_iff.mpr
    ⟨v,mem_inter.mpr ⟨hv,hf'⟩,mem_inter.mpr ⟨hv,hg'⟩⟩))

end
end Flagship.Containers.Routing.Traces.Rows
