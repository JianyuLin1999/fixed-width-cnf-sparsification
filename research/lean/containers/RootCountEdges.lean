import RootSharp

/-!
# A private point relative to all proper traces
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem Nested.tip (h : Nested H) (hb : Based H W) (he : E ∈ H) :
    ∃ v ∈ E, ∀ F ∈ H, v ∈ F → E ⊆ F := by
  let K := H.filter (fun F => ¬ E ⊆ F)
  rcases K.eq_empty_or_nonempty with hk|hk
  · obtain ⟨v,hv⟩ := (hb _ he).1
    refine ⟨v,hv,fun F hf _ => ?_⟩
    by_contra hm
    have hx : F ∈ K := mem_filter.mpr ⟨hf,hm⟩
    simp [hk] at hx
  obtain ⟨F,hf,hm⟩ := exists_max_image K (fun F => (E ∩ F).card) hk
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hs
  refine ⟨v,hv,?_⟩
  intro G hg hvg
  by_contra hn
  have hc := hm G (mem_filter.mpr ⟨hg,hn⟩)
  have hvG : v ∈ E ∩ G := mem_inter.mpr ⟨hv,hvg⟩
  have h₁ : (E ∩ F).Nonempty := card_pos.mp ((card_pos.mpr ⟨v,hvG⟩).trans_le hc)
  have hi : E ∩ G ⊆ E ∩ F := by
    rcases h E he F hf G hg h₁ ⟨v,hvG⟩ with hi|hi
    · exact (eq_of_subset_of_card_le hi hc).symm.subset
    exact hi
  exact hv' (mem_inter.mp (hi hvG)).2

theorem Nested.edges (h : Nested H) (hb : Based H W) : H.card ≤ W.card := by
  rcases isEmpty_or_nonempty V with he|he
  · have hh : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro E hE
      obtain ⟨v,_⟩ := (hb E hE).1
      exact isEmptyElim v
    simp [hh]
  choose! f hf hg using (fun E (he : E ∈ H) => h.tip hb he)
  refine card_le_card_of_injOn f (fun E he => (hb _ he).2 (hf E he)) ?_
  intro E he F hF h'
  exact Subset.antisymm (hg E he F hF (by rw [h']; exact hf _ hF))
    (hg F hF E he (by rw [←h']; exact hf _ he))

end Shadow

end
end Flagship.Containers.Routing
