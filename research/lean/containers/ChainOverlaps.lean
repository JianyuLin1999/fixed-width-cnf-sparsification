import PolarResults

/-!
# Decomposing links whose intersections at each edge are nested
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

/-- The corresponding link condition includes intersections of size one. -/
def Nested (H : Graph V) : Prop :=
  ∀ E ∈ H, ∀ F ∈ H, ∀ G ∈ H, (E ∩ F).Nonempty → (E ∩ G).Nonempty →
    (E ∩ F ⊆ E ∩ G ∨ E ∩ G ⊆ E ∩ F)

theorem ChainOnEdges.smaller (h : ChainOnEdges H) (hs : A ⊆ H) : ChainOnEdges A :=
  fun E he F hf G hg => h E (hs he) F (hs hf) G (hs hg)

theorem Nested.smaller (h : Nested H) (hs : A ⊆ H) : Nested A :=
  fun E he F hf G hg => h E (hs he) F (hs hf) G (hs hg)

theorem Nested.chain (hn : Nested H) : ChainOnEdges H :=
  fun E he F hf G hg ht hu => hn E he F hf G hg
    (card_pos.mp (lt_trans Nat.one_pos ht)) (card_pos.mp (lt_trans Nat.one_pos hu))

theorem ChainOnEdges.link (h : ChainOnEdges H) (hv : ∀ E ∈ H, v ∈ E) :
    Nested (spokes H v) := by
  intro E he F hf G hg
  obtain ⟨E,hE,rfl⟩ := mem_image.mp he
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
  obtain ⟨G,hG,rfl⟩ := mem_image.mp hg
  have he (F : Finset V) : E.erase v ∩ F.erase v = (E ∩ F).erase v := by ext; simp; tauto
  rw [he,he]
  intro h₁ h₂
  have hh (F : Finset V) (hf : F ∈ H) (hs : ((E ∩ F).erase v).Nonempty) :
      1 < (E ∩ F).card := by
    have hc := card_pos.mpr hs
    rw [card_erase_of_mem (mem_inter.mpr ⟨hv _ hE,hv _ hf⟩)] at hc
    omega
  exact (h E hE F hF G hG (hh F hF h₁) (hh G hG h₂)).imp
    (erase_subset_erase _) (erase_subset_erase _)

theorem Nested.separate (hn : Nested H) (he : E ∈ H) (he' : E.Nonempty) :
    ∃ v ∈ E, ∀ F ∈ H, v ∈ F → ∀ G ∈ H, v ∉ G → Disjoint F G := by
  let D := H.filter fun F => (E ∩ F).Nonempty
  have hd : D.Nonempty := ⟨E,mem_filter.mpr ⟨he,by simpa⟩⟩
  obtain ⟨F,hf,hs⟩ := exists_min_image D (fun T => (E ∩ T).card) hd
  obtain ⟨hm,hf⟩ := mem_filter.mp hf
  obtain ⟨v,hv⟩ := hf
  obtain ⟨hvE,hvF⟩ := mem_inter.mp hv
  have h₁ (G) (hg : G ∈ H) (ho : (E ∩ G).Nonempty) : v ∈ G := by
    have hsub : E ∩ F ⊆ E ∩ G := by
      rcases hn E he F hm G hg ⟨v,hv⟩ ho with h|h
      · exact h
      exact (eq_of_subset_of_card_le h (hs _ (mem_filter.mpr ⟨hg,ho⟩))).symm.subset
    exact (mem_inter.mp (hsub hv)).2
  refine ⟨v,hvE,?_⟩
  intro Y hy hvy G hg hvg
  refine disjoint_left.mpr fun w hw hw' => ?_
  have hve := mem_inter.mpr (show v ∈ Y ∧ v ∈ E from ⟨hvy,hvE⟩)
  have hwg := mem_inter.mpr (show w ∈ Y ∧ w ∈ G from ⟨hw,hw'⟩)
  rcases hn Y hy E he G hg ⟨v,hve⟩ ⟨w,hwg⟩ with h|h
  · exact hvg (mem_inter.mp (h hve)).2
  · exact hvg (h₁ G hg ⟨w,mem_inter.mpr ⟨(mem_inter.mp (h hwg)).2,hw'⟩⟩)

end Shadow

end
end Flagship.Containers.Routing
