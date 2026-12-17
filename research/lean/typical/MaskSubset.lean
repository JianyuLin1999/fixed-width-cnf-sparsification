import Tables

/-!
# Restrict a covering design to an arbitrary universe
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter
open scoped Classical Topology
noncomputable section
variable {n p t j M : ℕ} {U X : Point n}

def Covers (U : Point n) (j t M : ℕ) : Prop :=
  ∃ A : Finset (Point n), A.card ≤ M ∧ (∀ a ∈ A, a ⊆ U ∧ a.card ≤ t) ∧
    ∀ X ⊆ U, X.card ≤ j → ∃ a ∈ A, X ⊆ a

theorem cover_full (ht : U.card ≤ t) (j : ℕ) : Covers U j t 1 := by
  exact ⟨{U},by simp,by simp [ht],fun _ hx _ => ⟨U,mem_singleton_self _,hx⟩⟩

theorem restrict_design (hd : Designed p j t M) (hp : U.card ≤ p) : Covers U j t M := by
  obtain ⟨A,hA,hM,h⟩ := design hd.1 hd.2.1 hd.2.2
  have hc : Fintype.card ↥U ≤ Fintype.card (Fin p) := by simpa using hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f := fun a : Point p => U.attach.filter (fun v => e v ∈ a)
  let g := fun a => (f a).image Subtype.val
  refine ⟨A.image g,card_image_le.trans hM,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    constructor
    · intro v hv
      obtain ⟨w,_,rfl⟩ := mem_image.mp hv
      exact w.property
    rw [← mem_masks.mp (hA hb)]
    exact card_image_le.trans (card_le_card_of_injOn e
      (fun _ hv => (mem_filter.mp hv).2) e.injective.injOn)
  intro X hx hj
  let r := fun v : ↥X => e ⟨v.val,hx v.property⟩
  have hu : (X.attach.image r).card ≤ j := card_image_le.trans (by simpa using hj)
  obtain ⟨b,hb,hbs⟩ := h _ hu
  refine ⟨g b,mem_image_of_mem _ hb,?_⟩
  intro v hv
  exact mem_image.mpr ⟨⟨v,hx hv⟩,mem_filter.mpr ⟨mem_attach _ _,
    hbs (mem_image_of_mem r (mem_attach _ (⟨v,hv⟩ : ↥X)))⟩,rfl⟩

end
end Typical.Tables
