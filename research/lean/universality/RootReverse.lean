import RootRound

/-!
# Reverse greedy assembly across disjoint reservoirs
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

structure Envelop (H G : Host n) (X Y U W : Finset (Fin n)) (K D : ℕ) (ω p : ℝ)
    (B₁ : Finset (Patch n)) : Prop where
  roster : Roster H G X Y K D ω p B₁
  roots : B₁.image Patch.root ⊆ U
  cover : U ⊆ B₁.biUnion Patch.site
  fill : ∀ b ∈ B₁, b.tail ⊆ W

theorem Batch.combine (hb : Batch H G X Y U T K D ω p B₁)
    (he : Envelop H G X (Y ∪ B₁.biUnion Patch.zone) (U \ B₁.image Patch.root) W K D ω p B₂)
    (hd : Disjoint T W) :
    ∃ B : Finset (Patch n), Envelop H G X Y U (T ∪ W) K D ω p B := by
  let A := B₁.filter fun b => b.root ∉ B₂.biUnion Patch.site
  have ha : A ⊆ B₁ := filter_subset ..
  have h₁ := hb.roster.sub ha Subset.rfl
  have h₂ := he.roster.sub Subset.rfl
    (union_subset_union (Subset.refl Y) (biUnion_subset_biUnion_of_subset_left Patch.zone ha))
  have h₃ : Disjoint (A.biUnion Patch.site) (B₂.biUnion Patch.site) := by
    refine disjoint_left.mpr fun v hv h => ?_
    obtain ⟨b,hb',he'⟩ := mem_biUnion.mp hv
    rcases b.by_root he' with rfl|ht
    · exact ((mem_filter.mp hb').2 h).elim
    obtain ⟨c,hc,hv'⟩ := mem_biUnion.mp h
    have ht' := mem_sdiff.mp (hb.fill b (ha hb') ht)
    rcases c.by_root hv' with rfl|hw
    · exact (ht'.2 (mem_sdiff.mp (he.roots (mem_image_of_mem _ hc))).1).elim
    exact (disjoint_left.mp hd ht'.1 (he.fill c hc hw)).elim
  refine ⟨_,⟨h₁.join h₂ h₃,?_,?_,?_⟩⟩
  · rw [image_union]
    exact union_subset ((image_subset_image ha).trans hb.roots) (he.roots.trans sdiff_subset)
  · rw [union_biUnion]
    intro v hv
    by_cases h : v ∈ B₂.biUnion Patch.site
    · exact mem_union_right _ h
    have h' : v ∈ B₁.image Patch.root := by
      by_contra h'
      exact h (he.cover (mem_sdiff.mpr ⟨hv,h'⟩))
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h'
    exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb',h⟩,(hb.roster.valid b hb').placed⟩)
  intro b h
  rcases mem_union.mp h with h|h
  · exact (hb.fill _ (ha h)).trans (sdiff_subset.trans subset_union_left)
  exact (he.fill _ h).trans subset_union_right

end
end Flagship.Containers.Routing.Universality.Pivot
