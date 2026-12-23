import SoftCodegree
import DegreeSections

/-!
# Long-edge codegrees after accepting a fingerprint
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem long_sections (H : Graph V) (m : ℕ) (S W P : Finset V) :
    above (beyond (trim (residual H S W)) m) P ⊆
      (above (beyond (trim H) m) P).image (fun E => E \ S) := by
  intro E he
  obtain ⟨hl,hp⟩ := mem_filter.mp he
  obtain ⟨ht,hn⟩ := mem_filter.mp hl
  obtain ⟨F,hf,rfl⟩ := mem_image.mp (trim_subset _ ht)
  obtain ⟨hF,hh⟩ := mem_filter.mp hf
  obtain ⟨G,hg,hGF⟩ := trim_cover H F hF
  have hm : G \ S ∈ residual H S W :=
    mem_image_of_mem (fun J => J \ S) (show G ∈ induced H (S ∪ W) from
      mem_filter.mpr ⟨trim_subset H hg,hGF.trans hh⟩)
  have heq := (mem_filter.mp ht).2 _ hm (sdiff_subset_sdiff hGF Subset.rfl)
  rw [←heq] at hn hp
  have hn' := lt_of_lt_of_le hn (card_le_card (sdiff_subset : G \ S ⊆ G))
  exact mem_image.mpr ⟨G,mem_filter.mpr
    ⟨mem_filter.mpr ⟨hg,hn'⟩,hp.trans sdiff_subset⟩,heq⟩

theorem Pairs.section (hd : Pairs (trim H) m) (S W : Finset V) :
    Pairs (trim (residual H S W)) m := fun P hp =>
  (card_le_card (long_sections H m S W P)).trans (card_image_le.trans (hd P hp))

/-- To check the condition it is enough to consider sets of exactly two vertices. -/
theorem of_pair (hd : ∀ P : Finset V, P.card = 2 →
    (above (beyond H m) P).card ≤ m^(2*m)) : Pairs H m := by
  intro S hs
  obtain ⟨P,hp,h⟩ := exists_subset_card_eq hs
  refine le_trans (card_le_card ?_) (hd P h)
  intro E he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h₁,hp.trans h₂⟩

end
end Flagship.Containers.Routing.Soft
