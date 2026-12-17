import UniformEntropy

/-!
# The binary unique model retains the original clause count
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
open ProjectedDictionary

def support (x : Edge n k → Bool) := univ.filter fun e => x e = true

theorem support_card (x : Edge n k → Bool) : (formula x).card = (support x).card := by
  have hi : Injective (fun e : Edge n k => e.val.image fun i => (i,true)) := by
    intro e f h
    apply Subtype.ext
    simpa [image_image,Function.comp_def] using congrArg (Finset.image Prod.fst) h
  rw [formula,input,card_image_of_injective _ hi]
  exact congrArg Finset.card (by ext; simp [support,host])

def positiveSet (C : Clause (Fin n)) := (C.filter fun l => l.2 = true).image Prod.fst

theorem unprojected {x : Edge n k → Bool} {F : CNF (Fin n)}
    (he : ∀ y, Sat F y ↔ Sat (formula x) y) :
    (formula x).card ≤ F.card := by
  rw [support_card]
  have h : (support x).image Subtype.val ⊆ F.image positiveSet := by
    intro V hV
    obtain ⟨e,he',rfl⟩ := mem_image.mp hV
    have hn : ¬Sat F (assignment e.val) := by
      rw [he,formula,input_sat,ExactDictionary.read_edge]
      simp [host,(mem_filter.mp he').2]
    unfold Sat at hn
    push Not at hn
    obtain ⟨C,hC,hf⟩ := hn
    have hs : positiveSet C ⊆ e.val := by
      intro i hi
      obtain ⟨⟨i,b⟩,hg,rfl⟩ := mem_image.mp hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
      change b = true at h₂
      simpa [h₂] using hf _ h₁
    have hx : ¬Sat F (assignment (positiveSet C)) := by
      intro hy
      obtain ⟨⟨i,b⟩,hi,ha⟩ := hy C hC
      cases b
      · exact hf _ hi (by simpa [assignment] using hs (by simpa [assignment] using ha))
      exact (assignment_true.mp ha) (mem_image_of_mem Prod.fst
        (mem_filter.mpr ⟨hi,rfl⟩))
    rw [he,exact_meaning] at hx
    push Not at hx
    obtain ⟨a,_,hu⟩ := hx
    have ht : a.val ⊆ positiveSet C := fun i hi => by_contra fun hi' =>
      hu ⟨i,hi,assignment_true.mpr hi'⟩
    have hc : e.val.card ≤ (positiveSet C).card := by
      rw [(mem_powersetCard.mp e.property).2,←(mem_powersetCard.mp a.property).2]
      exact card_le_card ht
    exact mem_image.mpr ⟨C,hC,eq_of_subset_of_card_le hs hc⟩
  have hh := (card_le_card h).trans card_image_le
  rwa [card_image_of_injective _ Subtype.val_injective] at hh

theorem unique_binary {x : Edge n 2 → Bool} {F : CNF (Fin n ⊕ Y)} (hw : Width F 2)
    (hu : Flagship.Projected.Unique F) (he : Proj F = {y | Sat (formula x) y}) :
    (formula x).card ≤ F.card := by
  obtain ⟨G,_,hg,hs⟩ := eliminate_unique hw hu
  rw [he] at hs
  exact (unprojected (F:=G) hs).trans hg

end
end Typical.Boxes
