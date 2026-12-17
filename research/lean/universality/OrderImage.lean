import OrderEarly

/-!
# Transport of a uniform ordering under injective relabelling
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

theorem Run.lift {Y : Finset U} {D : Finset (Finset U)} {g : V → U}
    (h : Run Y D) (hg : Injective g) (hw : W.image g = Y) :
    ∃ P, Run W P ∧ send g P = D := by
  induction h generalizing W with
  | empty =>
    have he : W = ∅ := image_eq_empty.mp hw
    subst W
    exact ⟨_,.empty,by simp [send]⟩
  | @grow Y R u hp hu ih =>
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hw.symm.subset (mem_insert_self u Y))
    have hx : (W.erase v).image g = Y := by
      rw [image_erase hg,hw,erase_insert hu]
    obtain ⟨P,hP,hg'⟩ := ih hx
    refine ⟨insert W P,?_,?_⟩
    · simpa only [insert_erase hv] using hP.grow (notMem_erase v W)
    rw [send,image_insert,hw]
    exact congrArg (insert _) hg'

theorem mean_image {g : V → U} (hg : Injective g) (W : Finset V)
    (f : Finset (Finset U) → ℝ) :
    mean (W.image g) f = mean W (fun P => f (send g P)) := by
  have he : paths (W.image g) = (paths W).image (send g) := by
    ext Q
    rw [mem_image,belongs]
    simp only [belongs]
    exact ⟨fun h => h.lift hg rfl,fun ⟨P,hP,e⟩ => e ▸ hP.rename g hg⟩
  have hi : Injective (send g) := image_injective (image_injective hg)
  rw [mean,mean,he,card_image_of_injective _ hi,sum_image hi.injOn]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
