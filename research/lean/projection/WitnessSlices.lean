import RuleSlices

/-!
# A shared support budget across every assignment to the existential variables
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


open Flagship.Projected
variable {A : Type} [Fintype V] [Fintype A]

def exposed (F : CNF (V ⊕ A)) := (supports F).image (Cube.restrict Sum.inl)

def project (F : CNF (V ⊕ A)) :=
  univ.filter fun Z : Finset V => bits Z ∈ Proj F

theorem support_cost (F : CNF X) : (supports F).card ≤ F.card := card_image_le

omit [Fintype A] in
theorem exposure_le (F : CNF (V ⊕ A)) : (exposed F).card ≤ F.card :=
  card_image_le.trans (support_cost F)

theorem split_bits (Z : Finset V) (b : Finset A) :
    bits ((split V A).symm (Z,b)) = Sum.elim (bits Z) (bits b) := by
  funext x
  cases x <;> simp [bits,split]

theorem project_split (F : CNF (V ⊕ A)) :
    project F = univ.biUnion fun b => fiber (split V A).symm b (models F) := by
  ext Z
  rw [project,mem_filter]
  simp only [mem_univ,true_and,Proj,Set.mem_ofPred_eq,
    mem_biUnion,fiber_iff,mem_models,split_bits]
  constructor
  · rintro ⟨y,h⟩
    have hy : bits (univ.filter fun i => y i = false) = y := by
      funext i
      cases he : y i <;> simp [bits,he]
    exact ⟨_,by rwa [hy]⟩
  exact fun ⟨b,h⟩ => ⟨_,h⟩

theorem project_rules (F : CNF (V ⊕ A)) (b : Finset A) :
    Controlled (exposed F) (fiber (split V A).symm b (models F)) :=
  freeze_right (controlled F) b

end
end Robust.Explicit
