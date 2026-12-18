import BistarMinimum
import TilingProducts

/-!
# Transport and concatenate signed formulas on disjoint blocks
-/
namespace Flagship.Binary.Stars.Repetition
open Finset Function Rate Multiplicity
open scoped Classical
noncomputable section
variable {n m k b t u s r i j : ℕ} {G : CNF n} {A : Assignment n}
variable {F : Fin i → CNF (t*b)} {H : Fin j → CNF (u*b)}
local notation "place" => Multiplicity.pos

def onBits (f : Fin n → Fin m) (G : CNF n) : CNF m :=
  G.image fun c => c.image fun l => (f l.1,l.2)

theorem onBits_ok (f : Fin n → Fin m) (G : CNF n) (A : Assignment m) :
    A ∈ sol (onBits f G) ↔ A ∘ f ∈ sol G := by
  constructor
  · intro h c hc
    obtain ⟨l,hl,he⟩ := h _ (mem_image_of_mem _ hc)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    exact ⟨z,hz,he⟩
  intro h c hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl,he⟩ := h z hz
  exact ⟨_,mem_image_of_mem _ hl,he⟩

theorem onBits_width (f : Fin n → Fin m) (h : width 2 G) : width 2 (onBits f G) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  exact card_image_le.trans (h z hz)

def extend (z : Fin t → Fin u) (j : Fin (t*b)) : Fin (u*b) :=
  let i := finProdFinEquiv.symm j
  place (z i.1) i.2

@[simp] theorem place_extend (z : Fin t → Fin u) (i : Fin t) (a : Fin b) :
    extend z (place i a) = place (z i) a := by simp [extend,Multiplicity.pos]

theorem inside (z : Fin t → Fin u) {A : Assignment (u*b)} (ha : A ∈ sol (blocks u b)) :
    A ∘ extend (b:=b) z ∈ sol (blocks t b) := by
  apply at_most.mpr
  intro i a d h₁ h₂
  simp only [comp_apply, place_extend] at h₁ h₂
  exact at_most.mp ha _ _ _ h₁ h₂

def merge (F : Fin i → CNF (t*b)) (H : Fin j → CNF (u*b)) (x : Fin i × Fin j) :
    CNF ((t+u)*b) := onBits (extend (Fin.castAdd u)) (F x.1) ∪
    onBits (extend (Fin.natAdd t)) (H x.2)

theorem merge_test {x : Fin i × Fin j} {B : Assignment ((t+u)*b)} :
    B ∈ sol (merge F H x) ↔ B ∘ extend (Fin.castAdd u) ∈ sol (F x.1) ∧
      B ∘ extend (Fin.natAdd t) ∈ sol (H x.2) := by
  rw [←onBits_ok,←onBits_ok]
  simp only [merge,sol,Set.mem_ofPred_eq,forall_mem_union]

end
end Flagship.Binary.Stars.Repetition
