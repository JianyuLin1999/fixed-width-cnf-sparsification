import LocalUniform

/-!
# Bijections for disjoint rows and two-sided systems
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

variable [Fintype V] [Fintype W] [Fintype I]

def split (V W : Type) [Fintype V] [Fintype W] :
    Finset (V ⊕ W) ≃ Finset V × Finset W where
  toFun Z := (restrict Sum.inl Z,restrict Sum.inr Z)
  invFun p := univ.filter fun z => Sum.elim (· ∈ p.1) (· ∈ p.2) z
  left_inv Z := by
    ext x
    cases x <;> simp
  right_inv p := by
    apply Prod.ext <;> ext <;> simp

def byRows (I V : Type) [Fintype I] [Fintype V] :
    Finset (I × V) ≃ (I → Finset V) where
  toFun Z := fun i => restrict (Prod.mk i) Z
  invFun p := univ.filter fun z => z.2 ∈ p z.1
  left_inv Z := by ext ⟨i,a⟩; simp
  right_inv p := by funext i; ext; simp

abbrev Joint (I V W : Type) := (I × V) ⊕ (I × W)

def leftMap (W : Type) (i : I) (a : V) : Joint I V W := .inl (i,a)
def rightMap (V : Type) (i : I) (a : W) : Joint I V W := .inr (i,a)

omit [Fintype I] [Fintype V] [Fintype W] in
theorem left_inj (i : I) : Function.Injective (leftMap (V:=V) W i) :=
  fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

omit [Fintype I] [Fintype V] [Fintype W] in
theorem right_inj (i : I) : Function.Injective (rightMap (W:=W) V i) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

def divide (I V W : Type) [Fintype I] [Fintype V] [Fintype W] :
    Finset (Joint I V W) ≃ (I → Finset V) × (I → Finset W) :=
  (split _ _).trans ((byRows I V).prodCongr (byRows I W))

theorem left_divide (Z : Finset (Joint I V W)) (i : I) :
    (divide I V W Z).1 i = restrict (leftMap W i) Z := by
  change restrict (Prod.mk i) (restrict Sum.inl Z) = _
  ext
  simp [leftMap]

theorem right_divide (Z : Finset (Joint I V W)) (i : I) :
    (divide I V W Z).2 i = restrict (rightMap V i) Z := by
  change restrict (Prod.mk i) (restrict Sum.inr Z) = _
  ext
  simp [rightMap]

omit [Fintype V] [Fintype W] [Fintype I] in
theorem combined (U : Finset V) (T : Finset W) (i j : I) :
    (U.image (leftMap W i) ∪ T.image (rightMap V j)).card = U.card+T.card := by
  have hd : Disjoint (U.image (leftMap W i)) (T.image (rightMap V j)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,he⟩ := mem_image.mp hb
    contradiction
  rw [card_union_of_disjoint hd,card_image_of_injective _ (left_inj _),
    card_image_of_injective _ (right_inj _)]

end
end Robust.Cube
