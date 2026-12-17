import CrossGraph

/-!
# A finite alphabet with two labels through each point
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}


abbrev Letter (B : Type) := Σ a : B, {b : B // b ≠ a}
abbrev Board (I B : Type) := I → Letter B

def labels (x : Letter B) : Finset B := {x.1,x.2.1}
def flip (x : Letter B) : Letter B := ⟨x.2.1,x.1,x.2.2.symm⟩
def symbol (h : a ≠ b) : Letter B := ⟨a,b,h.symm⟩

theorem labels_two (x : Letter B) : (labels x).card = 2 :=
  card_pair x.2.2.symm

omit [DecidableEq B] in
theorem flip_diff (x : Letter B) : flip x ≠ x := fun h =>
  x.2.2 (congrArg Sigma.fst h)

theorem turns (x : Letter B) : labels (flip x) = labels x := by
  simp [labels,flip,pair_comm]

theorem fixed (h : a ≠ b) : labels (symbol h) = {a,b} := rfl

theorem either_way {x : Letter B} (h : a ≠ b) (ha : a ∈ labels x)
    (hb : b ∈ labels x) : x = symbol h ∨ x = flip (symbol h) := by
  rcases x with ⟨u,v,hv⟩
  simp only [labels,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · exact Or.inl rfl
  · exact Or.inr rfl
  · contradiction

variable [Fintype B]

def tile (a : B) := univ.filter (fun x : Letter B => a ∈ labels x)

theorem population (a : B) : Fintype.card {b : B // b ≠ a} = Fintype.card B - 1 := by
  rw [Fintype.card_subtype_compl (fun b => b = a), Fintype.card_subtype_eq]

theorem tile_card (a : B) : (tile a).card = 2*(Fintype.card B - 1) := by
  let U := (univ : Finset {b : B // b ≠ a})
  let f : {b : B // b ≠ a} → Letter B := fun b => ⟨a,b⟩
  let g : {b : B // b ≠ a} → Letter B := fun b => flip (f b)
  have e : tile a = U.image f ∪ U.image g := by
    ext x
    constructor
    · intro h
      rcases x with ⟨u,v,hv⟩
      have h' := (mem_filter.mp h).2
      simp only [labels,mem_insert,mem_singleton] at h'
      rcases h' with rfl|rfl
      · exact mem_union_left _ (mem_image.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨⟨u,hv.symm⟩,mem_univ _,rfl⟩)
    · intro h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp h with h|h
      · obtain ⟨b,_,rfl⟩ := mem_image.mp h
        exact mem_insert_self _ _
      · obtain ⟨b,_,rfl⟩ := mem_image.mp h
        rw [show g b = flip (f b) by rfl,turns]
        exact mem_insert_self _ _
  have hd : Disjoint (U.image f) (U.image g) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,h⟩ := mem_image.mp hx'
    exact c.2 (congrArg Sigma.fst h)
  have hf : Injective f := by
    intro b c h
    exact Subtype.ext (congrArg (fun x : Letter B => x.2.1) h)
  have hg : Injective g := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)
  rw [e,card_union_of_disjoint hd,card_image_of_injective _ hf,card_image_of_injective _ hg]
  simp [U,two_mul]

end
end Flagship.Containers.Routing.Cross.Axis
