import WordGap

/-!
# A boundary pair and a rainbow transversal
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {A : Finset (ι → J)}

theorem connected {x y : ι → J} (hx : x ∉ A) (hy : y ∈ A) :
    ∃ u ∉ A, ∃ v ∈ A, ∃ i : ι, ∀ l, l ≠ i → v l = u l := by
  by_contra! hf
  have travel (B : Finset ι) : (fun i => if i ∈ B then y i else x i) ∉ A := by
    induction B using Finset.induction_on with
    | empty => simpa using hx
    | @insert i B _ ih =>
      intro h
      obtain ⟨l,hl,hl'⟩ := hf _ ih _ h i
      simp [hl] at hl'
  simpa [hy] using travel univ

variable [AddGroup J]

def batchAt (x : ι → J) (j : J) : ι → J := x + fun _ => j

theorem exact_block (x : ι → J) :
    holes (univ.image (batchAt x)) = ∅ := by
  apply hit_all.mpr
  rintro ⟨i,b⟩
  exact ⟨_,mem_image_of_mem (batchAt x) (mem_univ (-x i+b)),add_neg_cancel_left _ _⟩

def shiftBack (p : (ι → J) × J) : ι → J := p.1 - fun _ => p.2

theorem partition (h : ∀ x, ¬ univ.image (batchAt x) ⊆ A)
    (hn : Fintype.card J * (univ \ A).card ≤ Fintype.card (ι → J)) :
    Set.InjOn (shiftBack (ι:=ι) (J:=J)) ↑((univ \ A) ×ˢ (univ : Finset J)) := by
  apply card_image_iff.mp
  refine le_antisymm card_image_le ?_
  have he : (((univ \ A) ×ˢ (univ : Finset J)).image shiftBack) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨y,hy,hy'⟩ := not_subset.mp (h x)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(batchAt x j,j),mem_product.mpr ⟨mem_sdiff.mpr
      ⟨mem_univ _,hy'⟩,mem_univ _⟩,?_⟩
    simp [batchAt,shiftBack]
  rwa [he,card_univ,card_product,card_univ,mul_comm]

theorem all_other (h : ∀ x, ¬ univ.image (batchAt x) ⊆ A)
    (hn : Fintype.card J * (univ \ A).card ≤ Fintype.card (ι → J))
    {u : ι → J} (hu : u ∉ A) {j : J} (hj : j ≠ 0) : batchAt u j ∈ A := by
  by_contra hz
  let S := (univ \ A) ×ˢ (univ : Finset J)
  have h₁ : (u,0) ∈ S := by simp [S,hu]
  have h₂ : (batchAt u j,j) ∈ S := by simp [S,hz]
  have he : shiftBack (batchAt u j,j) = shiftBack (u,0) := by
    ext; simp [shiftBack,batchAt]
  exact hj (Prod.ext_iff.mp (partition h hn h₂ h₁ he)).2

end
end Flagship.Containers.Routing.Sprinkle.Words
