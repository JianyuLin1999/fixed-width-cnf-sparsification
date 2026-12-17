import DecoderEdges

/-!
# A weighted switch in a family closed under live additions
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


/-- Transport a double sum by merging the disjoint pair and keeping its
second component. This can also be used for distinct source and target families. -/
theorem push {A B : Graph V} {P M : Finset V → Graph V}
    {f g : Finset V → Finset V → ℝ}
    (h : ∀ X ∈ A, ∀ F ∈ P X, Disjoint X F ∧ X ∪ F ∈ B ∧ F ∈ M (X ∪ F))
    (hg : ∀ Y ∈ B, ∀ F ∈ M Y, 0 ≤ g Y F)
    (hp : ∀ X ∈ A, ∀ F ∈ P X, f X F ≤ g (X ∪ F) F) :
    ∑ X ∈ A, ∑ F ∈ P X, f X F ≤ ∑ Y ∈ B, ∑ F ∈ M Y, g Y F := by
  let S := A.sigma (α := fun _ => Finset V) P
  let T := B.sigma (α := fun _ => Finset V) M
  let j : (Σ _ : Finset V, Finset V) → (Σ _ : Finset V, Finset V) :=
    fun a => ⟨a.1 ∪ a.2,a.2⟩
  let back : (Σ _ : Finset V, Finset V) → (Σ _ : Finset V, Finset V) :=
    fun a => ⟨a.1 \ a.2,a.2⟩
  have hl : Set.InjOn j (S : Set _) := by
    have hr : ∀ i ∈ S, back (j i) = i := by
      rintro ⟨X,F⟩ hi
      obtain ⟨hx,hf⟩ := mem_sigma.mp hi
      exact congrArg (fun D => Sigma.mk (β := fun _ : Finset V => Finset V) D F)
        (union_sdiff_cancel_right (h X hx F hf).1)
    intro i hi l hl he
    exact (hr i hi).symm.trans ((congrArg back he).trans (hr l hl))
  have hs : S.image j ⊆ T := by
    intro z hz
    obtain ⟨⟨X,F⟩,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hf⟩ := mem_sigma.mp hi
    exact mem_sigma.mpr (h X hx F hf).2
  rw [sum_sigma' A P f, sum_sigma' B M g]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun z => g z.1 z.2) hs ?_)
  · rw [sum_image hl]
    exact sum_le_sum fun i hi => hp i.1 (mem_sigma.mp hi).1 i.2 (mem_sigma.mp hi).2
  · exact fun i hi _ => hg i.1 (mem_sigma.mp hi).1 i.2 (mem_sigma.mp hi).2

end
end Flagship.Containers.Fragments
