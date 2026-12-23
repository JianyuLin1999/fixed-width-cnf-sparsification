import RoundTrace

/-!
# Merging two colors
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

/-- A union of whole color classes. -/
def Pure (T : Finset V) (f : V → V) :=
  ∀ u ∈ T, ∀ v, f v = f u → v ∈ T

def join (f : V → V) (u v : V) : V → V :=
  fun z => if f z = f u then f v else f z

theorem inside (ht : Pure T f) (hu : u ∈ T) (hv : v ∈ T) :
    Pure T (join f u v) := by
  intro x hx y hy
  unfold join at hy
  split at hy <;> rename_i h
  · exact ht u hu _ h
  split at hy <;> first | exact ht x hx _ hy | exact ht v hv _ hy

theorem outside (ht : Pure T f) (hu : u ∉ T) (hv : v ∉ T) :
    Pure T (join f u v) ∧ T.image (join f u v) = T.image f := by
  have he : ∀ x ∈ T, join f u v x = f x := fun x hx =>
    if_neg (fun h => hu (ht x hx _ h.symm))
  refine ⟨?_,image_congr he⟩
  intro x hx y hy
  rw [he x hx] at hy
  unfold join at hy
  split at hy
  · exact (hv (ht x hx _ hy)).elim
  exact ht x hx _ hy

theorem shorter (hu : u ∈ T) (hv : v ∈ T) (hne : f u ≠ f v) :
    (T.image (join f u v)).card + 1 = (T.image f).card := by
  have he : T.image (join f u v) = (T.image f).erase (f u) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      unfold join
      split
      · exact mem_erase.mpr ⟨Ne.symm hne,mem_image_of_mem _ hv⟩
      exact mem_erase.mpr ⟨by assumption,mem_image_of_mem _ hx⟩
    · intro hz
      obtain ⟨h,hz⟩ := mem_erase.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x,hx,if_neg h⟩
  rw [he,card_erase_add_one (mem_image_of_mem f hu)]

omit [DecidableEq V] in
theorem identifier (T : Finset V) : Pure T id := by
  intro u hu v hv
  rwa [show v = u from hv]

end
end Flagship.Containers.Routing.Rounding
