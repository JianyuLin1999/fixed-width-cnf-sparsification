import FragmentCover

/-!
# Mass seen in each trace
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

/-- Nonempty traces on T lying inside U. -/
def traceMass (A : Graph V) (b : Finset V → ℝ) (T U : Finset V) :=
  ∑ S ∈ A, if (S ∩ T).Nonempty ∧ S ∩ T ⊆ U then b S else 0

def touch (A : Graph V) (b : Finset V → ℝ) (T : Finset V) :=
  ∑ S ∈ A, if (S ∩ T).Nonempty then b S else 0

theorem all_traces (A : Graph V) (b : Finset V → ℝ) (T : Finset V) :
    traceMass A b T T = touch A b T := by
  simp [traceMass,touch,inter_subset_right]

/-- A minimal set whose trace mass reaches its size less one half. -/
def Critical (A : Graph V) (b : Finset V → ℝ) (T : Finset V) : Prop :=
  T.Nonempty ∧ (T.card:ℝ) - 1/2 ≤ touch A b T ∧
  ∀ U, U ⊂ T → U.Nonempty → traceMass A b T U ≤ (U.card:ℝ) - 1/2

def fibre (T : Finset V) (f : V → V) (i : V) := T.filter fun v => f v = i

theorem pieces (T : Finset V) (f : V → V) :
    ∑ i ∈ T.image f, ((fibre T f i).card:ℝ) = T.card := by
  have h := sum_card_fiberwise_eq_card_filter T (T.image f) f
  rw [filter_true_of_mem (fun v hv => mem_image_of_mem f hv)] at h
  unfold fibre
  exact_mod_cast h

theorem piece_bounds (hi : i ∈ T.image f) (hl : 2 ≤ (T.image f).card) :
    fibre T f i ⊂ T ∧ (fibre T f i).Nonempty := by
  obtain ⟨v,hv,h⟩ := mem_image.mp hi
  refine ⟨⟨filter_subset ..,fun hs => ?_⟩,v,mem_filter.mpr ⟨hv,h⟩⟩
  have hx : T.image f ⊆ {i} := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact mem_singleton.mpr (mem_filter.mp (hs hu)).2
  have := card_le_card hx
  rw [card_singleton] at this
  omega

/-- The trace contains points of at least two different colors. -/
def splitAt (T : Finset V) (f : V → V) (S : Finset V) :=
  ∃ u ∈ S ∩ T, ∃ v ∈ S ∩ T, f u ≠ f v

def crossing (A : Graph V) (b : Finset V → ℝ) (T : Finset V) (f : V → V) :=
  ∑ S ∈ A, if splitAt T f S then b S else 0

end
end Flagship.Containers.Routing.Rounding
