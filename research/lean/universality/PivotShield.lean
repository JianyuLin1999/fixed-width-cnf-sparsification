import PivotForce

/-!
# The exact event lost on adding a prescribed set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}


def shield (A : ι → Finset V) (L : Finset ι) (X : Finset V) : ℝ :=
  mark (∀ i ∈ L, ¬ A i ⊆ X)

def neighbors (A : ι → Finset V) (L : Finset ι) (E : Finset V) :=
  L.filter (fun i => (A i ∩ E).Nonempty)

def boost (A : ι → Finset V) (L : Finset ι) (E : Finset V) (p : ℝ) :=
  ∑ i ∈ neighbors A L E, p^(A i \ E).card

omit [DecidableEq ι] [DecidableEq V] in
theorem shield_anti (A : ι → Finset V) (L : Finset ι) :
    Antitone (shield A L) := by
  intro X Y h
  exact mark_order fun hY i hi he => hY i hi (he.trans h)

theorem shield_drop (A : ι → Finset V) (L : Finset ι) (o : ι) (X : Finset V) :
    shield A L X = shield A (insert o L) X + mark (A o ⊆ X) * shield A L X := by
  by_cases h : A o ⊆ X <;> simp [shield,h]

omit [DecidableEq ι] in
theorem force_loss (A : ι → Finset V) (L : Finset ι) (E X : Finset V) :
    shield A L X ≤ shield A L (E ∪ X) +
      ∑ i ∈ neighbors A L E, mark (A i \ E ⊆ X) * shield A L X := by
  have hn (i) (_ : i ∈ neighbors A L E) :
      0 ≤ mark (A i \ E ⊆ X) * shield A L X := mul_nonneg (mark_nonneg _) (mark_nonneg _)
  by_cases hx : ∀ i ∈ L, ¬A i ⊆ X
  · by_cases hh : ∀ i ∈ L, ¬A i ⊆ E ∪ X
    · exact le_add_of_le_of_nonneg (by simp only [shield,mark_true hh];exact mark_upper _)
        (sum_nonneg hn)
    push Not at hh
    obtain ⟨i,hi,hs⟩ := hh
    obtain ⟨v,hv,hv'⟩ := not_subset.mp (hx i hi)
    have ht : i ∈ neighbors A L E := mem_filter.mpr ⟨hi,v,mem_inter.mpr
      ⟨hv,(mem_union.mp (hs hv)).resolve_right hv'⟩⟩
    have ha : A i \ E ⊆ X := fun _ hu =>
      (mem_union.mp (hs (mem_sdiff.mp hu).1)).resolve_left (mem_sdiff.mp hu).2
    refine le_add_of_nonneg_of_le (mark_nonneg _) (le_trans ?_ (single_le_sum hn ht))
    rw [mark_true ha,one_mul]
  conv_lhs => rw [shield,mark_false hx]
  exact add_nonneg (mark_nonneg _) (sum_nonneg hn)

end
end Flagship.Containers.Routing.Universality.Pivot
