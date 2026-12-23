import RoundProjection

/-!
# Recovering a projected set from the completed sample
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def within (A : Graph V) (Y : Finset V) := A.filter fun S => S ⊆ Y

theorem seen (hy : T ⊆ Y) (hu : U ⊆ T) (S : Finset V) :
    ((S \ (Y \ T)).Nonempty ∧ S \ (Y \ T) ⊆ U) ↔
    (S ⊆ Y ∧ (S ∩ T).Nonempty ∧ S ∩ T ⊆ U) := by
  have he (hs : S ⊆ Y) : S \ (Y \ T) = S ∩ T := by
    ext v
    by_cases h : v ∈ S
    · simp [h,hs h]
    simp [h]
  constructor
  · intro hx
    have hs : S ⊆ Y := by
      intro v hv
      by_contra h
      exact h (hy (hu (hx.2 (mem_sdiff.mpr ⟨hv,fun hh => h (mem_sdiff.mp hh).1⟩))))
    rw [he hs] at hx
    exact ⟨hs,hx⟩
  · rintro ⟨hs,hx⟩
    rwa [he hs]

theorem project_trace (A : Graph V) (b : Finset V → ℝ) (hy : T ⊆ Y) (hu : U ⊆ T) :
    projected A b (Y \ T) U = traceMass (within A Y) b T U := by
  unfold projected traceMass within
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  simp only [seen hy hu,ite_and]

theorem critical_of_minimal (hy : T ⊆ Y) (ht : minimal A b (Y \ T) T) :
    Critical (within A Y) b T := by
  obtain ⟨⟨hn,h⟩,hm⟩ := ht
  rw [project_trace A b hy Subset.rfl,all_traces] at h
  refine ⟨hn,h,fun U hu hU => ?_⟩
  rw [←project_trace A b hy hu.1]
  exact le_of_not_ge fun he => hm U hu ⟨hU,he⟩

end
end Flagship.Containers.Routing.Rounding
