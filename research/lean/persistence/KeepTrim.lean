import KeepGraph

/-!
# Deleting redundant edges preserves both quantities
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem legal_trimmed (H : Graph V) : Legal (trim H) = Legal H := by
  funext Z
  exact propext ⟨fun h E he hs => by
    obtain ⟨F,hf,ht⟩ := trim_cover H E he
    exact h F hf (ht.trans hs),fun h E he => h E (trim_subset H he)⟩

theorem core_trimmed (H : Graph V) (Z : Finset V) : core (trim H) Z = core H Z := by
  ext v
  by_cases hv : v ∈ Z
  · by_cases hz : Legal H Z
    · have ht : Legal (trim H) Z := by rwa [legal_trimmed]
      exact iff_of_false (fun h => (mem_filter.mp h).2.1 ht) (fun h => (mem_filter.mp h).2.1 hz)
    rw [pivotal hv (by rwa [legal_trimmed] : ¬Legal (trim H) Z),pivotal hv hz,legal_trimmed]
  exact iff_of_false (fun h => hv (core_sub _ _ h)) (fun h => hv (core_sub _ _ h))

theorem gap_trimmed (hb : Based H W) (z p w : V → ℝ) :
    gap (trim H) W z p w = gap H W z p w := by
  have ht : Based (trim H) W := fun E he => hb E (trim_subset H he)
  rw [loss hb,loss ht]
  simp only [miss,failures,spare,core_trimmed,legal_trimmed]

theorem cubic_trimmed (H : Graph V) (W : Finset V) (z p w : V → ℝ) :
    cubic (trim H) W z p w = cubic H W z p w := by
  rw [leading,leading]
  have he : fan (trim H) = fan H := by
    funext U Y R
    simp only [fan,blocked,legal_trimmed]
  simp only [layer,transform,he,pivots,legal_trimmed]

end
end Flagship.Containers.Routing.Persistence
