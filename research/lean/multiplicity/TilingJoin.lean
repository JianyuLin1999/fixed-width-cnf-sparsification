import TilingFive
import TilingOptima

/-!
# Combining the three- and five-block partitions
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}

theorem combined (t : ℕ) : Tiled t 4 (2*t/5) := by
  have h := (five.1.times (t/5)).plus (three.1.general (t%5))
  rw [Nat.div_add_mod] at h
  rwa [show 2*(t/5)+1*(t%5/3) = 2*t/5 by omega] at h

theorem improved (t : ℕ) : t*4-2*t/5 ∈ budgets t 4 :=
  feasible (combined t).partition

theorem precise : IsLeast (budgets 5 4) 18 ∧ IsLeast (budgets 8 4) 29 ∧
    IsLeast (budgets 10 4) 36 ∧ IsLeast (budgets 15 4) 54 := by
  exact ⟨least_of_power (improved 5) (by decide) (by decide),
    least_of_power (improved 8) (by decide) (by decide),
    least_of_power (improved 10) (by decide) (by decide),
    least_of_power (improved 15) (by decide) (by decide)⟩

end
end Flagship.Binary.Multiplicity.Boxes
