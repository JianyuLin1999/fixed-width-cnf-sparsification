import WalkCandidate

/-!
# The probability that no center works
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


namespace Gates
variable {j : ℕ} {i : Fin n}

def region (k : ℕ) (i : Fin n) := insert (center k i) (garden k i)

theorem support {v : Site n k} (hv : v ∈ region k i) : v.1 = i := by
  rcases mem_insert.mp hv with h|h
  · rw [h];rfl
  obtain ⟨u,-,hu⟩ := mem_biUnion.mp h
  obtain ⟨z,-,rfl⟩ := mem_image.mp hu
  rfl

theorem regions (k : ℕ) (i p : Fin n) (h : i ≠ p) :
    Disjoint (region k i) (region k p) :=
  disjoint_left.mpr (fun _ hi hp => h ((support hi).symm.trans (support hp)))

theorem bad_local (k j : ℕ) (i : Fin n) :
    localTo (region k i) (bad j i) := by
  intro b d h
  have hl : (∏ u : Fin k, lossFlag i u b) = ∏ u : Fin k, lossFlag i u d :=
    local_product univ (loss_local i) b d (fun _ hv => h _ (mem_insert_of_mem hv))
  rw [bad_formula,bad_formula,h _ (mem_insert_self _ _),hl]

theorem no_center (m n k j : ℕ) :
    avg m (fun b : Site n k → ℕ => ∏ i : Fin n, bad j i b) =
      (1 - success m n k j)^n := by
  rw [avg_product univ (regions k) (bad_local k j)
    (fun _ => 1 - success m n k j) (bad_mean m n k j),prod_const,card_univ,Fintype.card_fin]

end Gates

end
end Flagship.Containers.Routing.Half.Walk
