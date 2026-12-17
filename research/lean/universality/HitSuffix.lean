import HitCollateral

/-!
# A single suffix estimate before averaging over paths
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

def deficit (Δ k : ℕ) (B : Host n) (R : Finset (Host n)) :=
  ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G ≤ 0 ∧ ¬almostEvery G (Δ+1) k

theorem gap_aggregate (Δ k : ℕ) (B : Host n) (R : Finset (Host n)) :
    ((layer n k).card:ℝ) * mark (deficit Δ k B R) ≤
      16 * ∑ U ∈ layer n k, mark (gapAfter Δ B R U) := by
  by_cases h : deficit Δ k B R
  · rw [mark_true h,mul_one]
    obtain ⟨G,hg,hb,hc,ha⟩ := h
    exact le_trans (le_of_not_ge ha) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun U _ => mark_order fun h => ⟨G,hg,hb,hc,h⟩) (by norm_num))
  rw [mark_false h,mul_zero]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mark_nonneg _)

theorem deficit_aggregate (hn : 0 < n) (hr : Run (pairs n) R) (B : Host n) (Δ k : ℕ) :
    ((layer n k).card:ℝ) * (mark (deficit Δ k B R) + 16 * (isolatedCount Δ B)) ≤
      16 * ∑ U ∈ layer n k, (mark (gapAfter Δ B R U) + (intact Δ B R U).card) +
      (layer n k).card * ((16 * ↑(Δ+1:ℕ) * ((k:ℝ)/n)) * (isolatedCount Δ B)) := by
  rw [sum_add_distrib]
  linarith only [gap_aggregate Δ k B R,kept_average hn hr B Δ k]

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
