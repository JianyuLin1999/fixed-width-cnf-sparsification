import RoundMaximum
import RoundDisjoint
import RoundNumerics

/-!
# Counting minimal dense traces by optimizing a coloring
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem total_nonpos (hb : ∀ S ∈ A, 0 ≤ b S)
    (hm : ∀ g : V → V, ∑ T ∈ C, score k n T g ≤ ∑ T ∈ C, score k n T f) :
    ∑ T ∈ C, totalChange k n A b T f ≤ 0 := by
  unfold totalChange
  rw [sum_comm]
  apply sum_nonpos
  intro S h
  rw [←mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (hb S h) (maximal_moves hm S)

/-- For each size the count is linear in the total weight. The bases depend
only on the largest test size, even when the sets being counted are larger. -/
theorem count [Fintype V] (hk : 0 < k) (hn : 0 < n) (hb : ∀ S ∈ A, 0 ≤ b S)
    (hs : ∀ S ∈ A, S.card ≤ k) (ht : ∀ T ∈ C, Critical A b T)
    (hc : ∀ T ∈ C, T.card = n) :
    (C.card:ℝ) ≤ scale k ^ n * ∑ S ∈ A, b S := by
  obtain ⟨f,hm⟩ := best C k n
  have hi : (C.card:ℝ) * level k n n ≤ ∑ T ∈ C, score k n T f := by
    refine le_trans (le_of_eq ?_) (hm id)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun T h => by simp [score,identifier T,hc T h]
  have h := sum_le_sum (s:=C) (fun T h => movement (ht T h) hb (hc T h) hk hs f)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at h
  apply scaled hk hn (Nat.cast_nonneg _) (sum_nonneg hb)
  exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)).trans
    (h.trans (add_le_of_nonpos_of_le (total_nonpos hb hm)
      (mul_le_mul_of_nonneg_left (extras hb hs C f) (by positivity))))

end
end Flagship.Containers.Routing.Rounding
