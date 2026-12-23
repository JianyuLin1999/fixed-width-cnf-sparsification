import RoundCompletion

/-!
# Summing over all sizes including the zero boundary
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem half_sum (m : ℕ) :
    ∑ i ∈ range m, (1/2:ℝ)^(i+1) = 1 - (1/2:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

theorem charged [Fintype V] (hk : 0 < k) (hb : ∀ S ∈ A, 0 ≤ b S)
    (hs : ∀ S ∈ A, S.card ≤ k) (W Y : Finset V) :
    costBack A b k W Y ≤ ∑ S ∈ within A Y, b S := by
  have hm : ∀ T ∈ back A b W Y, T.card ∈ range (W.card + 1) :=
    fun T h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp
      (mem_filter.mp h).1)))
  have hz : ((back A b W Y).filter fun T => T.card = 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T h
    obtain ⟨hT,he⟩ := mem_filter.mp h
    exact (card_pos.mpr (mem_filter.mp hT).2.2.1.1).ne' he
  unfold costBack
  rw [←sum_fiberwise_of_maps_to (g:=card) hm,sum_range_succ',hz,sum_empty,add_zero]
  refine (sum_le_sum fun i _ => charge_size hk (Nat.succ_pos i) hb hs W Y).trans ?_
  rw [←sum_mul,half_sum]
  exact mul_le_of_le_one_left (sum_nonneg fun S h => hb S (mem_filter.mp h).1)
    (sub_le_self _ (by positivity))

end
end Flagship.Containers.Routing.Rounding
