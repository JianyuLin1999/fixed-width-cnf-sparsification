import KeepModel
import KeepSpokes

/-!
# The total weight in all layers of size at least two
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

variable {L : Finset V → Prop}

def tail (L : Finset V → Prop) (q : V → ℝ) (W : Finset V) :=
  ∑ R ∈ W.powerset, product q R * (if 2 ≤ R.card ∧ L R then 1 else 0)

omit [DecidableEq V] in
theorem tail_eq (L : Finset V → Prop) (q : V → ℝ) (W : Finset V) :
    tail L q W = ∑ j ∈ range (W.card+1), if 2 ≤ j then faceMass L q W j else 0 := by
  rw [tail,sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  rw [faceMass,faces,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun R hr => ?_
  rw [(mem_powersetCard.mp hr).2]
  by_cases hj : 2 ≤ j <;> simp [hj,mul_ite]

theorem tail_full (n : ℕ) (x : ℝ) :
    (∑ j ∈ range (n+1), if 2 ≤ j then model n x j else 0) = (1+x)^n - 1 - n*x := by
  have he := large_only x (range n)
  rw [sum_powerset,card_range] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  have h := sum_powersetCard j (range n) (fun m => if 2 ≤ m then x^m else 0)
  rw [card_range,nsmul_eq_mul] at h
  rw [h]
  by_cases hj : 2 ≤ j <;> simp [model,hj]

def finiteRatio (n : ℕ) (t : ℝ) :=
  ((1+t/n)^n - 1 - n*(t/n)) / model n (t/n) 2

omit [DecidableEq V] in
theorem tail_bound (hl : closedUnder L) (hq : ∀ v, 0 ≤ q v)
    (hw : W.card ≤ n) (ht : charge q W ≤ t) (ht₀ : 0 < t) (hn : 2 ≤ n) :
    tail L q W ≤ finiteRatio n t * faceMass L q W 2 := by
  have hn' : 0 < n := by omega
  have hc : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have h₀ : 0 < model n (t/n) 2 := by unfold model; positivity
  rw [finiteRatio,div_mul_eq_mul_div,le_div_iff₀ h₀,tail_eq,←tail_full,sum_mul,sum_mul]
  refine le_trans (sum_le_sum fun j hj => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hw)) ?_)
  · by_cases h : 2 ≤ j
    · rw [if_pos h,if_pos h]
      exact ratio_step hl hq hw ht ht₀.le hn' h (Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hw)
    simp [h]
  intro j _ _
  exact mul_nonneg (by unfold model; split <;> positivity) (mass_nn hq ..)

end
end Flagship.Containers.Routing.Persistence
