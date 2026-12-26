import FlexEntropy

/-!
# Choosing the next vertex using separate thresholds
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def base (w β : V → ℝ) (t : ℝ) (A : Finset V) :=
  ∑ i ∈ A, (1-β i)*(t*w i)

def pay (w β : V → ℝ) (t : ℝ) (S : Finset V) :=
  ∑ i ∈ S, (t*w i - log (1-β i))

theorem pivot (hw : ∀ i, 0 ≤ w i) (ht : 0 < t)
    (hs : Legal H S) (hl : log (part w t H S A) < base w β t A) :
    ∃ i ∈ A, exp (t*w i) * part w t H (insert i S) (A.erase i) ≤
      (1-β i)*part w t H S A := by
  have hz := part_pos hw ht hs A
  have hu := (entropy hw ht H S A).trans_lt (mul_lt_mul_of_pos_left hl hz)
  by_contra! h
  apply (not_le.mpr hu)
  rw [base,mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold incident
  linarith only [mul_le_mul_of_nonneg_left (h i hi).le (mul_nonneg ht.le (hw i))]

theorem branch_yes (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hb : ∀ i, β i < 1)
    (hs : Legal H S) (hi : Legal H (insert v S)) (hv : v ∉ S)
    (hy : exp (t*w v) * part w t H (insert v S) (A.erase v) ≤
      (1-β v)*part w t H S A) :
    pay w β t (insert v S) + log (part w t H (insert v S) (A.erase v)) ≤
      pay w β t S + log (part w t H S A) := by
  have hn := part_pos hw ht hi (A.erase v)
  have hu := log_le_log (mul_pos (exp_pos _) hn) hy
  rw [log_mul (exp_pos _).ne' hn.ne',log_exp,log_mul (sub_pos.mpr (hb v)).ne'
    (part_pos hw ht hs A).ne'] at hu
  rw [pay,pay,sum_insert hv]
  linarith

end
end Flagship.Containers.Routing.WeightedCells
