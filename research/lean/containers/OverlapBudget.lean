import GapTest

/-!
# Paying once for every nonempty overlap of two residual members
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}


def toll (u : ℝ) (D : Finset V) := if D.Nonempty then u^D.card else 0

theorem exp_small (hx : 0 ≤ x) (hx' : 2*x ≤ 1) : Real.exp x ≤ 1+2*x := by
  have ht : x < 1 := by linarith
  refine (Real.exp_bound_div_one_sub_of_interval hx ht).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]

theorem total_toll (F : Finset V) (hu : 0 ≤ u) (h : 2*F.card*u ≤ η) (he : η ≤ 1) :
    ∑ D ∈ F.powerset, toll u D ≤ η := by
  have h₁ : ∑ D ∈ F.powerset, u^D.card ≤ 1+η := by
    have heq := prod_one_add (f:=fun _ : V => u) F
    simp only [prod_const] at heq
    rw [← heq]
    refine (pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp u] :
      1+u ≤ Real.exp u) F.card).trans ?_
    rw [← Real.exp_nat_mul]
    exact (exp_small (by positivity) (by linarith only [h,he])).trans (by linarith only [h])
  have h₂ : ∑ D ∈ F.powerset, toll u D + 1 = ∑ D ∈ F.powerset, u^D.card := by
    have hzero : (∅:Finset V) ∈ F.powerset := mem_powerset.mpr (empty_subset _)
    have hi : (1:ℝ) = ∑ D ∈ F.powerset, if D = ∅ then (1:ℝ) else 0 := by simp
    conv => lhs; rhs; rw [hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    rcases D.eq_empty_or_nonempty with he|he
    · simp [toll,he]
    simp [toll,he,he.ne_empty]
  linarith only [h₁,h₂]

def discount (r : ℕ) (a : ℝ) := gap r a ^ 2 / (2*r)

theorem discount_pos (hr : 0 < r) (hg : 0 < gap r a) : 0 < discount r a := by
  unfold discount
  positivity

theorem discount_budget (hr : 0 < r) (hd : d ≤ r) (a : ℝ) :
    2*d*discount r a ≤ gap r a ^ 2 := by
  have hp : (0:ℝ) < 2*r := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right (show (2:ℝ)*d ≤ 2*r by gcongr)
    (by unfold discount; positivity : 0 ≤ discount r a)) ?_
  rw [discount,mul_div_cancel₀ _ hp.ne']

end
end Flagship.Containers.Test
