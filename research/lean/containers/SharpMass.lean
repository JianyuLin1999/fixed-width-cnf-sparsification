import Bernoulli

/-! The exact ambient partition function and a sharp path potential. -/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Containers
variable {V : Type*} [Fintype V] {p β : ℝ} {B : Graph V} {S : Finset V}

def cost (p : ℝ) := Real.log (1 + p / (1-p))

def Budget (p β : ℝ) (B : Graph V) (S : Finset V) : Prop :=
  Z p B ≤ Real.exp (cost p * Fintype.card V - β*S.card)

theorem cost_pos (hp : 0 < p) (hp' : p < 1/2) : 0 < cost p := by
  unfold cost
  exact Real.log_pos (lt_add_of_pos_right _ (div_pos hp (by linarith)))

theorem cost_le (hp : 0 < p) (hp' : p < 1/2) : cost p ≤ 2*p := by
  have ht : 0 < 1-p := by linarith
  have hq : p/(1-p) ≤ 2*p := by
    rw [div_le_iff₀ ht]
    nlinarith
  unfold cost
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + p/(1-p) by positivity)]

lemma root_budget (hp : 0 < p) (hp' : p < 1/2) : Budget p β B ∅ := by
  have h : 0 < 1-p := by linarith
  unfold Budget cost
  rw [card_empty,Nat.cast_zero,mul_zero,sub_zero,mul_comm,Real.exp_nat_mul,
    Real.exp_log (by positivity)]
  calc
    _ ≤ ∑ Y : Finset V, (p/(1-p))^Y.card := by
      apply sum_le_sum
      intro Y _
      unfold bWeight
      split
      · exact le_rfl
      · positivity
    _ = _ := by
      simpa only [prod_const,card_univ,powerset_univ] using (prod_one_add (f := fun _ : V => p/(1-p)) univ).symm

structure Certificate [DecidableEq V] (B : Graph V) (S : Finset V) (p β : ℝ) : Prop where
  antichain : ∀ E ∈ B, ∀ F ∈ B, F ⊆ E → F = E
  nonempty : ∀ E ∈ B, E.Nonempty
  fresh : ∀ E ∈ B, Disjoint S E
  potential : Budget p β B S
  terminal : Terminal B (mu p B) p β
end Flagship.Containers
