import PivotConditional

/-!
# A finite equal-size Janson estimate, proved by forcing
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}


theorem witness_bounds (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ∀ i ∈ L, A i ⊆ W ∧ (A i).card = k)
    (h : ∀ i ∈ L, ∀ S ⊆ L, i ∉ S → boost A S (A i) p ≤ x) :
    (1-p^k)^L.card ≤ coin W p (shield A L) ∧
      coin W p (shield A L) ≤ Real.exp (-(p^k * (1-x)) * L.card) := by
  induction L using Finset.induction_on with
  | empty =>
    have e : shield A ∅ = fun _ => 1 := by funext X;simp [shield]
    simp [e,coin_fixed]
  | @insert i L hi ih =>
    have hl : L ⊆ insert i L := subset_insert ..
    have h₁ := ha i (mem_insert_self ..)
    have h₂ := h i (mem_insert_self ..) L hl hi
    obtain ⟨hg,hu⟩ := ih (fun j hj => ha j (hl hj))
      (fun j hj S hs => h j (hl hj) _ (hs.trans hl))
    have ht := witness_step hp hp' h₁.1 (fun j hj => (ha j (hl hj)).1)
    rw [h₁.2] at ht
    rw [card_insert_of_notMem hi]
    have h₃ : 0 ≤ 1-p^k := sub_nonneg.mpr (pow_le_one₀ hp hp')
    constructor
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hg h₃).trans ht.1
    refine ht.2.trans ?_
    have h₄ : 1 - p^k * (1 - boost A L (A i) p) ≤ Real.exp (-(p^k * (1-x))) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp k)]
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,mul_comm (Real.exp _)]
    exact mul_le_mul h₄ hu ((pow_nonneg h₃ _).trans hg) (Real.exp_pos _).le

theorem log_lower (hp' : p ≤ 1/2) (t : ℕ) :
    Real.exp (-(p * (1+2*p))*t) ≤ (1-p)^t := by
  rw [mul_comm,Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p*(1+2*p)))
    (show 0 ≤ 1-p by linarith)
  linarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 1-2*p by linarith)]

end
end Flagship.Containers.Routing.Universality.Pivot
