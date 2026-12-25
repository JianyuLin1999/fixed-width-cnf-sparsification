import MixWitness

/-!
# Fractional edge coverage controls log avoidance
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def free (H : Graph V) (X : Finset V) := ∀ E ∈ H, ¬ E ⊆ X

def loss (W : Finset V) (p : V → ℝ) (H : Graph V) := -log (prob W p (free H))

omit [DecidableEq V] in
theorem free_empty (hm : ∀ E ∈ H, E.Nonempty) : free H ∅ :=
  fun E he hs => (hm E he).ne_empty (subset_empty.mp hs)

omit [DecidableEq V] in
theorem free_down (H : Graph V) : down (free H) :=
  fun h hm E he hs => hm E he (hs.trans h)

theorem loss_mono (hp : ∀ v, 0 ≤ p v ∧ p v < 1) (hG : ∀ E ∈ G, E.Nonempty)
    (hh : ∀ X, free G X → free H X) (W : Finset V) :
    loss W p H ≤ loss W p G := by
  have hv : Valid p := fun v => ⟨(hp v).1,(hp v).2.le⟩
  apply neg_le_neg
  refine Real.log_le_log (prob_pos hp (free_empty hG) W) (compare hv fun X _ => ?_)
  by_cases he : free G X
  · simp [he,hh X he]
  simp only [he,if_false]
  split <;> norm_num

variable {P : I → Graph V}

theorem proportional (hp : ∀ v, 0 ≤ p v ∧ p v < 1) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hh : ∀ E ∈ H, E.Nonempty) (he : ∀ i ∈ J, ∀ E ∈ P i, E.Nonempty)
    (hc : ∀ E ∈ H, (E.card:ℝ) ≤ ∑ i ∈ J with ¬ free (P i) E, a i) (W : Finset V) :
    loss W p H ≤ ∑ i ∈ J, a i * loss W p (P i) := by
  have hw : paid W J a (fun i => free (P i)) (free H) := by
    intro X _ hn
    unfold free at hn
    push Not at hn
    obtain ⟨E,hm,hs⟩ := hn
    refine ⟨E,hs,hh _ hm,?_⟩
    simpa only [votes,sum_filter,ite_not] using hc E hm
  have h := witness_bound hp ha (fun i _ => free_down (P i)) (fun i hi => free_empty (he i hi)) hw
  have hl := Real.log_le_log (value_pos ..) h
  rw [value,log_exp] at hl
  simp only [loss,mul_neg,sum_neg_distrib]
  exact neg_le_neg hl

theorem fractional_loss (hp : ∀ v, 0 ≤ p v ∧ p v < 1) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hh : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) (he : ∀ i ∈ J, ∀ E ∈ P i, E.Nonempty)
    (hc : ∀ E ∈ H, 1 ≤ ∑ i ∈ J with E ∈ P i, a i) (W : Finset V) :
    loss W p H ≤ r * ∑ i ∈ J, a i * loss W p (P i) := by
  simp only [mul_sum,←mul_assoc]
  apply proportional hp (fun i hi => mul_nonneg (Nat.cast_nonneg r) (ha i hi))
    (fun E hm => (hh E hm).1) he
  intro E hm
  rw [←mul_sum]
  refine (show (E.card:ℝ) ≤ r by exact_mod_cast (hh E hm).2).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg r) ((hc E hm).trans ?_))
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
      fun hf => hf E (mem_filter.mp hi).2 (Subset.refl _)⟩)
    (fun i hi _ => ha i (mem_filter.mp hi).1)

end
end Flagship.Containers.Routing.Rounding.Mixture
