import AvoidTilt

/-!
# A lopsided local lemma with exponential budgets
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι Ω : Type*} {O : Finset Ω} {A : ι → Ω → Prop} {I S T : Finset ι} {X : ι → ℝ}

theorem exp_fraction (hx : ∀ i ∈ I, 0 ≤ X i ∧ X i ≤ 1/2) (hl : locally O A X I)
    (h : S ⊆ I) : lowerLoss O A X S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T ht
    by_cases he : T = S
    · simp [he]
    obtain ⟨i,hi,hn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩)
    have hs := (erase_subset i S).trans h
    have hp := ih _ (erase_ssubset hi) hs
    have h' := one_drop hx hl hs hp (h hi) (notMem_erase i S)
    rw [insert_erase hi] at h'
    have hn' : i ∉ (S.erase i) \ T := by simp
    rw [sub_step hi hn,sum_insert hn',mul_add,add_comm,Real.exp_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hp T (subset_erase.mpr ⟨ht,hn⟩))
      (Real.exp_pos _).le).trans h'

theorem finite_lll (ho : O.Nonempty)
    (hx : ∀ i ∈ I, 0 ≤ X i ∧ X i ≤ 1/2) (hl : locally O A X I) :
    ∃ ω ∈ O, ∀ i ∈ I, ¬A i ω := by
  have h := exp_fraction hx hl (Subset.refl I) ∅ (empty_subset I)
  rw [good_empty] at h
  have hp := lt_of_lt_of_le (mul_pos (show (0:ℝ) < O.card by exact_mod_cast card_pos.mpr ho)
    (Real.exp_pos _)) h
  obtain ⟨ω,hω⟩ := card_pos.mp (show 0 < (good O A I).card by exact_mod_cast hp)
  exact ⟨ω,mem_filter.mp hω⟩

end
end Flagship.Containers.Routing.Universality.Pivot
