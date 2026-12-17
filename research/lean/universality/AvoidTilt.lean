import AvoidRaw

/-!
# Incremental avoidance after dropping neighbours
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι Ω : Type*} {O : Finset Ω} {A : ι → Ω → Prop} {I S T : Finset ι} {X : ι → ℝ}

def locally (O : Finset Ω) (A : ι → Ω → Prop) (X : ι → ℝ) (I : Finset ι) : Prop :=
  ∀ S ⊆ I, ∀ i ∈ I, i ∉ S →
    ∃ T ⊆ S, (((good O A T).filter (A i)).card:ℝ) ≤
      (good O A T).card * Real.exp (-2*∑ j ∈ S \ T, X j) * X i

theorem one_drop (hx : ∀ i ∈ I, 0 ≤ X i ∧ X i ≤ 1/2) (hl : locally O A X I)
    (h : S ⊆ I) (hi : lowerLoss O A X S) {i : ι} (hi' : i ∈ I) (hn : i ∉ S) :
    ((good O A S).card:ℝ) * Real.exp (-2*X i) ≤ (good O A (insert i S)).card := by
  obtain ⟨T,ht,hb⟩ := hl S h i hi' hn
  obtain ⟨hp,hx'⟩ := hx i hi'
  have hm := card_le_card (filter_subset_filter (A i) (good_anti ht O A))
  have hy : (((good O A S).filter (A i)).card:ℝ) ≤ (good O A S).card * X i :=
    (Nat.cast_le.mpr hm).trans (hb.trans (mul_le_mul_of_nonneg_right (hi _ ht) hp))
  have hg := congrArg (Nat.cast : ℕ → ℝ) (good_insert O A S i)
  push_cast at hg
  refine (mul_le_mul_of_nonneg_left (step_factor hp hx') (by positivity : (0:ℝ) ≤ (good O A S).card)).trans ?_
  linarith

theorem sub_step {i : ι} (hi : i ∈ S) (hn : i ∉ T) :
    S \ T = insert i ((S.erase i) \ T) := by
  ext j
  by_cases h : j = i
  · simp [h, hi, hn]
  simp [h]

end
end Flagship.Containers.Routing.Universality.Pivot
