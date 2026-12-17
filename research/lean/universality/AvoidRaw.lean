import Mathlib

/-!
# A finite local lemma in cardinal form
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι Ω : Type*} {O : Finset Ω} {A : ι → Ω → Prop} {I S T : Finset ι} {X : ι → ℝ}

def good (O : Finset Ω) (A : ι → Ω → Prop) (I : Finset ι) :=
  O.filter fun ω => ∀ i ∈ I, ¬A i ω

theorem good_anti (h : T ⊆ S) (O : Finset Ω) (A : ι → Ω → Prop) :
    good O A S ⊆ good O A T := by
  intro ω hω
  obtain ⟨hw,hw'⟩ := mem_filter.mp hω
  exact mem_filter.mpr ⟨hw,fun i hi => hw' i (h hi)⟩

@[simp] theorem good_empty (O : Finset Ω) (A : ι → Ω → Prop) :
    good O A ∅ = O := by simp [good]

theorem good_insert (O : Finset Ω) (A : ι → Ω → Prop) (S : Finset ι) (i : ι) :
    (good O A (insert i S)).card + ((good O A S).filter (A i)).card =
      (good O A S).card := by
  have h : good O A (insert i S) = (good O A S).filter (fun ω => ¬ A i ω) := by
    ext ω
    simp only [good,mem_filter,forall_mem_insert]
    tauto
  rw [h,add_comm]
  exact card_filter_add_card_filter_not ..

theorem step_factor (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)
  nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]

def lowerLoss (O : Finset Ω) (A : ι → Ω → Prop) (X : ι → ℝ) (I : Finset ι) :=
  ∀ T ⊆ I, ((good O A T).card : ℝ) * Real.exp (-2*∑ j ∈ I \ T, X j) ≤ (good O A I).card

end
end Flagship.Containers.Routing.Universality.Pivot
