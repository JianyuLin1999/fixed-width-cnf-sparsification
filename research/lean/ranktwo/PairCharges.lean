import PairMixture

/-!
# The cost of all columns touched by a row set
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b c : J → ℝ} {u : I → J → ℝ} {p : I → J → Prop} {t : ℝ}

def touch (p : I → J → Prop) (X : Finset I) (j : J) := ∃ i ∈ X, p i j

def tilt (R : Finset J) (p : I → J → Prop) (b c : J → ℝ) (X : Finset I) :=
  Real.exp (-(∑ j ∈ R, b j * (if touch p X j then c j else 0)))

theorem tilt_step [DecidableEq I] (R : Finset J) (p : I → J → Prop)
    (b c : J → ℝ) (i : I) (X : Finset I) :
    tilt R p b c (insert i X) =
      Real.exp (-(∑ j ∈ R, b j * (if p i j then c j else 0))) *
      tilt R p b (fun j => if p i j then 0 else c j) X := by
  unfold tilt
  rw [←Real.exp_add,←neg_add,←sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro j _
  by_cases h : p i j <;> simp [touch,h]

/-- Nonnegative amounts of intensity charged by each row to each column. -/
def Charges (L : Finset I) (R : Finset J) (a : I → ℝ) (b : J → ℝ)
    (p : I → J → Prop) (u : I → J → ℝ) : Prop :=
  ∀ i ∈ L, (∀ j ∈ R, 0 ≤ u i j) ∧ (∀ j ∈ R, u i j ≤ a i) ∧
    (∑ j ∈ R, b j * u i j ≤ a i) ∧ ∀ j ∈ R, ¬p i j → u i j = 0

theorem charges_of_flow {f : I → J → ℝ} (hb : ∀ j ∈ R, 0 < b j) (ht : 0 < t)
    (hf : ∀ i ∈ L, ∀ j ∈ R, 0 ≤ f i j)
    (he : ∀ i ∈ L, ∀ j ∈ R, f i j ≤ (if p i j then a i * b j else 0))
    (hr : ∀ i ∈ L, ∑ j ∈ R, f i j ≤ a i) :
    Charges L R (fun i => t*a i) b p (fun i j => t*f i j / b j) := by
  intro i hi
  have zero (j : J) (hj : j ∈ R) (h : ¬p i j) : f i j = 0 := by
    exact le_antisymm (by simpa [h] using he i hi j hj) (hf i hi j hj)
  refine ⟨fun j hj => div_nonneg (mul_nonneg ht.le (hf i hi j hj)) (hb j hj).le,
    ?_,?_,fun j hj h => by simp [zero j hj h]⟩
  · intro j hj
    apply (div_le_iff₀ (hb j hj)).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    by_cases h : p i j
    · simpa [h] using he i hi j hj
    · rw [zero j hj h]
      exact mul_nonneg ((sum_nonneg (fun k hk => hf i hi k hk)).trans (hr i hi)) (hb j hj).le
  · apply le_trans _ (mul_le_mul_of_nonneg_left (hr i hi) ht.le)
    rw [mul_sum]
    exact (sum_congr rfl fun j hj => mul_div_cancel₀ _ (hb j hj).ne').le

end
end Flagship.Containers.Routing.Pair
