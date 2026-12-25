import JumpValue

/-!
# Product estimates for sets of almost unit mass
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
omit [DecidableEq I] in
theorem product_loss (hu : ∀ i ∈ L, 0 ≤ u i) (hs : ∀ i ∈ L, u i ≤ 1) :
    1 - (∑ i ∈ L, (1 - u i)) ≤ ∏ i ∈ L, u i := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    have h₁ (j) (hj : j ∈ L) := hu _ (mem_insert_of_mem hj)
    have h₂ (j) (hj : j ∈ L) := hs _ (mem_insert_of_mem hj)
    rw [sum_insert hi,prod_insert hi]
    have h₃ := prod_le_one h₁ h₂
    linarith only [ih h₁ h₂,mul_nonneg (sub_nonneg.mpr (hs i (mem_insert_self i L)))
      (sub_nonneg.mpr h₃)]

omit [DecidableEq I] in
theorem product_gain {z : I → ℝ} (hu : ∀ i ∈ L, 0 ≤ u i)
    (hs : ∀ i ∈ L, u i ≤ 1) (hz : ∀ i ∈ L, u i ≤ z i) :
    (∏ i ∈ L, u i) * (1 + ∑ i ∈ L, (z i-u i)) ≤ ∏ i ∈ L, z i := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    have h₁ (j) (hj : j ∈ L) := hu _ (mem_insert_of_mem hj)
    have h₂ (j) (hj : j ∈ L) := hs _ (mem_insert_of_mem hj)
    have h₃ (j) (hj : j ∈ L) := hz _ (mem_insert_of_mem hj)
    have hmi := mem_insert_self i L
    have h₄ := prod_nonneg h₁
    have hh := ih h₁ h₂ h₃
    have hl : u i * (∏ j ∈ L, u j) ≤ ∏ j ∈ L, z j :=
      (mul_le_of_le_one_left h₄ (hs i hmi)).trans (prod_le_prod h₁ h₃)
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    linarith only [mul_le_mul_of_nonneg_left hh (hu i hmi),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hz i hmi))]

omit [DecidableEq I] in
theorem product_half {z : I → ℝ} (hu : ∀ i ∈ L, 0 ≤ u i)
    (hs : ∀ i ∈ L, u i ≤ 1) (hz : ∀ i ∈ L, u i ≤ z i)
    (hl : ∑ i ∈ L, (1 - u i) ≤ 1/2)
    (hb : 2*a ≤ ∑ i ∈ L, (z i-u i)) (ha : 0 ≤ a) :
    a + ∏ i ∈ L, u i ≤ ∏ i ∈ L, z i := by
  have hp := product_loss hu hs
  have hA : 1/2 ≤ ∏ i ∈ L, u i := by linarith only [hl,hp]
  linarith only [product_gain hu hs hz,mul_le_mul hA hb (by positivity) (prod_nonneg hu)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
