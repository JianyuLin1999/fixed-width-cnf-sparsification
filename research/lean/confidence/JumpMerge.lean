import JumpValue
import SpectrumMerge

/-!
# Combining all the leaf contributions with one reserve term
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
theorem sum_merge (ht : 6 ≤ t) (he : ∀ i ∈ L, 0 ≤ u i) :
    (∑ i ∈ L, exp (-(t*u i))) ≤ (L.card:ℝ)-1 + exp (-(t * ∑ i ∈ L, u i)) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    have hn (j) (hj : j ∈ L) := he j (mem_insert_of_mem hj)
    specialize ih hn
    have h := merge_bonus ht (he i (mem_insert_self _ _)) (sum_nonneg hn)
      (show 0 ≤ 6*u i*(∑ j ∈ L, u j) from mul_nonneg
        (mul_nonneg (by norm_num) (he i (mem_insert_self _ _))) (sum_nonneg hn))
    rw [add_zero] at h
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
    linarith only [h,ih]

omit [DecidableEq I] in
theorem merge_cost (ht : 6 ≤ t) (he : ∀ i ∈ L, 0 ≤ u i)
    (ha : 0 ≤ a) (hl : b ≤ a + (∑ i ∈ L, u i) + 6*a*(∑ i ∈ L, u i)) :
    exp (-(t*a)) + (∑ i ∈ L, exp (-(t*u i))) ≤ (L.card:ℝ) + exp (-(t*b)) := by
  have h := merge_bonus ht ha (sum_nonneg he) le_rfl
  have hp := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ t by linarith)))
  linarith only [sum_merge ht he,h,hp]

theorem absorb {v U E m R : ℝ} (hm : 2 ≤ m)
    (hr : 0 ≤ R) (hu₀ : 0 ≤ U) (hu' : U ≤ 1/1000) (ha : 0 ≤ a)
    (ha' : (m+1)*a ≤ 1/1000) (hv : v ≤ a+R) (hu : U ≤ E+(m+1)*R)
    (hs : v+U = a+E) (h : m+1-m*(T-R) ≤ v+U+6*v*U) :
    m+1-m*T ≤ a+E+6*a*E := by
  linarith only [mul_le_mul_of_nonneg_right hv hu₀,mul_le_mul_of_nonneg_left hu ha,
    mul_le_mul_of_nonneg_right hu' hr,mul_le_mul_of_nonneg_right ha' hr,
    mul_le_mul_of_nonneg_right hm hr,hs,h,hr]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
