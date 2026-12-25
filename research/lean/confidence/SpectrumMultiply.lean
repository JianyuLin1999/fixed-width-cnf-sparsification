import SpectrumMerge

/-!
# Combining exponential scores under a product constraint
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem merge_factor (ht : 6 ≤ t) (hx : 1/2 ≤ x) (hx' : x ≤ 1)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) :
    exp (-(t*x)) + exp (-(t*y)) ≤ exp (-t) + exp (-(t*(x*y))) := by
  have hz : (1-x)*(1-y) ≤ 6*(x*(1-y))*(y*(1-x)) := by
    have h₁ : (1:ℝ) ≤ 6*(x*y) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    linarith only [mul_le_mul_of_nonneg_right h₁
      (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))]
  have h := mul_le_mul_of_nonneg_left (merge_bonus ht
    (mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hy'))
    (mul_nonneg (show 0 ≤ y by linarith) (sub_nonneg.mpr hx')) hz)
    (exp_pos (-(t*(x*y)))).le
  rw [mul_add,mul_add,mul_one,←exp_add,←exp_add,←exp_add,
    show -(t*(x*y))+ -(t*(x*(1-y))) = -(t*x) by ring,
    show -(t*(x*y))+ -(t*(y*(1-x))) = -(t*y) by ring,
    show -(t*(x*y))+ -(t*(x*(1-y)+y*(1-x)+(1-x)*(1-y))) = -t by ring] at h
  exact h.trans_eq (add_comm _ _)

omit [DecidableEq I] in
theorem merge_product (ht : 6 ≤ t) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu' : ∀ i, u i ≤ 1) (L : Finset I) (hl : 1/2 ≤ ∏ i ∈ L, u i) :
    (∑ i ∈ L, exp (-(t*u i))) + exp (-t) ≤
      exp (-(t*∏ i ∈ L, u i)) + L.card * exp (-t) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    rw [prod_insert hi] at hl
    have h₁ : (∏ j ∈ L, u j) ≤ 1 :=
      prod_le_one (fun j _ => hu j) (fun j _ => hu' j)
    have h₂ : 0 ≤ ∏ j ∈ L, u j := prod_nonneg (fun j _ => hu j)
    have ha := hl.trans (mul_le_of_le_one_right (hu i) h₁)
    have hb := hl.trans (mul_le_of_le_one_left h₂ (hu' i))
    have h₃ := merge_factor ht ha (hu' i) hb h₁
    rw [sum_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
    linarith only [ih hb,h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum
