import SpectrumReserve

/-!
# Charging a list at an arbitrary scale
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

theorem scale_one (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hh : 12 ≤ h)
    (hr' : r ≤ 2^h) (ht : 0 ≤ t) (hb : 0 < b) (hB : Near H W w T δ B)
    (hc : Costly (outside H B) (fun v => b * w v) (b * (T+a-mass w B))) :
    survive H W w t ≤
      (exp (-(t*(T+a))) + exp (4*delay h-t*(T-δ)-t/b)) + mean W w t (uses_site H B) := by
  refine (unmarked hw ht hB.1 (Subset.rfl : H ⊆ H)).trans (add_le_add ?_ le_rfl)
  rw [←rescale _ _ _ t hb]
  have hu := polynomial (fun v => mul_pos hb (hw v)) hh (outside_rank hr B) hr'
    hc (div_nonneg ht hb.le)
  refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_
  rw [mul_add,←exp_add,←exp_add,←mul_assoc (t/b) b,div_mul_cancel₀ t hb.ne']
  unfold mass
  apply add_le_add <;> apply exp_le_exp.mpr
  · linarith
  linarith [mul_le_mul_of_nonneg_left hB.2.1 ht]

theorem scale_list_raw (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hh : 12 ≤ h)
    (hr' : r ≤ 2^h) (ht : 0 ≤ t) (hb : 1 ≤ b)
    (ha : ∀ B ∈ A, Near H W w T δ B) :
    ∃ (C : Finset V → Finset V) (F : Finset V → Graph V) (e : Finset V → ℝ),
      (∀ B ∈ A, Reserve H W w T b B (C B) (F B) (e B)) ∧
      survive H W w t ≤ (∑ B ∈ A, exp (-(t*(T+e B)))) +
        A.card * exp (4*delay h-t*(T-δ)-t/b) + mean W w t (left H A) := by
  choose! C F e hc ho using fun B hB => reserve hw hr (ha B hB).1 T hb
  refine ⟨C,F,e,hc,?_⟩
  have hp := pay_values hw ht
    (fun B => exp (-(t*(T+e B))) + exp (4*delay h-t*(T-δ)-t/b))
    (fun B hB => scale_one hw hr hh hr' ht (by linarith : 0 < b) (ha B hB) (ho B hB))
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using hp

theorem scale_list (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hh : 12 ≤ h)
    (hr' : r ≤ 2^h) (ht : 0 ≤ t) (hb : 1 ≤ b)
    (ha : ∀ B ∈ A, Near H W w T δ B) :
    ∃ (C : Finset V → Finset V) (F : Finset V → Graph V) (e : Finset V → ℝ),
      (∀ B ∈ A, Reserve H W w T b B (C B) (F B) (e B)) ∧
      exp (t*T)*survive H W w t ≤
        (∑ B ∈ A, exp (-(t*e B))) + A.card * exp (4*delay h+t*δ-t/b) +
          exp (t*T)*mean W w t (left H A) := by
  obtain ⟨C,F,e,hc,hp⟩ := scale_list_raw hw hr hh hr' ht hb ha
  refine ⟨C,F,e,hc,?_⟩
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans_eq ?_
  rw [mul_add,mul_add,mul_sum,mul_left_comm (exp (t*T)),
    ←exp_add,show t*T+(4*delay h-t*(T-δ)-t/b) = 4*delay h+t*δ-t/b by ring]
  simp_rw [←exp_add, show ∀ x : ℝ, t*T+ -(t*(T+x)) = -(t*x) by intro x; ring]

end
end Flagship.Containers.Routing.Precision.Spectrum
