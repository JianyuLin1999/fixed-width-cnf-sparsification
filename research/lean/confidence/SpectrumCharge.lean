import SpectrumBad
import SpectrumCores
import PeakPolynomial

/-!
# Paying for all ways to miss a selected set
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

theorem pay_one (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hh : 12 ≤ h)
    (hr' : r ≤ 2^h) (hc : Costly H w T) (ht : 0 ≤ t)
    (hb : Near H W w T δ B) :
    survive H W w t ≤
      (exp (-(t*T)) + exp (4*delay h-t*(T+1-δ))) + mean W w t (uses_site H B) := by
  refine (unmarked hw ht hb.1 (Subset.rfl : H ⊆ H)).trans (add_le_add ?_ le_rfl)
  have hu := polynomial hw hh (outside_rank hr B) hr' (outside_budget hw hc B) ht
  refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_
  rw [mul_add,←exp_add,←exp_add]
  apply add_le_add <;> apply exp_le_exp.mpr
  · linarith
  linarith [mul_le_mul_of_nonneg_left hb.2.1 ht]

theorem pay_values (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (f : Finset V → ℝ) (ha : ∀ B ∈ A, survive H W w t ≤ f B + mean W w t (uses_site H B)) :
    survive H W w t ≤ (∑ B ∈ A, f B) + mean W w t (left H A) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : left H ∅ = okay H := by funext X; simp [left,Meets]
    simp [survive,he]
  | @insert B A hb ih =>
    have h₁ := ih (fun D hd => ha D (mem_insert_of_mem hd))
    have h₂ := ha B (mem_insert_self _ _)
    have h₃ : mean W w t (fun X => 1 * left H A X + 1 * uses_site H B X) ≤
        mean W w t (fun X => 1 * okay H X + 1 * left H (insert B A) X) := by
      apply Profile.monotone ht (fun v _ => (hw v).le)
      intro X _
      have hm : Meets (insert B A) X ↔ ¬ Disjoint B X ∧ Meets A X := by
        simp [Meets]
      by_cases hd : Disjoint B X <;> by_cases hy : Meets A X <;>
        simp [left,uses_site,hm,hd,hy,okay_nn]
    rw [Profile.linear,Profile.linear] at h₃
    rw [sum_insert hb]
    unfold survive at *
    linarith

theorem pay_list (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hh : 12 ≤ h)
    (hr' : r ≤ 2^h) (hc : Costly H w T) (ht : 0 ≤ t)
    (ha : ∀ B ∈ A, Near H W w T δ B) :
    survive H W w t ≤ A.card * (exp (-(t*T)) + exp (4*delay h-t*(T+1-δ))) +
      mean W w t (left H A) := by
  simpa only [sum_const,nsmul_eq_mul] using pay_values hw ht
    (fun _ => exp (-(t*T)) + exp (4*delay h-t*(T+1-δ)))
    (fun B hB => pay_one hw hr hh hr' hc ht (ha B hB))

end
end Flagship.Containers.Routing.Precision.Spectrum
