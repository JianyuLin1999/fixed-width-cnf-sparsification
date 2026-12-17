import ConfidenceTensor

/-!
# An exponentially smaller correction to the main term
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}

theorem promise (hw : ∀ v, 0 < w v) (hh : k ≤ 2^h)
    (ht : 0 ≤ t) (hb : 1 ≤ b) (hx : x ≤ t/b-2*excess h 1 t) :
    Envelope W w k t b x := by
  intro U _ A hr y hy hu hc
  have hp : 0 < b := by linarith
  have hu' : t/b ≤ t := div_le_self ht hb
  rw [←rescale U A w t hp]
  exact (relative le_rfl (div_nonneg ht hp.le) hu' (fun v => mul_pos hp (hw v))
    hr hh hc hy hu).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hx hy)))

theorem shift (hu : 0 ≤ B₀) (ht : 8*B₀ ≤ t) (hp : 0 < t) :
    1 ≤ t/(t-4*B₀) ∧ t ≤ (t-6*B₀)*(t/(t-4*B₀))^2 ∧
    t-6*B₀ ≤ t/(t/(t-4*B₀))-2*B₀ := by
  have hd : 0 < t-4*B₀ := by linarith
  refine ⟨(one_le_div hd).mpr (by linarith),?_,?_⟩
  · rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos hd _)]
    have hx : (t-4*B₀)^2 ≤ (t-6*B₀)*t := by
      nlinarith [mul_le_mul_of_nonneg_left ht hu]
    linarith [mul_le_mul_of_nonneg_left hx hp.le]
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hp.ne']
  linarith

theorem correction (hr : ranked H W k) (hw : ∀ v, 0 < w v)
    (hh : k ≤ 2^h) (hc : Costly H w T)
    (ht : 0 < t) (hu : 8*excess h 1 t ≤ t) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (-(t-6*excess h 1 t)) := by
  obtain ⟨hb,hx,hy⟩ := shift (batch_expense le_rfl ht.le h) hu ht
  exact amplify hr hw hc ht.le hb hx (promise hw hh ht.le hb hy)

end
end Flagship.Containers.Routing.Precision
