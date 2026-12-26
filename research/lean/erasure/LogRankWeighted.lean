import LogRankLeading
import SpectrumStrict

/-!
# Uniform control of the full high-confidence spectrum and unequal weights
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem spectrum (hr : 1 ≤ r) (hb : admissible b)
    (ht : scale r ≤ t) (hx : 0 < x) (strict : Bool) :
    Precision.worst r x t strict ≤ exp (-(coefficient b r t*t*x)) := by
  have ht₀ := (scale_pos r).trans_le ht
  refine csSup_le (Precision.Spectrum.available hr hx ht₀ strict) ?_
  rintro _ ⟨W,H,p,q,hq,_,hp,hp',hr',hc,_,rfl⟩
  rw [div_eq_iff hq.ne'] at hp'
  subst p
  exact high_time hr' hq hb ht hp hx.le (fun G hg => by rw [bill_sum]; exact hc G hg)

theorem weighted {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : ranked H W r) (h₁ : 1 ≤ r)
    (ht : scale r ≤ t) (hx : 0 < x) (hc : Precision.Costly H w x) :
    Profile.survive H W w t ≤ exp (-(coefficient (5/12) r t*t*x)) :=
  (Precision.Spectrum.embed_all hw hr hc ((scale_pos r).trans_le ht) hx false).trans
    (spectrum h₁ twelfths ht hx false)

theorem all_costs {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : ranked H W r) (h₁ : 1 ≤ r)
    (ht : scale r ≤ t) (hx : 0 < x) (hc : Precision.Costly H w x) :
    Profile.survive H W w t ≤ exp (-(t*x/3)) := by
  have ht₀ := (scale_pos r).trans_le ht
  refine (weighted hw hr h₁ ht hx hc).trans (exp_le_exp.mpr (neg_le_neg ?_))
  have h : 1/3 ≤ coefficient (5/12) r t := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos ht₀ hx).le]

end
end Flagship.Containers.Routing.Erasure
