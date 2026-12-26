import EraseLog

/-!
# Bernoulli contraction at exponent eight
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

theorem exp_pow (hx : 0 < x) (n : ℕ) : exp (n * log x) = x^n := by
  rw [exp_nat_mul,exp_log hx]

theorem eighth_tangent (hx : 0 < x) (hy : 0 ≤ y) :
    x^7*(8*y-7*x) ≤ y^8 := by
  have h := one_add_mul_le_pow (show -2 ≤ y/x-1 by linarith [div_nonneg hy hx.le]) 8
  rw [show 1+(y/x-1)=y/x by ring,div_pow,le_div_iff₀ (pow_pos hx _)] at h
  norm_num at h
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

theorem eighth_bit (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1/8)
    (hx : 0 < x) (hy : 0 < y) :
    (1-p)*exp (8*log x) + p*exp ((1-β)*(8*log x)+β*(8*log y)) ≤
      exp (8*log ((1-p*β)*x+(p*β)*y)) := by
  have hl : p*β ≤ 1 := by nlinarith
  have hg := mix_pos (mul_nonneg hp hb) hl hx hy
  have hc := exp_mix (show 0 ≤ 8*β by linarith) (by linarith) (log x) (log y)
  rw [exp_log hx,exp_log hy] at hc
  have hs : exp ((1-β)*(8*log x)+β*(8*log y)) ≤
      x^7 * ((1-8*β)*x+8*β*y) := by
    rw [show (1-β)*(8*log x)+β*(8*log y) =
      7*log x+((1-8*β)*log x+8*β*log y) by ring,exp_add]
    have he := exp_pow hx 7
    norm_num at he
    rw [he]
    exact mul_le_mul_of_nonneg_left hc (pow_pos hx _).le
  have he := exp_pow hx 8
  have hg' := exp_pow hg 8
  norm_num at he hg'
  rw [he,hg']
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hp)) ?_
  exact le_trans (le_of_eq (by ring)) (eighth_tangent hx hg.le)

end
end Flagship.Containers.Routing.Erasure
