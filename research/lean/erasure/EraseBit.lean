import EraseLog
import EraseAverage

/-!
# The power-to-log bound on one Bernoulli variable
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

theorem power_bit (hb : 0 ≤ β) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ht : t = s * exp (-z)) (ht' : t ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    (1-β)*exp (z*log x) + β*exp (z*log ((1-s)*x+s*y)) ≤
      exp ((1-β)*(z*log x) + β*(z*log ((1-t)*x+t*y))) := by
  have hn : 0 ≤ t := ht ▸ mul_nonneg hs (exp_pos _).le
  have ha := mix_pos hs (by linarith : s ≤ 1) hx hy
  have hz := mix_pos hn (by linarith : t ≤ 1) hx hy
  have he : (1-exp (-z))*x+exp (-z)*((1-s)*x+s*y) = (1-t)*x+t*y := by
    rw [ht]; ring
  have hl := log_dilate hx ha z (by rwa [he])
  rw [he] at hl
  have h₁ : log ((1-s)*x+s*y) ≤ log x :=
    log_le_log ha (by nlinarith)
  have h₂ : log x - 1 ≤ log ((1-s)*x+s*y) := by
    have h₃ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := log_le_log (div_pos hx (by norm_num : (0:ℝ)<2))
      (show x/2 ≤ (1-s)*x+s*y by nlinarith)
    rw [log_div hx.ne' (by norm_num)] at hh
    linarith
  have hu := mul_le_mul_of_nonneg_left
    ((exp_gain (by linarith) (sub_nonpos.mpr h₁) z).trans hl) hb
  have hv := add_one_le_exp (β * (z * (log ((1-t)*x+t*y)-log x)))
  have hd := mul_le_mul_of_nonneg_left
    (show 1-β+β*exp (z*(log ((1-s)*x+s*y)-log x)) ≤
      exp (β*(z*(log ((1-t)*x+t*y)-log x))) by linarith) (exp_pos (z*log x)).le
  rw [mul_add,mul_left_comm _ β,←exp_add,←exp_add,
    show z*log x+z*(log ((1-s)*x+s*y)-log x)=z*log ((1-s)*x+s*y) by ring,
    show z*log x+β*(z*(log ((1-t)*x+t*y)-log x)) =
      (1-β)*(z*log x)+β*(z*log ((1-t)*x+t*y)) by ring,
    mul_comm _ (1-β)] at hd
  exact hd

end
end Flagship.Containers.Routing.Erasure
