import LogRankBootstrap

/-!
# A uniform leading coefficient for unbounded integral prices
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

def coefficient (b : ℝ) (r : ℕ) (t : ℝ) := max (1/3) (1-error b (scale r/t))

theorem high_time (hr : ranked H W r) (hq : 0 < q) (hb : admissible b)
    (ht : scale r ≤ t) (hp : t*q ≤ 1)
    (hx : 0 ≤ x) (hh : Heavy q x H) :
    coin W (t*q) (okay H) ≤ exp (-(coefficient b r t*t*x)) := by
  classical
  have ht₀ := (scale_pos r).trans_le ht
  have hp₀ := mul_pos ht₀ hq
  rcases hx.eq_or_lt with h|h
  · rw [←h,mul_zero,neg_zero,exp_zero]
    exact coin_le_one _ _ hp₀.le hp
  rcases hp.eq_or_lt with he|he
  · rw [he,coin_full hr.base h hh]
    exact (exp_pos _).le
  have hu := mass_pos (independent_ideal hr.base) hp₀ he
  rw [independent_mass] at hu
  rw [←log_le_iff_le_exp hu,le_neg]
  have hl := mul_le_mul_of_nonneg_right ht hq.le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t*q/(scale r*q)) (by norm_num : (1:ℝ) < 8)
  rw [div_lt_iff₀ (mul_pos (scale_pos r) hq)] at hn
  have hd := bootstrap hr hq hb hx hh n hl he hn.le
  rw [mul_div_mul_right _ _ hq.ne',lossAt] at hd
  apply le_of_mul_le_mul_left _ hq
  unfold coefficient
  rcases le_total (1/3) (1-error b (scale r/t)) with h₁|h₁
  · rw [max_eq_right h₁]
    linarith only [hd]
  · rw [max_eq_left h₁]
    linarith only [price hr hq hl he hh]

theorem uniform_leading (hr : ranked H W r) (hq : 0 < q)
    (ht : scale r ≤ t) (hp : t*q ≤ 1)
    (hx : 0 ≤ x) (hh : Heavy q x H) :
    coin W (t*q) (okay H) ≤ exp (-(coefficient (5/12) r t*t*x)) :=
  high_time hr hq twelfths ht hp hx hh

end
end Flagship.Containers.Routing.Erasure
