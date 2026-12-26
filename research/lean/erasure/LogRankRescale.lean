import LogRankSlope

/-!
# Quadratic savings on residuals of size at least two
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

variable [DecidableEq V]

theorem big_scale (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hk : 0 < k) (G : Graph V) (X : Finset V) :
    bill (δ*a) (big G (2*k) X) ≤ δ^2 * bill a (big G (2*k) X) := by
  rw [bill_sum,bill_sum,mul_sum]
  refine sum_le_sum fun F hf => ?_
  have hl := (mem_filter.mp hf).2
  have hh : 2 ≤ F.card := by omega
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd' hh) (by positivity)

theorem big_gain (ht : Chosen W P p K f) (hg : Frontier W K G (2*k))
    (ha : 0 < a) (hk : 0 < k) (hu : draw a ≤ P/4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hb' : b ≤ P) :
    b * ex W (draw a) (red W p (draw a) f) (fun X => bill (δ*a) (big G (2*k) X)) ≤
      (δ*a) * (δ / 2^(k+2)) * action W P p K f := by
  have hm := ht.prob.red (draw_pos ha) (by linarith [ht.times.lo,ht.times.pos])
  have he := hm.le (g:=fun X => bill (δ*a) (big G (2*k) X))
    (h:=fun X => δ^2 * bill a (big G (2*k) X)) (fun X _ _ => big_scale ha hd hd' hk _ _)
  rw [ex_scale] at he
  have hn := hm.lower (h:=fun X => bill (δ*a) (big G (2*k) X))
    (fun _ _ _ => bill_pos (mul_pos hd ha).le _)
  refine (mul_le_mul hb' he hn ht.times.pos.le).trans ?_
  have h := mul_le_mul_of_nonneg_left (long_bill ht hg ha hk hu) (sq_nonneg δ)
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end
end Flagship.Containers.Routing.Erasure
