import PivotEraseTransfer

/-!
# The expected bill of all long residuals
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

theorem factor_absorb (hk : 0 < k) (hq : 0 < q) (hx : 0 ≤ x) :
    q / 2^(5*(2*k)) * (2^(2*k)*(4*x)) ≤ q/2^(k+2)*x := by
  have he : (2:ℝ)^(k+2)*2^(2*k)*4 ≤ 2^(5*(2*k)) := by
    rw [← pow_add,show (4:ℝ)=2^(2:ℕ) by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hq.le hx)]

variable [DecidableEq V]

theorem target_sum (ht : Frontier W K G k) (hk : IdealOn W K) (hf : Density W p f) :
    (∑ d ∈ records W G k, ex W p f (target G d)) ≤
      (2:ℝ)^k * ex W p f (fun X => ((boundary W K X).card : ℝ)) := by
  rw [←ex_sum W p f _ (fun X d => target G d X),←ex_scale]
  exact hf.le (fun X _ _ => target_charge ht hk X)

theorem long_bill (ht : Chosen W P p K f) (hg : Frontier W K G (2*k))
    (hq : 0 < q) (hk : 0 < k) (hu : draw q ≤ P/4) :
    P * ex W (draw q) (red W p (draw q) f) (fun X => bill q (big G (2*k) X)) ≤
      q / 2^(k+2) * action W P p K f := by
  have hm := draw_pos hq
  have ha : draw q < p := by linarith [ht.times.lo,ht.times.pos]
  have hb := shrunk_lt hm
  have hh := ht.prob.red (shrunk_pos hm) (hb.trans ha)
  have h₁ := (source_sum ht hg hq ha).trans
    (sum_le_sum (fun _ hd => record_transfer ht hg hq ha hd))
  rw [←mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (target_sum hg ht.ideal hh) (by positivity))
  have h₃ := ht.toTrial.boundary_le (shrunk_pos hm) (hb.le.trans hu)
  refine le_trans (mul_le_mul_of_nonneg_left h₂ ht.times.pos.le)
    (le_trans ?_ (factor_absorb hk hq ht.toTrial.nn))
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ q / (2:ℝ)^(5*(2*k)) * 2^(2*k) by positivity)
  linarith only [h₄]

end
end Flagship.Containers.Routing.Erasure
