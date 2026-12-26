import LogRankPower

/-!
# The order of the price divisor in Campos and Samotij's Question 7.1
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

def Divisor (r : ℕ) (d : ℝ) : Prop :=
  ∀ (U : Type u) (W : Finset U) (H : Graph U), ranked H W r →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ G, Covers G H ∧ coin W p (okay H) ≤ exp (-(bill (p/d) G))

theorem divisor (r : ℕ) : Divisor.{u} r (scale r) := by
  intro U W H hr p hp hp'
  obtain ⟨G,hg,hc⟩ := optimum hr.base (p/scale r)
  refine ⟨G,hg,?_⟩
  have hs := scale_pos r
  rcases hp.eq_or_lt with he|he
  · have hz : bill (p/scale r) G = 0 := by
      rw [bill_sum,←he,zero_div]
      exact sum_eq_zero (fun E h => zero_pow (card_pos.mpr (hg.2 E h).1).ne')
    rw [hz,neg_zero,exp_zero]
    exact coin_le_one _ _ hp hp'
  have hq := div_pos he hs
  have hl : scale r * (p/scale r) = p := mul_div_cancel₀ _ hs.ne'
  refine (avoidance hr hq hl.le hp' hc).trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [le_div_iff₀ (by positivity)]
  have h₁ : 3 ≤ scale r := by
    unfold scale
    linarith [le_max_left (1:ℝ) (Nat.clog 2 r:ℝ)]
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hq.le).trans_eq hl
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_left h₂ (bill_pos hq.le _)

theorem divisor_lower (hr : 1 ≤ r) (hd : 0 < d) (h : Divisor.{0} r d) :
    log r + log (exp 1-1) ≤ d := by
  have hu : Precision.worst r 1 d false ≤ exp (-1) := by
    refine csSup_le (Precision.Spectrum.available hr one_pos hd false) ?_
    rintro _ ⟨W,H,p,q,hq,hp,hp',hpq,hr',hc,_,rfl⟩
    obtain ⟨G,hg,he⟩ := h ℕ W H hr' p hp hp'
    have ht : p/d = q := (div_eq_iff hd.ne').mpr
      ((div_eq_iff hq.ne').mp hpq |>.trans (mul_comm d q))
    rw [ht,bill_sum] at he
    exact he.trans (exp_le_exp.mpr (neg_le_neg (hc G hg)))
  have h₁ := (transversal hr hd false).trans hu
  rw [div_le_iff₀ (by positivity),exp_neg 1,inv_mul_eq_div,le_div_iff₀ (exp_pos 1)] at h₁
  have h₂ : r*exp (-d)*(exp 1-1) ≤ 1 := by linarith
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have he₀ : 0 < exp 1-1 := sub_pos.mpr (one_lt_exp_iff.mpr one_pos)
  have h₃ := log_le_log (by positivity) h₂
  rw [log_one,log_mul (by positivity) he₀.ne',log_mul hr₀.ne' (exp_pos _).ne',log_exp] at h₃
  linarith

end
end Flagship.Containers.Routing.Erasure
