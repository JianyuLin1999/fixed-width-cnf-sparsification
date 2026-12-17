import MarkedBlocks

/-!
# A deterministic, uniform bound on escaping prefixes
-/
namespace Typical.Escape
open Finset Extensions Blocks Signal
open scoped Classical
noncomputable section
variable {n k p Q t : ℕ} {D H R : Graph n k} {u a h σ b b₀ : ℝ}

def penalty (b u : ℝ) := Real.exp (-b*(1-u))

theorem penalty_pos (b u : ℝ) : 0 < penalty b u := Real.exp_pos _

theorem weight_on (R : Graph n k) (hb : 0 ≤ b) (u : ℝ) (t : ℕ)
    {X : Point n} (hx : X ∈ away D R (p*t) u) :
    penalty b u ^ t ≤ weight Rᶜ b t X := by
  rw [penalty,← Real.exp_nat_mul,weight,Real.exp_le_exp]
  have hh := mul_le_mul_of_nonpos_left (mem_away.mp hx).2 (show -(b*t) ≤ 0 by
    exact neg_nonpos.mpr (by positivity))
  exact le_trans (by ring_nf; exact le_rfl) hh

theorem weight_off (D R : Graph n k) (hb : 0 ≤ b) (u : ℝ) (p : ℕ)
    (U : Point n) (hu : U ∈ layer p D) (he : U ∉ away D R p u) :
    weight Rᶜ b 1 U ≤ 8 * penalty b u / 8 := by
  have ht : 1-u ≤ inside R U := le_of_not_gt (fun h => he (mem_away.mpr ⟨hu,h.le⟩))
  rw [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0),weight,penalty,
    Real.exp_le_exp,Nat.cast_one,mul_one]
  exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hb)

theorem root_level (H : Graph n k) (hn : 0 < n) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (ha : (Q:ℝ)*a ≤ penalty b u)
    (hs : ((away D R p u).card:ℝ) ≤ 2*Real.exp (-b)*ideal n k 0 p) :
    level H (away D R p u) p Q a (8*penalty b u) ∅ ≤ 11*penalty b u := by
  have he : Real.exp (-b) ≤ penalty b u :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hh : freq H (away D R p u) p ∅ ≤ 2*Real.exp (-b) := by
    rw [freq,card_empty,div_le_iff₀ (ideal_pos hn _ _ _)]
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hs
  rw [level,card_empty,Nat.cast_zero,sub_zero]
  linarith

theorem escape_bound (c : Control H p Q h a σ) (hd : D ⊆ H) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (ha : (Q:ℝ)*a ≤ penalty b u) (hp : Payment k p h σ (8*penalty b u) b₀)
    (hq : p*t+p ≤ Q)
    (hs : ((away D R p u).card:ℝ) ≤ 2*Real.exp (-b)*ideal n k 0 p) :
    ((away D R (p*t) (2*u)).card:ℝ) ≤
      (11*Real.exp (-(b*u)))^t * ideal n k 0 (p*t) := by
  have hr := marked_root c hd hb (weight_off D R hb u p) hp hq
  have hx := root_level H c.size hb hu ha hs
  have hw : (penalty b (2*u))^t * ((away D R (p*t) (2*u)).card:ℝ) ≤
      ∑ U ∈ layer (p*t) D, weight Rᶜ b t U := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    have he := sum_le_sum (s:=away D R (p*t) (2*u)) fun _ hU => weight_on R hb (2*u) t hU
    exact he.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => (weight_pos _ _ _ _).le))
  have hu' := (penalty_pos b (2*u))
  have hz := level_nonneg H (away D R p u) p c.alpha.le hp.offset.le
    (show (∅:Point n).card ≤ Q by simp)
  apply le_of_mul_le_mul_left _ (show 0 < penalty b (2*u)^t by positivity)
  apply hw.trans
  apply (le_div_iff₀ (fact_pos (p*t))).mpr
    (show _ ≤ Extensions.volume n k 0 (p*t)*(11*penalty b u)^t by
      rw [mul_comm]
      exact hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hx _)
        (volume_pos c.size _ _ _).le)) |>.trans_eq
  rw [ideal,← mul_assoc (penalty b (2*u)^t),← mul_pow,
    show penalty b (2*u)*(11*Real.exp (-(b*u))) = 11*penalty b u by
      rw [penalty,penalty,mul_left_comm,← Real.exp_add]
      congr 2
      ring]
  ring

end
end Typical.Escape
