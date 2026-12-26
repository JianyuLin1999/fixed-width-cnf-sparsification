import SplitQuarterLevels

/-!
# Integer estimate for quarter-integral weights
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.level_sum (h : Family W w f T)
    (p : Match f J P Q) (hx : extra W w f J P ≤ x)
    (hy : extra W w f J P ≤ extra W w f J Q)
    {s t A : ℝ} (hu : left W w f T J ≤ t)
    (hl : t - extra W w f J P ≤ s)
    (hb : ∀ R, RowAt f J R → left W w f T R ≤ s → (R.card:ℝ) ≤ A) :
    (J.card:ℝ) ≤ (1+x)*A := by
  have ha := hb _ p.first (by linarith [left_drop (T:=T) (w:=w) (W:=W) p.first le_rfl])
  have hh := hb _ p.second (by linarith [left_drop (T:=T) p.second hy])
  have ht := (h.gain p.first).trans hx
  linarith [h.sides p,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg Q.card),
    mul_le_mul_of_nonneg_left hh (zero_le_one.trans ht)]

theorem Family.level_high (h : Family W w f T)
    (p : Match f J P Q) (hx : extra W w f J P ≤ x)
    (hy : extra W w f J P ≤ extra W w f J Q) (prior : QuarterPrior W w f T J)
    (hu : left W w f T J ≤ t)
    (hl : t - extra W w f J P ≤ m+3/4-2) :
    (J.card:ℝ) ≤ (1+x)*((2:ℝ)^m/4) := by
  refine h.level_sum p hx hy hu hl ?_
  intro R hr ht
  have hh := h.translate prior.high (by norm_num) hr.sub hr.ne (m:=m) (k:=2)
    (by push_cast;exact ht)
  norm_num at hh
  exact hh

theorem Family.level_far (h : Family W w f T)
    (p : Match f J P Q) (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : QuarterPrior W w f T J)
    (hm : 3 ≤ m) (hs : s ≤ 1/4) (hu : left W w f T J ≤ m+s)
    (hx : 2+s ≤ extra W w f J P) :
    (J.card:ℝ) ≤ (2:ℝ)^m * (11/16) := by
  rcases le_total 3 (extra W w f J P) with hh|hh
  · exact h.quarter_far p hy hh (by linarith)
  have he := h.level_sum p hh hy hu (A:=(2:ℝ)^m*(11/16)/4)
    (s:=(m:ℝ)-2) (by linarith) (by
      intro R hr hl
      have ha := prior.int R hr.sub (m-2) (by omega)
        (by rw [Nat.cast_sub (by omega : 2 ≤ m)];push_cast;linarith)
      refine ha.trans_eq ?_
      rw [show (2:ℝ)^m = 2^(m-2)*2^2 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
      ring)
  linarith

theorem Family.quarter_int (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (prior : QuarterPrior W w f T J)
    (hm : 1 ≤ m) : Level W w f T J m 0 (11/16) := by
  intro hu
  rw [add_zero] at hu
  by_cases h₀ : m = 1
  · subst m
    norm_num at hu ⊢
    exact le_trans (by exact_mod_cast h.cut_base hs hu : (J.card:ℝ) ≤ 1) (by norm_num)
  by_cases h₁ : m = 2
  · subst m
    norm_num at hu ⊢
    exact le_trans (by exact_mod_cast h.quarter_three g hs hu : (J.card:ℝ) ≤ 2) (by norm_num)
  have hm' : 3 ≤ m := by omega
  by_cases hc : 1 < J.card
  case neg =>
    have he : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
    have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm
    rw [pow_one] at ht
    linarith
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  rcases (h.gain p.first).eq_or_lt with hx|hx
  · have he := h.level_sum p hx.ge hy hu (A:=(2:ℝ)^(m-1)*(11/16))
      (s:=(m:ℝ)-1) (by linarith) (by
        exact fun _ hr hl => prior.int _ hr.sub _ (by omega)
          (by rw [Nat.cast_sub hm];push_cast;linarith))
    rw [show (2:ℝ)^m = 2^(m-1)*2 by
      rw [←pow_succ,Nat.sub_add_cancel hm]]
    linarith
  by_cases hz : 2 ≤ extra W w f J P
  · exact h.level_far p hy prior hm' (s:=0) (by norm_num) (by linarith) (by linarith)
  have hs' : 5/4 ≤ extra W w f J P ∧ extra W w f J P ≤ 7/4 := by
    unfold extra at *
    rcases g.quarter_cases _ hx.le with h|h|h|h|h|h <;> constructor <;> linarith
  linarith [h.level_high p hs'.2 hy prior hu (m:=m) (by linarith [hs'.1])]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
