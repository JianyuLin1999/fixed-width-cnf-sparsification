import SplitFifthLower

/-!
# Counting the outside trace exactly at cost seven fifths
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

variable {A C : ℝ}

theorem FifthPrior.scaled (prior : FifthPrior W w f T J)
    (r : ℕ) (slot : FifthLine (m-r) s C) (hr : r ≤ m)
    (hp : P ⊂ J) (hu : left W w f T P ≤ (m:ℝ)-r+s) :
    (P.card:ℝ) ≤ (2:ℝ)^m*C/2^r := by
  have hh := prior P hp slot (by rw [Nat.cast_sub hr]; exact hu)
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^r)).trans_eq ?_
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hr]

theorem Family.fifth_trace (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m)
    (hu : left W w f T J ≤ m+4/5) (hx : extra W w f J P = 7/5)
    (he : ¬ J ⊆ P ∪ Q) (a : FifthLine (m-1) s A) (b : FifthLine (m-2) t C)
    (hs : 2/5 ≤ s) (ht : 2/5 ≤ t) (hc : 0 ≤ C) :
    (J.card:ℝ) ≤ (2:ℝ)^m*A/2 + (7/3)*((2:ℝ)^m*C/4) := by
  obtain ⟨i,hi,ho⟩ := not_subset.mp he
  obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr ho)
  have ha := prior.scaled 1 a (by omega) p.first.sub (by
    push_cast
    linarith [left_drop (T:=T) p.first hx.ge])
  have hb := h.loss p hi hip hiq
    (show 0 ≤ (2:ℝ)^m*C/2^2 by positivity) (by
      intro R hr
      refine prior.scaled 2 b (by omega) (ssubset_trans hr.sub p.second.sub) ?_
      push_cast
      linarith [left_drop (T:=T) p.second hy,h.price_drop hr])
  have hn := h.sides p
  rw [hx] at hn hb
  linarith

/-- Integer rounding is needed at the first two levels. From level
five on, the 7/8 bound applies to the side and its one-step trace. -/
theorem Family.fifth_seven (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m)
    (hu : left W w f T J ≤ m+4/5) (hx : extra W w f J P = 7/5) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  by_cases he : J ⊆ P ∪ Q
  · simpa only [mul_one] using h.whole p
      (Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he)
      prior.high (by norm_num) hu
  rcases eq_or_lt_of_le hm with hm'|hm'
  · subst m
    have ht := h.fifth_trace p hy prior hm hu hx he .upper .upper
      (by norm_num) (by norm_num) (by norm_num)
    have hn : J.card < 9 := by exact_mod_cast (show (J.card:ℝ) < 9 by linarith)
    exact_mod_cast (show J.card ≤ 2^3 by omega)
  rcases eq_or_lt_of_le (show 4 ≤ m by omega) with hm''|hm''
  · subst m
    have ht := h.fifth_trace p hy prior hm hu hx he (.middle (by omega)) .upper
      le_rfl (by norm_num) (by norm_num)
    have hn : J.card < 17 := by exact_mod_cast (show (J.card:ℝ) < 17 by linarith)
    exact_mod_cast (show J.card ≤ 2^4 by omega)
  have ht := h.fifth_trace p hy prior hm hu hx he (.middle (by omega)) (.middle (by omega))
    le_rfl le_rfl (by norm_num)
  linarith [show 0 ≤ (2:ℝ)^m by positivity]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
