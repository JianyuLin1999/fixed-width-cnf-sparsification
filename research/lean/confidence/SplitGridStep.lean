import SplitGridCut

/-!
# Three possible ranges for the smaller row charge
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

theorem Family.grid_small (h : Family W w f T) (g : GridGap w s)
    (p : Match f J P Q) (prior : Prior W w f T J s 1)
    (hx : extra W w f J P ≤ 4/3) (hu : left W w f T J ≤ m+s) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  by_cases he : J ⊆ P ∪ Q
  · simpa only [mul_one] using h.whole p
      (Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he)
      prior g.upper hu
  obtain ⟨i,hi,hh⟩ := not_subset.mp he
  obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hh)
  have ha := h.translate prior g.upper p.first.sub p.first.ne (m:=m) (k:=1)
    (by push_cast; linarith [h.price_drop p.first])
  have hb := (h.step p hi hip hiq prior g.upper zero_le_one
    (m:=m) (k:=0) (by norm_num; linarith [h.price_drop p.second])).2
  simp only [pow_zero, pow_one, div_one, mul_one] at ha hb
  linarith [h.sides p,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg Q.card)]

theorem Family.grid_middle (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (tight : IntegerPrior W w f T J)
    (hx : 1+s ≤ extra W w f J P) (hx' : extra W w f J P ≤ 5/3)
    (hu : left W w f T J ≤ m+s) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  have hp := left_drop (T:=T) p.first hx
  have hq := left_drop (T:=T) p.second (hx.trans hy)
  have hn := h.sides p
  have hh := mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℝ) Q.card)
  match m with
  | 0 =>
    norm_num at hu
    linarith [h.remaining p.first.ne]
  | 1 =>
    norm_num at hu
    have ha := (h.binary P).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show left W w f T P ≤ 0 by linarith))
    have hb := (h.binary Q).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show left W w f T Q ≤ 0 by linarith))
    rw [Real.rpow_zero] at ha hb
    have hc : J.card < 3 := by
      have : (J.card:ℝ) < 3 := by linarith
      exact_mod_cast this
    rw [pow_one]
    exact_mod_cast Nat.le_of_lt_succ hc
  | m+2 =>
    push_cast at hu
    have ha := tight _ p.first.sub m (by linarith)
    have hb := tight _ p.second.sub m (by linarith)
    rw [pow_add]
    linarith

theorem Family.grid_large (h : Family W w f T) (g : GridGap w s)
    (p : Match f J P Q) (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : Prior W w f T J s 1)
    (hx : 2 ≤ extra W w f J P) (hu : left W w f T J ≤ m+s) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  rcases le_total (2+s) (extra W w f J P) with he|he
  · exact h.far p hy hu g.lower g.upper.le he
  have ha := h.translate prior g.upper p.first.sub p.first.ne (m:=m) (k:=2)
    (by push_cast; linarith [left_drop (T:=T) p.first hx])
  have hb := h.translate prior g.upper p.second.sub p.second.ne (m:=m) (k:=2)
    (by push_cast; linarith [left_drop (T:=T) p.second (hx.trans hy)])
  have hh : extra W w f J P ≤ 3 := by linarith [g.upper]
  linarith [h.sides p,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg Q.card)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
