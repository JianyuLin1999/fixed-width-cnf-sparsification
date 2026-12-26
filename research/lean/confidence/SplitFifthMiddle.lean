import SplitFifthLower

/-!
# Controlling the first middle level by simultaneous projection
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

theorem Family.fifth_project (h : Family W w f T) (p : Match f J P Q)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (hu : left W w f T J ≤ 3+2/5)
    (hx : extra W w f J P = 1) (hy : extra W w f J Q = 1) :
    (J.card:ℝ) ≤ 7 := by
  have ht := h.sides p
  rw [hx,one_mul] at ht
  have he : P ∪ Q = J := by
    apply eq_of_subset_of_card_le (union_subset p.first.sub.1 p.second.sub.1)
    rw [card_union_of_disjoint p.apart]
    exact_mod_cast ht
  refine (h.project_bound p he hx hy hs hf).trans ?_
  have hz : left W w f T J - 1 ≤ 2+2/5 := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hz).trans ?_
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  norm_num
  linarith [chord (show 0 ≤ (2:ℝ)/5 by norm_num) (by norm_num)]

/-- At level 3+2/5 the middle bound is not yet available to the
children. An extra grid step on Q suffices unless both costs are one. -/
theorem Family.fifth_unit (h : Family W w f T) (g : OnGrid w 5)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (p : Match f J P Q) (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m)
    (hu : left W w f T J ≤ m+2/5) (hx : extra W w f J P = 1) :
    (J.card:ℝ) ≤ (2:ℝ)^m*(7/8) := by
  rcases eq_or_lt_of_le hm with he|he
  case inr =>
    exact h.fifth_sum p hy prior hu 1 1 (.middle (by omega))
      (by omega) hx.le (by push_cast;linarith) (by norm_num)
  subst m
  push_cast at hu
  rcases g.fifth_choice W f J Q 5 with hq|hq
  · exact (h.fifth_project p hs hf hu hx (by push_cast at hq;linarith)).trans (by norm_num)
  push_cast at hq
  have ha := prior P p.first.sub (.upper (m:=2)) (by
    push_cast
    linarith [left_drop (T:=T) p.first hx.ge])
  have hb := prior Q p.second.sub (.lower (m:=2) (by decide)) (by
    push_cast
    linarith [left_drop (T:=T) p.second hq])
  have hn := h.sides p
  rw [hx] at hn
  linarith

theorem Family.fifth_middle (h : Family W w f T) (g : OnGrid w 5)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m) :
    Level W w f T J m (2/5) (7/8) := by
  intro hu
  by_cases hc : 1 < J.card
  case neg => exact fifth_single (le_of_not_gt hc) (by omega) (by norm_num)
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  have cut := g.fifth_choice W f J P
  rcases cut 5 with hx|hx
  · exact h.fifth_unit g hs hf p hy prior hm hu
      (by push_cast at hx;linarith [h.gain p.first])
  rcases cut 6 with h₆|h₆
  · exact h.fifth_sum p hy prior hu 1 (6/5) (.lower (by omega)) (by omega)
      (by push_cast at h₆;exact h₆) (by push_cast at *;linarith) (by norm_num)
  rcases cut 7 with h₇|h₇
  · exact h.fifth_sum p hy prior hu 1 (7/5) (.integer (by omega)) (by omega)
      (by push_cast at h₇;exact h₇) (by push_cast at *;linarith) (by norm_num)
  rcases cut 11 with h₁|h₁
  · exact h.fifth_sum p hy prior hu 2 (11/5) .upper (by omega)
      (by push_cast at h₁;exact h₁) (by push_cast at *;linarith) (by norm_num)
  exact h.fifth_far p hy prior hu hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by push_cast at *;linarith)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
