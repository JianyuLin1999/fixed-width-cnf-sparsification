import SplitFifthTrace
import SplitFifthMiddle

/-!
# The upper line on the fifth grid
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

theorem Family.fifth_near (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q) (prior : FifthPrior W w f T J)
    (hu : left W w f T J ≤ m+4/5) (hx : extra W w f J P ≤ 6/5) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  by_cases he : J ⊆ P ∪ Q
  · simpa only [mul_one] using h.whole p
      (Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he)
      prior.high (by norm_num) hu
  obtain ⟨i,hi,hh⟩ := not_subset.mp he
  obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hh)
  have ht := h.advance p hi hip hiq prior.high (by norm_num) zero_le_one hy
    (m:=m) (k:=0) (by norm_num; linarith [h.gain p.first])
  rw [pow_zero,div_one,mul_one,factor_low (by linarith)] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem Family.fifth_upper (h : Family W w f T) (g : OnGrid w 5)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m) :
    Level W w f T J m (4/5) 1 := by
  intro hu
  by_cases hc : 1 < J.card
  case neg => exact fifth_single (le_of_not_gt hc) (by omega) (by norm_num)
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  have cut := g.fifth_choice W f J P
  rcases cut 6 with hx|hx
  · rw [mul_one]
    exact h.fifth_near p hy prior hu (by push_cast at hx; exact hx)
  rcases cut 7 with h₇|h₇
  · rw [mul_one]
    exact h.fifth_seven p hy prior hm hu (by push_cast at *;linarith)
  rcases cut 8 with h₈|h₈
  · exact h.fifth_sum p hy prior hu 1 (8/5) (.lower (by omega)) (by omega)
      (by push_cast at h₈;exact h₈) (by push_cast at *;linarith) (by norm_num)
  rcases cut 9 with h₉|h₉
  · exact h.fifth_sum p hy prior hu 1 (9/5) (.integer (by omega)) (by omega)
      (by push_cast at h₉;exact h₉) (by push_cast at *;linarith) (by norm_num)
  rcases le_total (extra W w f J P) 3 with h₃|h₃
  · exact h.fifth_sum p hy prior hu 2 3 .upper (by omega)
      h₃ (by push_cast at *;linarith) (by norm_num)
  exact h.fifth_far p hy prior hu hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
