import DenseAverage

/-!
# The weighted count drops at a uniform geometric rate
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


theorem no_repeat (hk : 2 ≤ k) (he : E ∈ usable H k W) : E ∉ H := by
  intro hE
  obtain ⟨h,ha⟩ := mem_filter.mp he
  have hi := ha E hE
  rw [inter_self,(mem_powersetCard.mp h).2] at hi
  omega

theorem next_linear (h : LinearEdges H) (ha : accepts H E) : LinearEdges (insert E H) := by
  intro A' hA B' hB hn
  rcases mem_insert.mp hA with rfl|ha' <;> rcases mem_insert.mp hB with rfl|hb'
  · contradiction
  · exact ha B' hb'
  · rw [inter_comm]; exact ha A' ha'
  · exact h _ ha' _ hb' hn

theorem one_set (he : E ∉ H) (S : Finset V) :
    mass (insert E H) S ≤ mass H S - 1/2 * (if E ⊆ S then mass H S else 0) := by
  unfold mass
  by_cases hh : E ⊆ S
  · have hs : induced (insert E H) S = insert E (induced H S) := by
      rw [induced,filter_insert,if_pos hh]; rfl
    rw [if_pos hh,hs,card_insert_of_notMem (show E ∉ induced H S from
      fun h => he (mem_filter.mp h).1),Nat.cast_add,Nat.cast_one,neg_add,Real.exp_add]
    have h : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-((induced H S).card:ℝ))).le]
  · have hs : induced (insert E H) S = induced H S := by
      rw [induced,filter_insert,if_neg hh]; rfl
    rw [hs,if_neg hh,mul_zero,sub_zero]

theorem step (he : E ∉ H)
    (hs : potential H W ≤ 2*(divisor k:ℝ)*score H W E) :
    potential (insert E H) W ≤ Real.exp (-(1/(4*(divisor k:ℝ)))) * potential H W := by
  have hc : potential (insert E H) W ≤ potential H W - 1/2 * score H W E := by
    rw [potential,potential,score,mul_sum,←sum_sub_distrib]
    exact sum_le_sum fun S _ => one_set he S
  have hd : 0 < (divisor k:ℝ) := by exact_mod_cast divisor_pos k
  have hm : 0 ≤ potential H W := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hn : 1/(4*(divisor k:ℝ))*potential H W ≤ 1/2*score H W E := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  exact hc.trans ((show potential H W - 1/2 * score H W E ≤
      (-(1/(4*(divisor k:ℝ)))+1)*potential H W by linarith).trans
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hm))

end
end Flagship.Containers.Routing.Cross.Dense
