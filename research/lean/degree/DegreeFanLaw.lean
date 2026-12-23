import DegreeFan
import ResponseLaw

/-!
# Adding the arms preserves unit price and can raise the hit probability only on a specified event
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem fan_heavy (W T : Finset V) (z : Fin m) :
    Heavy (1/m) 1 (fan W T z) := by
  intro G hg
  let A := blow {W} m
  let J := G.filter fun F => ∃ E ∈ A, F ⊆ E
  have hc : Covers J A := by
    constructor
    · intro E he
      obtain ⟨F,hf,hs⟩ := hg.1 E (mem_union_left _ he)
      exact ⟨F,mem_filter.mpr ⟨hf,E,he,hs⟩,hs⟩
    intro F hf
    exact ⟨(hg.2 F (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩
  refine (transversal_heavy ((Nat.zero_le _).trans_lt z.isLt) W J hc).trans ?_
  rw [bill_sum,bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem fan_avoid (hw : W.Nonempty) (ha : 0 ≤ a) (T : Finset V) (z : Fin m) :
    1 - chance (a*m) ^ W.card - chance a ^ T.card ≤
    coin univ (chance a) (okay (fan W T z)) := by
  let A := blow {W} m
  let C := copy T (fun _ => z)
  have hm : 0 < m := (Nat.zero_le _).trans_lt z.isLt
  have h₁ : coin univ (chance a) (okay A) = 1 - chance (a*m) ^ W.card := by
    rw [pad (transversal_rank W hw m).base (subset_univ _) _]
    have h := transversal_probability hm hw (show 0 ≤ a*m by positivity)
    rw [mul_div_cancel_right₀ _ (by positivity),rateCurve,neg_neg,
      Real.exp_log (sub_pos.mpr (pow_lt_one₀ (chance_nn (by positivity))
        (chance_top _) (card_pos.mpr hw).ne'))] at h
    exact h
  have h₂ := sure_edge (subset_univ C) a
  rw [hit,show C.card = T.card from count_copy _ _] at h₂
  rw [←h₁,coin_intensity,coin_intensity,←h₂,←law_const (univ : Finset (V × Fin m)) a 1,
    ←law_sub',←law_sub']
  apply law_mono ha
  intro X _
  have h : Legal A X → Legal {C} X → Legal (fan W T z) X := by
    intro hA hC E he hs
    rcases mem_union.mp he with hg|hg
    · exact hA E hg hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    exact hC C (mem_singleton_self _) (subset_union_left.trans hs)
  unfold okay
  split_ifs <;> first | solve | norm_num | grind

end
end Flagship.Containers.Routing.Degree
