import DegreeLong
import PivotalTrade

/-!
# Combining a short-edge cover with a direct payment for a second family
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

omit [DecidableEq V] in
theorem subset_loss (ha : 0 ≤ a) (hb : Based H W) (hs : G ⊆ H) :
    loss (odds a) G W ≤ loss (odds a) H W := by
  obtain ⟨h₁,h₂⟩ := log_okay (fun E he => (hb E he).1) ha W
  obtain ⟨_,h₃⟩ := log_okay (H:=G) (fun E he => (hb E (hs he)).1) ha W
  have ht : law W a (okay H) ≤ law W a (okay G) := by
    refine law_mono ha fun X _ => ?_
    by_cases hl : Legal H X
    · have hg : Legal G X := fun E he => hl E (hs he)
      simp [okay,hl,hg]
    · rw [okay,if_neg hl,okay]
      split <;> norm_num
  have h := Real.log_le_log h₁ ht
  rwa [h₂,h₃,neg_le_neg_iff] at h

theorem join (ha : 0 < a) (hq : 0 < q) (hb : 0 < b) (hc : 0 < c)
    (hw : Based (A ∪ B) W)
    (hA : Pays A W q a (a/(b*q))) (hB : Pays B W q a (a/(c*q))) :
    Pays (A ∪ B) W q a (a/((b+c)*q)) := by
  obtain ⟨F,hf,h₁⟩ := hA
  obtain ⟨G,hg,h₂⟩ := hB
  refine ⟨_,covers_joint hf hg,?_⟩
  have h₃ := h₁.trans (subset_loss ha.le hw subset_union_left)
  have h₄ := h₂.trans (subset_loss ha.le hw subset_union_right)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₃ h₄ ⊢
  have h : bill q (F ∪ G) ≤ bill q F + bill q G := subadd (fun _ => hq.le) _ _
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h ha.le]

theorem blend (ha : 0 < a) (ha' : a ≤ 1) (hq : 0 < q) (hb : 0 < b) (hc : 0 < c)
    (hw : Based (A ∪ B) W) (hA : Pays A W q a (a/(b*q)))
    (hB : Thin B q a (1/c)) : Pays (A ∪ B) W q a (a/((b+c)*q)) := by
  have h : Based B W := fun E he => hw E (mem_union_right _ he)
  refine join ha hq hb hc hw hA ⟨_,own_cover (fun E he => (h E he).1),?_⟩
  rw [show a/(c*q) = 1/c*(a/q) by field_simp]
  exact direct h ha ha' hq hB

theorem short (hr : ranked H W m) (hm : 0 < m) (hq : 0 < q)
    (hx : 3*(m:ℝ)*q ≤ a) : Pays H W q a (a/(3*q)) := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hx
  refine Pivotal.trade hr hm hq (x:=1) one_pos (by positivity) ?_
  rw [add_mul,mul_right_comm (a/(3*q)),show a/(3*q)*q = a/3 by field_simp]
  nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le ha.le]

end
end Flagship.Containers.Routing.Degree
