import DegreeProject

/-!
# Exponential avoidance from a fractional matching at any rank
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

theorem projected (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hj : u*a ≤ jointLoss a a) (hp : Packed H f)
    (hn : ∀ E ∈ H, (E ∩ W).Nonempty) :
    law W a (safe H W) ≤ Real.exp (-score a u f H W) := by
  induction W using Finset.induction_on generalizing H with
  | empty =>
    have h : H = ∅ := eq_empty_iff_forall_notMem.mpr fun E he => by simpa using hn E he
    subst H
    simp [law,op,safe,score]
  | @insert v W hv ih =>
    let A := H.filter fun E => v ∉ E
    let B := H.filter fun E => v ∈ E
    have hA : ∀ E ∈ A, (E ∩ W).Nonempty := by
      intro E he
      have h := hn E (mem_filter.mp he).1
      rwa [inter_insert_of_notMem (mem_filter.mp he).2] at h
    have h₁ := mul_le_mul_of_nonneg_left (ih (hp.sub (filter_subset _ _)) hA)
      (sub_nonneg.mpr (chance_top a).le)
    rw [section_step hv,split]
    by_cases h : ∀ E ∈ H, (E ∩ W).Nonempty
    · have h₂ := ih hp h
      have hs : score a u f H W = score a u f A W + score a u f B W := by
        exact (sum_filter_add_sum_filter_not H (fun E => v ∈ E)
          (fun E => a*f E*u^((E ∩ W).card-1))).symm.trans (add_comm _ _)
      rw [hs] at h₂
      rw [lift_price hv h]
      obtain ⟨hb,hb'⟩ := at_point hp ha.le hu hu' v W
      exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (chance_nn ha.le))).trans
        (mix ha hj hb hb' _)
    · rw [zero_section h,mul_zero,add_zero]
      refine h₁.trans ?_
      have h₂ := (at_point hp ha.le hu hu' v (insert v W)).2
      rw [chance,sub_sub_cancel,←Real.exp_add,Real.exp_le_exp]
      change -a + -score a u f A W ≤ -(score a u f A W + score a u f B (insert v W))
      change score a u f B (insert v W) ≤ a at h₂
      linarith

theorem packing (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hj : u*a ≤ jointLoss a a) (hb : Based H W) (hp : Packed H f) :
    (∑ E ∈ H, a * f E * u^(E.card-1)) ≤ loss (odds a) H W := by
  have he (E) (h : E ∈ H) := inter_eq_left.mpr (hb E h).2
  have hs : safe H W = okay H := by
    funext X
    unfold safe okay Legal
    congr 1
    ext
    exact ⟨fun h E hE => by simpa only [he E hE] using h E hE,
      fun h E hE => by simpa only [he E hE] using h E hE⟩
  have hm := projected ha hu hu' hj hp (W:=W) fun E h => (he E h).symm ▸ (hb E h).1
  obtain ⟨h₁,h₂⟩ := log_okay (fun E h => (hb E h).1) ha.le W
  rw [hs,←Real.log_le_iff_le_exp h₁,h₂,neg_le_neg_iff] at hm
  refine le_trans (le_of_eq ?_) hm
  exact sum_congr rfl fun E h => by rw [he E h]

end
end Flagship.Containers.Routing.Degree
