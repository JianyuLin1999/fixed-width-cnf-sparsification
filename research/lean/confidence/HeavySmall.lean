import HeavyMixed

/-!
# A single fractional unit of budget

For `T ≤ 1`, exposing all the light sites at once gives a sharper bound.
If one of the useful sites arrives, at most `k` unit sites remain to be
tested. If none arrives, we bound the conditional probability by one.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}
variable {A B : Finset V}

theorem conditional (ht : 0 ≤ t) (hw : ∀ v, 0 < w v) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hE : E ∈ H) (hsub : E ⊆ S ∪ Y) (hY : Y ⊆ A) (hk : Y.card ≤ k) :
    mean A w t (fun X => okay H (S ∪ X)) ≤ miss t k := by
  have h := scan (B:=∅) (T:=0) hw ht ht hE hsub hY hh zero_lt_one
    (miss_unit ht Y.card) (fun v _ => by
      rw [log_one,zero_mul,exp_zero]
      exact trial_le_one hw ht ht _ _ _ _)
  have he : trial H A ∅ w t t S = mean A w t (fun X => okay H (S ∪ X)) := by
    unfold trial
    have he' : (fun Y => mean A w t (fun X => okay H (Y ∪ (X ∪ S)))) ∅ =
        mean A w t (fun X => okay H (S ∪ X)) := by
      apply Profile.same _ w t
      intro X _
      rw [empty_union,union_comm]
    simpa only [mean,sum_empty,mul_zero,neg_zero,exp_zero,one_mul,powerset_empty,
      sum_singleton,Profile.line,prod_empty] using he'
  rw [he,one_mul,log_one,zero_mul,exp_zero,mul_one] at h
  exact h.trans (miss_mono ht hk)

theorem active_small (ht : 0 ≤ t) (hd : Disjoint B A)
    (hH : ranked H (B ∪ A) (k+1)) (hw : ∀ v, 0 < w v) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hc : Costly H w T) (ha : Hits (singles (active H A B)) H) :
    survive H (B ∪ A) w t ≤ cap t k (t*T) := by
  let C := active H A B
  have hC : C ⊆ B := filter_subset _ _
  have hM : T ≤ ∑ v ∈ C, w v := by rw [←sites_price]; exact hc _ ha
  let f (S : Finset V) : ℝ := if Disjoint C S then 1 else 0
  have h : mean B w t (fun S => miss t k*1 + (1-miss t k)*f S) ≤ cap t k (t*T) := by
    rw [Profile.linear,Profile.fixed,show mean B w t f = _ from Profile.missing hC w t,
      mul_one,mul_comm (1-miss t k),cap]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hM ht)))
      (sub_nonneg.mpr (miss_unit ht k))) _
  rw [survive,Profile.blocks hd]
  refine le_trans (Profile.monotone ht (fun v _ => (hw v).le) ?_) h
  intro S _
  by_cases he : Disjoint C S
  · rw [show f S = 1 by simp [f,he],mul_one,mul_one,add_sub_cancel]
    refine le_trans (Profile.monotone ht (fun v _ => (hw v).le) ?_) (fixed A w t 1).le
    intro X _
    unfold okay
    split <;> norm_num
  obtain ⟨i,hi,hS⟩ := not_disjoint_iff.mp he
  obtain ⟨E,hE,hv,hA⟩ := (mem_filter.mp hi).2
  have hsub : E ⊆ S ∪ E.erase i := by
    exact (insert_erase hv).symm.subset.trans
      (insert_subset (mem_union_left _ hS) subset_union_right)
  rw [show f S = 0 by simp [f,he],mul_zero,add_zero,mul_one]
  apply conditional ht hw hh hE hsub hA
  rw [card_erase_of_mem hv]
  have hk := (hH E hE).2.2
  omega

/-- The fractional edge bound for a budget of at most one unit. -/
theorem small (ht : 0 ≤ t) (hu : T ≤ 1) (hH : ranked H W (k+1))
    (hw : ∀ v, 0 < w v) (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 1)
    (hc : Costly H w T) :
    survive H W w t ≤ 1 - (1-exp (-(t*T)))*(1-exp (-t))^k := by
  have heq : cap t k (t*T) = 1 - (1-exp (-(t*T)))*(1-exp (-t))^k := by
    unfold cap miss
    ring
  rw [←heq]
  obtain ⟨A,B,hd,he,hh,hl'⟩ := partition H W w hl
  subst W
  by_cases h : ∃ E ∈ H, E ⊆ A
  · obtain ⟨E,he,hA⟩ := h
    rw [survive,Profile.blocks hd]
    refine le_trans ?_ (cap_lower ht k (mul_le_of_le_one_right ht hu))
    refine le_trans (Profile.monotone ht (fun v _ => (hw v).le) ?_)
      (fixed B w t (miss t (k+1))).le
    intro S _
    exact conditional ht hw hh he subset_union_right hA (hH E he).2.2
  exact active_small ht hd hH hw hh hc (active_cover hH hl' h)

end
end Flagship.Containers.Routing.Precision.Heavy
