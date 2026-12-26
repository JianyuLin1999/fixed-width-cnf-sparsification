import HeavyActive

/-!
# Sharp avoidance with one unrestricted weight per edge

The first block is sampled at time `t`, and its weights are at least one.
The second block is sampled at any time in `[0,t]`. Its weights can be
arbitrarily small, and a vertex can belong to arbitrarily many edges.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}

variable {A B : Finset V} {s : ℝ}

theorem two_times (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hd : Disjoint B A) (hH : ranked H (B ∪ A) (k+1)) (hw : ∀ v, 0 < w v)
    (hh : ∀ v ∈ A, 1 ≤ w v) (hl : ∀ E ∈ H, (E ∩ B).card ≤ 1)
    (hc : Costly H w T) :
    trial H A B w t s ∅ ≤ value t k T s := by
  induction A using Finset.strongInductionOn generalizing H T s with
  | _ A ih =>
    have ho : ∀ x, 0 ≤ x → x ≤ t → ∀ v ∈ A,
        trial (outside H {v}) (A \ {v}) B w t x ∅ ≤ value t k (T-w v) x := by
      intro x hx hxt v hv
      have hlt : A \ {v} ⊂ A := by rw [sdiff_singleton_eq_erase]; exact erase_ssubset hv
      have hr := outside_rank hH {v}
      rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint
        (hd.mono_right (singleton_subset_iff.mpr hv))] at hr
      have hb := outside_budget hw hc {v}
      rw [sum_singleton] at hb
      exact ih _ hlt hx hxt (hd.mono_right sdiff_subset) hr
        (fun u hu => hh u (mem_sdiff.mp hu).1)
        (fun E he => hl E (mem_filter.mp he).1) hb
    by_cases h : ∃ E ∈ H, E ⊆ A
    · obtain ⟨E,he,hE⟩ := h
      have hp := cap_pos ht k hst
      have hm := (miss_mono ht (hH E he).2.2).trans (cap_lower ht k hst)
      have hn := scan hw ht hs he (S:=∅) (Y:=E) (by simp) hE hh hp hm (ho s hs hst)
      exact le_of_mul_le_mul_left (hn.trans (mul_le_mul_of_nonneg_right hm (exp_nonneg _))) hp
    exact active_bound ht hs hst hH hw hh hc (active_cover hH hl h) ho

theorem partition (H : Graph V) (W : Finset V) (w : V → ℝ)
    (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 1) :
    ∃ A B : Finset V, Disjoint B A ∧ B ∪ A = W ∧ (∀ v ∈ A, 1 ≤ w v) ∧
      ∀ E ∈ H, (E ∩ B).card ≤ 1 := by
  let B := W.filter (fun v => w v < 1)
  have hB : B ⊆ W := filter_subset _ _
  have hd : Disjoint B (W \ B) := disjoint_sdiff_self_right
  have he := union_sdiff_of_subset hB
  have hh : ∀ v ∈ W \ B, 1 ≤ w v := by
    intro v hv
    obtain ⟨hW,hn⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hW,h⟩)
  have hl' : ∀ E ∈ H, (E ∩ B).card ≤ 1 := by
    intro E hE
    refine le_trans (card_le_card ?_) (hl E hE)
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨h₁,(mem_filter.mp h₂).2⟩
  exact ⟨W \ B,B,hd,he,hh,hl'⟩

theorem mixed (hr : 1 ≤ r) (ht : 0 ≤ t) (hH : ranked H W r)
    (hw : ∀ v, 0 < w v) (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 1)
    (hc : Costly H w T) :
    survive H W w t ≤ (1-(1-exp (-t))^r)^T := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨A,B,hd,he,hh,hl'⟩ := partition H W w hl
  have h := two_times ht ht le_rfl hd (k:=k) (H:=H) (by rwa [he]) hw hh hl' hc
  rw [trial_same hd,he,value,cap_diag] at h
  rw [←miss,rpow_def_of_pos (miss_pos ht hr)]
  exact h

theorem independent (hr : 1 ≤ r) (ht : 0 ≤ t) (hH : ranked H W r)
    (hw : ∀ v, 0 < w v) (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 1)
    (hc : ∀ G, Covers G H → T ≤ ∑ E ∈ G, ∏ v ∈ E, w v) :
    independent_probability W H (fun i => 1-exp (-(t*w i))) ≤
      (1-(1-exp (-t))^r)^T := by
  rw [←law_formula]
  exact mixed hr ht hH hw hl (lower hw hc)

end
end Flagship.Containers.Routing.Precision.Heavy
