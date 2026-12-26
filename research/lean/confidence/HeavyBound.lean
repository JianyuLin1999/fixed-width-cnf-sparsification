import HeavyScan

/-!
# Sharp weighted avoidance when all prices are at least one
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}


/-- Failure of one edge is enough to start the induction. No disjointness
or degree assumption on the edges is required. -/
theorem bound (hr : 1 ≤ r) (ht : 0 ≤ t) (hH : ranked H W r)
    (hw : ∀ v, 0 < w v) (hh : ∀ v ∈ W, 1 ≤ w v) (hc : Costly H w T) :
    survive H W w t ≤ exp (log (miss t r)*T) := by
  have hp := miss_pos ht hr
  induction W using Finset.strongInductionOn generalizing H T with
  | _ W ih =>
    rcases H.eq_empty_or_nonempty with h|⟨E,he⟩
    · subst H
      have h₀ := hc ∅ (by simp [Hits])
      simp only [Fragments.price,sum_empty] at h₀
      have h₁ := mul_nonneg_of_nonpos_of_nonpos (log_nonpos hp.le (miss_unit ht r)) h₀
      have ho : survive (∅ : Graph V) W w t = 1 := by
        have he : okay (∅ : Graph V) = fun _ => 1 := by ext X; simp [okay,Legal]
        rw [survive,he,fixed]
      rw [ho]
      exact one_le_exp_iff.mpr h₁
    obtain ⟨_,hs,hm⟩ := hH E he
    have ho : ∀ v ∈ W, trial (outside H {v}) (W \ {v}) ∅ w t t ∅ ≤
        exp (log (miss t r)*(T-w v)) := by
      intro v hv
      have hlt : W \ {v} ⊂ W := by rw [sdiff_singleton_eq_erase]; exact erase_ssubset hv
      have hb := outside_budget hw hc {v}
      rw [sum_singleton] at hb
      rw [trial_single]
      exact ih _ hlt (outside_rank hH {v}) (fun u hu => hh u (mem_sdiff.mp hu).1) hb
    have h := scan hw ht ht he (S:=∅) (Y:=E) (by simp) hs hh hp (miss_mono ht hm) ho
    rw [trial_single] at h
    exact le_of_mul_le_mul_left
      (h.trans (mul_le_mul_of_nonneg_right (miss_mono ht hm) (exp_nonneg _))) hp

theorem weighted (hr : 1 ≤ r) (ht : 0 ≤ t) (hH : ranked H W r)
    (hw : ∀ v, 1 ≤ w v) (hc : Costly H w T) :
    survive H W w t ≤ (1 - (1 - exp (-t))^r)^T := by
  rw [←miss,rpow_def_of_pos (miss_pos ht hr)]
  exact bound hr ht hH (fun v => zero_lt_one.trans_le (hw v)) (fun v _ => hw v) hc

end
end Flagship.Containers.Routing.Precision.Heavy
