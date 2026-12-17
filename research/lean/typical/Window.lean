import SecantLimit
import Anchor

/-!
# A single host controls the whole prefix window
-/
namespace Typical.Moments
open Finset Filter Induced Extensions Signal
open scoped Classical Topology
noncomputable section
variable {k p b : ℕ} {β γ K : ℝ}

theorem divided_small (k : ℕ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    divided k 0 γ ≤ divided k β γ := by
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_refl 0) hβ _) (pow_nonneg hγ _)

theorem many_layers (hk : 2 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 2) (hK : 0 ≤ K)
    (P : ∀ n, ℕ → Graph n k → Prop)
    (h : ∀ᶠ n in atTop, ∀ j ≤ cutoff k γ n,
      prob (fails (P n j)) ≤ K * varianceRate (scale k n)) :
    WHP k fun n H => ∀ j ≤ cutoff k γ n, P n j H := by
  have hu := ((scale_top hk).inv_tendsto_atTop).const_mul (3*K)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards [h,(scale_top hk).eventually_ge_atTop 1] with n hn hr
  have hr' : 0 < scale k n := by linarith
  have he := all_tests (range (cutoff k γ n+1)) (P n) (u:=K*varianceRate (scale k n))
    (fun j hj => hn j (Nat.le_of_lt_succ (mem_range.mp hj)))
  refine le_trans (prob_mono ?_) (he.trans ?_)
  · intro H hH
    exact mem_fails.mpr fun hh => mem_fails.mp hH fun j hj =>
      hh j (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hh : (cutoff k γ n:ℝ) + 1 ≤ 3*scale k n := by
    have hl : (cutoff k γ n:ℝ) ≤ γ*scale k n := Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right hg' hr'.le]
  change _ ≤ 3*K*(scale k n)⁻¹
  have hs : 3*scale k n ≤ 3*scale k n^3 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)) (by norm_num)
  apply (mul_le_mul_of_nonneg_right (hh.trans hs) (mul_nonneg hK (variance_pos hr').le)).trans_eq
  rw [varianceRate]
  field_simp

theorem plentiful_whp (hk : 2 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 2)
    (h : divided k 0 γ < k) :
    WHP k (fun n H => ∀ j ≤ cutoff k γ n, Plentiful j H) := by
  obtain ⟨_,_,hs⟩ := sparse_window hk hg' h 2
  apply many_layers hk hg hg' (show (0:ℝ) ≤ 20 by norm_num) (fun _ => Plentiful)
  filter_upwards [hs,collision_window hk,(scale_top hk).eventually_ge_atTop 1] with n h₁ h₂ hr
  intro j hj
  have hr₀ : 0 < scale k n := by linarith
  have he : (j:ℝ) ≤ γ * scale k n :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have hc := h₂ j (he.trans (mul_le_mul_of_nonneg_right hg' hr₀.le))
  exact plentiful_bound (by omega) (h₁ 0 j (by simp) (by simpa using he))
    (variance_low hr) hc.1 hc.2

theorem light_whp (hk : 2 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 2)
    (h : divided k β γ < k) (b : ℕ) (a : ℕ → ℕ)
    (ha : ∀ᶠ n in atTop, (a n:ℝ) ≤ β*scale k n ∧ a n ≤ cutoff k γ n) :
    WHP k (fun n H => ∀ j ≤ cutoff k γ n,
      Light (a n) (j-a n) b (varianceRate (scale k n)) H) := by
  obtain ⟨_,_,hs⟩ := sparse_window hk hg' h b
  apply many_layers hk hg hg' (show (0:ℝ) ≤ 1 by norm_num)
    (fun n j => Light (a n) (j-a n) b (varianceRate (scale k n)))
  filter_upwards [hs,ha,(scale_top hk).eventually_gt_atTop 0] with n h₁ h₂ hr j hj
  have hs : a n + (j-a n) ≤ cutoff k γ n := by omega
  rw [one_mul]
  exact light_bound (by omega) (h₁ _ _ h₂.1 ((Nat.cast_le.mpr hs).trans (Nat.floor_le
    (mul_pos hg hr).le)))

theorem anchor_light (hk : 2 ≤ k) (hb : 0 < β) (hβ : β < γ) (hg' : γ ≤ 2)
    (h : divided k β γ < k) (p b : ℕ) :
    WHP k (fun n H => ∀ j ≤ cutoff k γ n,
      Light (anchor k p β n) (j-anchor k p β n) b (varianceRate (scale k n)) H) := by
  apply light_whp hk (hb.trans hβ) hg' h b (anchor k p β)
  filter_upwards [(scale_top hk).eventually_gt_atTop 0] with n hr
  exact ⟨(Nat.cast_le.mpr (anchor_le _ _ _ _)).trans (Nat.floor_le (by positivity)),
    (anchor_le _ _ _ _).trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hβ.le hr.le))⟩

end
end Typical.Moments
