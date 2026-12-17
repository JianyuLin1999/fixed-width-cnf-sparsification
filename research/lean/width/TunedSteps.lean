import TunedObstruction

/-!
# Bracketing a target rate between successive label dimensions
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


theorem Valid.mono (a : Valid k d) (h : d ≤ n) : Valid k n :=
  ⟨a.hk,a.hd.trans h,a.room.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem scale_up (k d : ℕ) : capacity k d ≤ capacity k (d+1) := by
  unfold capacity
  gcongr <;> omega

theorem cap_one (a : Valid k d) : 1 ≤ capacity k d := by
  unfold capacity
  have := a.hk
  have := a.hd
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ min k d by omega)) (by exact_mod_cast (show 1 ≤ d by omega))

theorem step (hk : 0 < k) (d : ℕ) : rate k d ≤ 32 * rate k (d+1) := by
  have hp := height_pos hk d
  have h : height k (d+1) = 32 * height k d := by
    unfold height
    rw [show 5*(d+1) = 5*d+5 by omega,pow_add]
    ring
  unfold rate epsilon
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_left (scale_up k d) factor_pos.le
  field_simp
  linarith only [hh]

theorem eventual (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, rate k d < ε := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (r := (32 : ℝ)) (by norm_num)).const_mul (factor / 2)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const he] with d hd
  refine lt_of_le_of_lt ?_ hd
  unfold rate epsilon height
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,show (2:ℝ)^5 = 32 by norm_num,pow_one]
  have h₁ := mul_le_mul_of_nonneg_left (capacity_le k d) factor_pos.le
  field_simp
  linarith only [h₁]

theorem bracket (a : Valid k n) (he : 0 < ε) (he' : ε ≤ rate k n) :
    ∃ d, n ≤ d ∧ Valid k d ∧ ε ≤ rate k d ∧ rate k (d+1) < ε ∧ rate k d < 32*ε := by
  have hh : ∃ d, n ≤ d ∧ rate k d < ε :=
    ((eventually_ge_atTop n).and (eventual a.positive he)).exists
  obtain ⟨hl,h⟩ := Nat.find_spec hh
  have hn : n < Nat.find hh := hl.lt_of_ne (by intro heq; rw [← heq] at h; exact he'.not_gt h)
  let d := Nat.find hh - 1
  have hd : n ≤ d := by unfold d;omega
  have ht : ε ≤ rate k d := le_of_not_gt fun h₀ => Nat.find_min hh
    (show d < Nat.find hh by unfold d;omega) ⟨hd,h₀⟩
  have hv : rate k (d+1) < ε := by rw [show d+1 = Nat.find hh by unfold d;omega]; exact h
  exact ⟨d,hd,a.mono hd,ht,hv,(step a.positive d).trans_lt (by gcongr)⟩

end
end Flagship.Tuned
