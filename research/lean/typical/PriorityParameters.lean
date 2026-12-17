import PriorityFit

/-!
# Allocating space and a sublinear number of masks per ordinary anchor
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}


def tableFraction (m : ℕ) (y z : ℝ) :=
  max (Links.ratio (m+1)) ((1-y+y*FirstWindow.mask (z*m))*Links.ratio m)

theorem pick_width (m : ℕ) (y z : ℝ) (he : 0 < ε) :
    ∃ x : ℝ, tableFraction m y z < x ∧ x^2 < tableFraction m y z ^ 2+ε/2 := by
  obtain ⟨x,hx,hx'⟩ := width_slack (u:=tableFraction m y z) (w:=1)
    (d:=tableFraction m y z^2+ε/2) (by rw [mul_one];linarith)
  rw [mul_one] at hx'
  exact ⟨x,hx,hx'⟩

theorem design_space (hm : 1 ≤ m) (hy : 0 < y) (hz : 0 < z)
    (hx : tableFraction m y z < x) :
    ∃ u w a : ℝ, y*Links.ratio m < u ∧ u*w+(1-y)*Links.ratio m < x ∧ 0 < w ∧
      0 < a ∧ a < Real.log 2 ∧ ∀ᶠ n in atTop, Designed (maskSize u n) (cutoff 2 (z*m) n)
        (maskSize (u*w) n) (copies a n) := by
  have hg : 0 < z*m := mul_pos hz (Nat.cast_pos.mpr hm)
  have hp := Links.ratio_pos m
  have h := (max_lt_iff.mp hx).2
  have h₁ : FirstWindow.mask (z*m) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Links.log2_pos]) hg)
  have h₂ : FirstWindow.mask (z*m) < (x-(1-y)*Links.ratio m)/(y*Links.ratio m) :=
    (lt_div_iff₀ (mul_pos hy hp)).mpr (by linarith only [h])
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min h₁ h₂)
  obtain ⟨v,hv,hv'⟩ := exists_between hw
  have hv₀ := (FirstWindow.mask_pos _).trans hv
  have hw₀ := hv₀.trans hv'
  obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw'
  rw [lt_div_iff₀ (by positivity),mul_comm w] at hw₂
  obtain ⟨u,hu,hu'⟩ := exists_between ((lt_div_iff₀ hw₀).mpr hw₂)
  have h₃ : -Real.log 2 / (z*m) < Real.log v := (Real.lt_log_iff_exp_lt hv₀).mpr hv
  rw [div_lt_iff₀ hg] at h₃
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt Links.log2_pos
    (show -(z*m*Real.log v) < Real.log 2 by linarith))
  obtain ⟨ha₀,ha₁⟩ := max_lt_iff.mp ha
  exact ⟨u,w,a,hu,by linarith [(lt_div_iff₀ hw₀).mp hu'],hw₀,ha₀,ha',
    design_power ((mul_pos hy hp).trans hu) hv₀ hv' hw₁ hg (by linarith)⟩

end
end Typical.Buckets
