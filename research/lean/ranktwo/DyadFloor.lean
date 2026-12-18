import DyadPin

/-!
# The lower bound on available mass and its structural consequences
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem segment (hu : 0 < u) (hb : 0 ≤ b) (hbu : b ≤ u) (x : ℝ) :
    (1-exp (-(u*x))) * (b/u) ≤ 1-exp (-(b*x)) := by
  have ha := convexOn_exp.2 (Set.mem_univ (-(u*x))) (Set.mem_univ 0)
    (div_nonneg hb hu.le) (sub_nonneg.mpr ((div_le_one hu).mpr hbu))
    (show b/u+(1-b/u)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at ha
  rw [show b/u * -(u*x) = -(b*x) by field_simp] at ha
  linarith

theorem pin_floor (hb' : Based H W) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (hb : 0 ≤ b) (hu : b ≤ t) (h : Exposed H W w t b) (hv : v ∈ W) :
    b/t * survive H W w t ≤ allow H W w t v := by
  have ha := h {v} (singleton_subset_iff.mpr hv)
  rw [sum_singleton] at ha
  have he := (pin_identity hw ht.le hv (H:=H)).trans (add_le_add ha le_rfl)
  have hf := mul_le_mul_of_nonneg_right (segment ht hb hu (w v))
    (Profile.safe hb' ht.le (fun v _ => hw v)).1.le
  have hq : 0 < 1-exp (-(t*w v)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht (hw _))))
  exact le_of_mul_le_mul_left (by linarith) hq

theorem no_loops (hb' : Based H W) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (hb : 0 < b) (hu : b ≤ t) (h : Exposed H W w t b) : Loopless H := by
  intro v hv
  have hm := pin_floor hb' hw ht hb.le hu h (singleton_subset_iff.mp (hb' _ hv).2)
  have ha : allow H W w t v = 0 := by
    unfold allow
    rw [←Profile.fixed W w t 0]
    exact mean_congr fun X _ => if_neg (fun hl =>
      hl _ hv (singleton_subset_iff.mpr (mem_insert_self _ _)))
  exact (mul_pos (div_pos hb ht)
    (Profile.safe hb' ht.le (fun v _ => hw v)).1).not_ge (hm.trans ha.le)

theorem cap_degree (hm : 1 ≤ M) (ht : 0 < t) (ht' : t ≤ M^4)
    (hb : 1/2 ≤ b) (hd : 0 ≤ δ) (h : b/t ≤ exp (-(b*δ))) :
    δ ≤ 10*M := by
  have hp : 0 < M := by linarith
  have ha := log_le_log (show 0 < 1/(2*t) by positivity)
    (show 1/(2*t) ≤ exp (-(b*δ)) from le_trans (by field_simp; linarith) h)
  rw [one_div,log_inv,log_mul (by norm_num) ht.ne',log_exp] at ha
  have hc := log_le_log ht ht'
  rw [log_pow] at hc
  norm_num at hc
  nlinarith [log_le_sub_one_of_pos hp,log_two_lt_d9, mul_le_mul_of_nonneg_right hb hd]

end
end Flagship.Containers.Routing.Precision.Dyad
