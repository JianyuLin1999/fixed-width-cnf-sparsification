import HitAverage

/-!
# Vanishing logarithmic losses for a sublinear deletion
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

theorem log_vanish (ha : 0 < a) (x : ℝ) :
    Tendsto (fun n : ℕ => rate n a * (Real.log n + x)) atTop (𝓝 0) := by
  have hh := half_pos ha
  have h : Tendsto (fun n : ℕ => rate n a * Real.log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate_vanish hh) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact mul_nonneg (rate_pos hn _).le (Real.log_nonneg (by exact_mod_cast hn))
    filter_upwards [eventually_gt_atTop (0:ℕ),log_small hh 1] with n hn hl
    rw [one_mul] at hl
    refine (mul_le_mul_of_nonneg_left hl (rate_pos hn _).le).trans_eq ?_
    rw [show a = a/2+a/2 from (add_halves _).symm,rate_add hn,add_halves,mul_assoc]
    have he : rate n (a/2) * (n:ℝ)^(a/2) = 1 := by
      rw [rate,←Real.rpow_add (by positivity),neg_add_cancel,Real.rpow_zero]
    rw [he,mul_one]
  simpa only [zero_mul,add_zero,mul_add] using h.add ((rate_vanish ha).mul_const x)

theorem log_scale (ha : 0 < a) (x : ℝ) :
    Tendsto (fun n : ℕ => Universality.scale n * rate n a * (Real.log n+x)) atTop (𝓝 0) := by
  have h := (scale_vanish (half_pos ha)).mul (log_vanish (half_pos ha) x)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mul_assoc _ (rate n _) (rate n _ * _),←mul_assoc (rate n _),
    ←rate_add hn,add_halves,mul_assoc]

theorem leftover (hx : 0 < x) (hx' : x < 1) (hd : 0 < d) :
    Tendsto (fun n : ℕ => n - oneSize n d x) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (2*N),chunk_residue hx hd hx'] with n hn hm
  have := Nat.le_mul_of_pos_right (oneSize n d x) hd
  have := hm.1
  omega

theorem fraction (hx : 0 < x) (hx' : x < 1) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (oneSize n d x : ℝ)/n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n =>
    ha.trans_le (by positivity),?_⟩
  intro a ha
  filter_upwards [eventually_gt_atTop (0:ℕ),chunk_small hx hd hx' (half_pos ha)] with n hn hh
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr hh |>.trans_lt (half_lt_self ha)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
