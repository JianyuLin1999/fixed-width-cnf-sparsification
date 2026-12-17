import FutureTilt

/-!
# Expected future loss under the tilt
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

theorem tangent (hm : 0 < m) (hy : 0 < y) (hz : 0 < z) (hc : z ≤ y^m)
    (hx : 0 ≤ x) :
    x * -Real.log (x^m) ≤ -Real.log z * x + m*(y-x) := by
  rcases hx.eq_or_lt with he|hp
  · rw [←he]
    simp
    positivity
  have h := Real.log_le_log hz hc
  rw [Real.log_pow] at h
  have hv := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne'] at hv
  have hh := mul_le_mul_of_nonneg_right hv hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  rw [Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right h hp.le,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

theorem aggregate (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 < m) (hb : Based H W) :
    0 < law W a (tilt H W t m) ∧
    law W a (fun X => tilt H W t m X * D H W t X) ≤
      D H W (m*a+t) ∅ * law W a (tilt H W t m) := by
  let f := tilt H W t m
  let y := law W a f
  let d := D H W (m*a+t) ∅
  have hz := Z_pos (by positivity : 0 ≤ (m:ℝ)*a+t) hb.empty_ok W
  have hc := tilt_compare ha ht hm H W
  have hy : 0 < y := by
    refine lt_of_le_of_ne (law_nn ha (fun X => tilt_nn ht H W X m) W) ?_
    intro he
    change 0 = law W a (tilt H W t m) at he
    rw [←he,zero_pow hm.ne'] at hc
    exact hz.not_ge hc
  refine ⟨hy,le_trans (b := law W a (fun X => d * f X + m*(y-f X))) ?_ ?_⟩
  · exact law_mono ha fun X _ => by
      have h := tangent hm hy hz hc (tilt_nn ht H W X m)
      rw [tilt_pow ht hm] at h
      exact h
  rw [law_plus W a (m:ℝ) (fun X => d * f X) (fun X => y-f X),
    law_scale,law_sub' (fun _ => y) f,law_const]
  exact le_of_eq (by change d*y + m*(y-y) = d*y; ring)

end Sprinkle

end
end Flagship.Containers.Routing
