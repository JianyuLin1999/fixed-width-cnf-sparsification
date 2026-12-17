import BoxStep

/-!
# Entropy as a decreasing potential along the covering process
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real


theorem log_price (hx : 0 < x) (hy : 0 < y) :
    x*(log y-log x) ≤ y-x := by
  rw [←log_div hy.ne' hx.ne']
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans_eq
    (by rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one])

namespace State
variable (t : State)

theorem tangent {z : State} (ha : z.a = t.a) :
    (t.p-z.p)*t.rate ≤ t.potential-z.potential := by
  have hv := div_pos z.θ_pos t.θ_pos
  have hp := log_price z.red_pos (mul_pos t.red_pos hv)
  have hq := log_price t.white_pos (mul_pos t.white_pos hv)
  rw [log_mul t.red_pos.ne' hv.ne',log_div z.θ_pos.ne' t.θ_pos.ne'] at hp
  rw [log_mul t.white_pos.ne' hv.ne',log_div z.θ_pos.ne' t.θ_pos.ne'] at hq
  have he : t.p*(z.θ/t.θ) - z.p + (t.a*(z.θ/t.θ) - t.a) = 0 := by
    rw [sub_add_sub_comm,←add_mul,show t.p+t.a = t.θ from rfl,mul_div_cancel₀ _ t.θ_pos.ne',
      ←ha]
    exact sub_self _
  unfold potential rate
  rw [log_div t.θ_pos.ne' t.red_pos.ne',ha]
  have hh := (add_le_add hp hq).trans_eq he
  unfold θ at *
  rw [ha] at hh ⊢
  linarith

theorem split :
    t.potential = t.p * log (t.θ/t.p) + t.a*log (t.θ/t.a) := by
  rw [log_div t.θ_pos.ne' t.red_pos.ne',log_div t.θ_pos.ne' t.white_pos.ne']
  unfold potential θ
  ring

theorem ppos : 0 < t.potential := by
  rw [split]
  exact add_pos (mul_pos t.red_pos t.lpos) (mul_pos t.white_pos
    (log_pos ((one_lt_div t.white_pos).mpr (lt_add_of_pos_left _ t.red_pos))))

theorem at_most (z : State) (hp : z.p ≤ t.p) :
    t.rate ≤ log (1/z.p) := by
  refine log_le_log (div_pos t.θ_pos t.red_pos) ?_
  exact div_le_div₀ (by norm_num) t.θ_le z.red_pos hp

end State

def start (p : ℝ) (hp : 0 < p) (h : p < 1) : State :=
  ⟨p,1-p,hp,sub_pos.mpr h,by linarith⟩

def entropy (p : ℝ) := -(p*log p + (1-p)*log (1-p))

theorem initial_entropy (hp : 0 < p) (h : p < 1) : (start p hp h).potential = entropy p := by
  simp [State.potential,State.θ,start,entropy]
  ring

end
end Typical.Boxes
