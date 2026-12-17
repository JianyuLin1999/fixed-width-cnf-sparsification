import HitSlack

/-!
# A joint window for the supply and embedding rounds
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

def budgetRate (n Δ : ℕ) (a : ℝ) :=
  Universality.scale n * sprinkleRate n (Δ+1) a +
    rate n (exponent (Δ+1)+margin (Δ+1))

theorem budget_eq (hn : 0 < n) (Δ : ℕ) (a : ℝ) :
    budgetRate n Δ a = rate n (exponent (Δ+1)) * spare n Δ a := by
  rw [budgetRate,sprinkleRate,spare,rate_add hn,rate_add hn]
  ring

theorem reserve_space (hΔ : 2 ≤ Δ) (ha : 0 < a) (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, window n Δ x + budgetRate n Δ a ≤ window n Δ y := by
  have hb : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  have hv := ((log_scale (show 0 < a/(2*((Δ+1).choose 2:ℝ)) by positivity) y).add
    (log_vanish (margin_pos (show 3 ≤ Δ+1 by omega)) y)).const_mul
      ((Δ+1).choose 2:ℝ)
  rw [zero_add,mul_zero] at hv
  filter_upwards [window_bounds hΔ x,window_bounds hΔ y,eventually_ge_atTop (Δ+1),
    (spare_vanish hΔ ha).eventually_le_const (show (0:ℝ) < 1 by norm_num),
    hv.eventually_le_const (sub_pos.mpr hxy),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1-y)]
    with n hp hq hn ha' hh hl
  rw [budget_eq (by omega)]
  refine gap hΔ hn hp.1 hq.1 hp.2.2.2 hq.2.2.2 ?_ ?_ ha' ?_
  · change 1-y ≤ Real.log n at hl
    linarith
  · unfold spare rate
    positivity
  rw [mul_assoc,spare,add_mul]
  exact hh

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
