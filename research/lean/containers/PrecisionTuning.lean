import PrecisionPrice

/-!
# Approaching the sharp unit coefficient in the log-avoidance bound
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

theorem scale_floor (hu : 0 < u) (hu' : u ≤ 1) (hx : 3 ≤ x) :
    u / (x+1) ≤ chance (u/x) := by
  have hp : 0 < x := by linarith
  refine le_trans ?_ (chance_lower (by positivity : 0 ≤ u/x))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith

theorem rank_floor (hx : 3 ≤ x) (hk : x ≤ k + (1:ℝ)) :
    (x-1)/x ≤ chance k := by
  have hp : 0 < x := by linarith
  refine le_trans ?_ (chance_lower (Nat.cast_nonneg k))
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith

theorem start_scale (hu : 0 < u) (hu' : u ≤ 1) (hx : 3 ≤ x)
    (hb : 1 ≤ b) (ha : 0 < a) (hh : b * a * x * (x+1) ≤ u) :
    a ≤ u/x ∧ b * chance a ≤ (1/x) * chance (u/x) := by
  have hp : 0 < x := by linarith
  have hbb : 0 < b := by linarith
  constructor
  · rw [le_div_iff₀ hp]
    calc
      _ ≤ b*a*x := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha.le hb) hp.le
      _ ≤ b*a*x*(x+1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := hh
  have hm : chance a ≤ a := by rw [chance]; linarith [Real.add_one_le_exp (-a)]
  refine (mul_le_mul_of_nonneg_left hm hbb.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_floor hu hu' hx)
    (by positivity : 0 ≤ 1/x))
  field_simp
  linarith

theorem factor_floor (hu : 0 < u) (hu' : u ≤ 1) (hx : 3 ≤ x) (hk : x ≤ k + (1:ℝ)) :
    u * (x-1)^2 / (x*(x+1)) ≤ (x-1) * chance (u/x) * chance k := by
  have hp : 0 < x := by linarith
  have hm : 0 ≤ x-1 := by linarith
  have hh := chance_nn (show 0 ≤ u/x by positivity)
  calc
    _ = (x-1) * (u / (x+1)) * ((x-1)/x) := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (scale_floor hu hu' hx) hm)
      (rank_floor hx hk) (by positivity) (by positivity)



end
end Flagship.Containers.Routing
