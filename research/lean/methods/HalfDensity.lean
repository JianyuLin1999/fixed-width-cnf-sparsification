import HalfLower

/-!
# Change of measure on one row
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem trial_add (m : ℕ) (f g : ℕ → ℝ) :
    trial m (fun i => f i + g i) = trial m f + trial m g :=
  law_add' _ _ _ _

theorem trial_scale (m : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    trial m (fun i => x * f i) = x * trial m f :=
  law_scale _ _ _ _

def fluct (m : ℕ) (t : ℝ) (i : ℕ) := (m:ℝ) - 2*i - m*tanh t

def weight (m : ℕ) (t : ℝ) (i : ℕ) := exp (m*rate t + t*fluct m t i)

theorem tilt_identity (m : ℕ) (t u : ℝ) :
    trial m (fun i => weight m t i * exp (u*fluct m t i)) =
      exp (m*(log (cosh (t+u)) - log (cosh t) - u*tanh t)) := by
  let c : ℝ := m * (-log (cosh t)-u*tanh t)
  have he (i : ℕ) : weight m t i * exp (u*fluct m t i) =
      exp c * exp (2*(t+u)*((m:ℝ)/2-0-i)) := by
    rw [weight,←exp_add,←exp_add]
    congr 1
    unfold fluct rate c
    ring
  simp_rw [he]
  rw [trial_scale,centered,mul_zero,neg_zero,exp_zero,one_mul]
  rw [show (m:ℝ)*(log (cosh (t+u)) - log (cosh t) - u*tanh t) =
    c + m*log (cosh (t+u)) by unfold c;ring,exp_add,exp_nat_mul (log (cosh (t+u))),exp_log (cosh_pos _)]

theorem mass_one (m : ℕ) (t : ℝ) : trial m (weight m t) = 1 := by
  simpa using tilt_identity m t 0

theorem tilt_tail (m : ℕ) (t u c : ℝ) :
    trial m (fun i => weight m t i * exp (u*fluct m t i - c)) ≤
      exp (m*u^2/2 - c) := by
  have he (i : ℕ) : weight m t i * exp (u*fluct m t i - c) =
      exp (-c) * (weight m t i * exp (u*fluct m t i)) := by
    rw [sub_eq_add_neg,exp_add];ring
  simp_rw [he]
  rw [trial_scale,tilt_identity,←exp_add]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (tilted_cosh t u) (Nat.cast_nonneg (α:=ℝ) m)]

def small (a : ℝ) (i : ℕ) : ℝ := if (i:ℝ) ≤ a then 1 else 0
def rare (m : ℕ) (a : ℝ) := trial m (small a)

theorem rare_bounds (m : ℕ) (a : ℝ) : 0 ≤ rare m a ∧ rare m a ≤ 1 := by
  unfold rare
  constructor
  · rw [←trial_const m 0]
    exact trial_mono (fun i => by unfold small;split <;> norm_num) _
  · rw [←trial_const m 1]
    exact trial_mono (fun i => by unfold small;split <;> norm_num) _

end
end Flagship.Containers.Routing.Half
