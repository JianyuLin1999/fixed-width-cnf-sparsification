import SoftRise

/-!
# Arithmetic at consecutive tower levels
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem product_level (hh : 2 ≤ h) (hi : i ≤ tower h) (hj : j ≤ tower h) :
    i*j ≤ tower (h+1) :=
  (Nat.mul_le_mul hi hj).trans (by rw [←sq,level];exact square_le (after hh))

theorem add_level (hh : 2 ≤ h) (hi : i ≤ tower h) (hj : j ≤ tower h) :
    i+j ≤ tower (h+1) := by
  have h₁ := after hh
  have h₂ := product_level hh (show 2 ≤ tower h by omega) le_rfl
  omega

theorem power_level (hh : 2 ≤ h) (hi : i ≤ tower h) (hj : j ≤ tower h) :
    i^j ≤ tower (h+2) := by
  have hp := hi.trans (rising.monotone (Nat.le_succ h))
  refine (Nat.pow_le_pow_left hp _).trans ?_
  rw [level,←pow_mul,level (h+1)]
  exact Nat.pow_le_pow_right (by decide) (product_level hh le_rfl hj)

theorem sixteen (hh : 3 ≤ h) : 16 ≤ tower h :=
  (show 16 ≤ tower 3 by decide).trans (rising.monotone hh)

def gauge (z k : ℕ) := 16 * (z+k+8)^2

def room (z k : ℕ) := 2^((z+k+8)^2)

theorem base_space (hh : 4 ≤ h) (hz : z ≤ tower h) :
    gauge z 9 ≤ tower (h+3) := by
  have ht : 9+8 ≤ tower h := (show 9+8 ≤ tower 4 by decide).trans (rising.monotone hh)
  have h₁ : z+9+8 ≤ tower (h+1) := by
    rw [add_assoc]
    exact add_level (by omega) hz ht
  have h₂ : (z+9+8)^2 ≤ tower (h+2) := by
    rw [sq]
    exact product_level (by omega : 2 ≤ h+1) h₁ h₁
  exact product_level (by omega : 2 ≤ h+2) (sixteen (by omega)) h₂

end
end Flagship.Containers.Routing.Soft.Families
