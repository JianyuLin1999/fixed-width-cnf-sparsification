import KeepCharge

/-!
# Blockage and the total mass before thinning
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def blocked (H : Graph V) (W Y : Finset V) :=
  W.filter fun v => ¬Legal H (insert v Y)

theorem blocked_row (H : Graph V) (W Y : Finset V) (w : V → ℝ) :
    okay H Y * charge w (blocked H W Y) =
      ∑ v ∈ W, if opens H Y {v} then w v else 0 := by
  by_cases hy : Legal H Y
  · simp [charge,blocked,okay,hy,sum_filter,open_one]
  simp [okay,hy,open_one]

theorem total_row (hs : Z ⊆ W) (H : Graph V) (w : V → ℝ) :
    charge w (core H Z) = ∑ v ∈ W, if pointed H Z {v} then w v else 0 := by
  rw [expand ((core_sub H Z).trans hs)]
  simp [pointed,mul_ite]

def boundary (H : Graph V) (W : Finset V) (z p w : V → ℝ) :=
  volume W z (fun Y => okay H Y *
    charge (fun v => z v * (w v * p v)) (blocked H W Y))

theorem full (hb : Based H W) (z p w : V → ℝ) :
    boundary H W z p w = volume W z (fun Z => charge (fun v => w v * p v) (core H Z)) := by
  unfold boundary volume
  simp only [blocked_row,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have hm (v : V) := move hb z {v} (fun _ => w v * p v)
  simp only [show ∀ v, product z {v} = z v from fun v => by simp [product]] at hm
  refine Eq.trans (sum_congr rfl (fun v _ => hm v)) ?_
  rw [sum_comm]
  refine sum_congr rfl fun Z hz => ?_
  simp only [total_row (mem_powerset.mp hz),mul_sum,mul_ite,mul_zero]

end
end Flagship.Containers.Routing.Persistence
