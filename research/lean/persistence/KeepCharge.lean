import KeepMeasure

/-!
# The expected weight of a marked persistent difference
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

def charge (w : V → ℝ) (S : Finset V) := ∑ v ∈ S, w v

theorem expand (hs : S ⊆ W) (w : V → ℝ) :
    charge w S = ∑ v ∈ W, w v * (if {v} ⊆ S then 1 else 0) := by
  have h : W.filter (· ∈ S) = S := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp fun hv => hs hv)
  simp only [singleton_subset_iff,mul_ite,mul_one,mul_zero,←sum_filter,h,charge]

theorem first (W : Finset V) (p w : V → ℝ) :
    mean W p (charge w) = charge (fun v => w v * p v) W := by
  refine Eq.trans (b:=mean W p (fun F => ∑ v ∈ W, w v * (if {v} ⊆ F then 1 else 0))) ?_ ?_
  · exact sum_congr rfl fun F hf => congrArg (_ * ·) (expand (mem_powerset.mp hf) w)
  rw [Rounding.linear W p (fun v F => w v * (if {v} ⊆ F then 1 else 0))]
  refine sum_congr rfl fun v hv => ?_
  rw [Rounding.times,Rounding.present (singleton_subset_iff.mpr hv)]
  simp [product]

def observedMass (H : Graph V) (W : Finset V) (z p w : V → ℝ) :=
  volume W z (fun Y => okay H Y * score H z p (charge w) Y)

theorem marked (hb : Based H W) (z p w : V → ℝ) :
    observedMass H W z p w =
      volume W z (fun Z => charge (fun v => w v * p v) (core H Z) * hit H p Z) := by
  rw [observedMass,distribution hb z p (show charge w ∅ = 0 by simp [charge])]
  simp only [first]

end
end Flagship.Containers.Routing.Persistence
