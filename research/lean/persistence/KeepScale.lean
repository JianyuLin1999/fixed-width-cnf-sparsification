import KeepZero

/-!
# The loss divided by the cube of the thinning parameter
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

theorem failure_size (hz : ¬Legal H Z) (hr : R ∈ failures H Z) : 2 ≤ R.card := by
  obtain ⟨hs,hl⟩ := mem_filter.mp hr
  obtain ⟨S,ht,hh⟩ := Transversal.existence
    ((residual_iff (mem_powerset.mp hs)).mpr hl) (mem_powerset.mp hs)
  exact (at_least_two hz ht).trans (card_le_card hh)

def scaled (H : Graph V) (W : Finset V) (z h w : V → ℝ) (t : ℝ) :=
  volume W z fun Z => charge (fun v => w v * h v) (core H Z) *
    ∑ R ∈ failures H Z, t ^ (R.card - 2) * product h R *
      ∏ v ∈ spare H Z \ R, (1 - t * h v)

theorem factor_miss (hz : ¬Legal H Z) (h : V → ℝ) (t : ℝ) :
    miss H (fun v => t * h v) Z =
    t^2 * ∑ R ∈ failures H Z, t ^ (R.card - 2) * product h R *
      ∏ v ∈ spare H Z \ R, (1 - t * h v) := by
  rw [miss,mul_sum]
  refine sum_congr rfl fun R hr => ?_
  simp only [weight,product,prod_mul_distrib,prod_const]
  rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le (failure_size hz hr)]

omit [DecidableEq V] in
theorem charge_scale (S : Finset V) (h w : V → ℝ) (t : ℝ) :
    charge (fun v => w v * (t * h v)) S =
    t * charge (fun v => w v * h v) S := by
  rw [charge,charge,mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem factor_gap (hb : Based H W) (z h w : V → ℝ) (t : ℝ) :
    gap H W z (fun v => t * h v) w = t^3 * scaled H W z h w t := by
  rw [loss hb,scaled,volume,volume,mul_sum]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hc : (core H Z).Nonempty
  · obtain ⟨u,hu⟩ := hc
    rw [charge_scale,factor_miss (mem_filter.mp hu).2.1]
    ring
  simp [charge,not_nonempty_iff_eq_empty.mp hc]

end
end Flagship.Containers.Routing.Persistence
