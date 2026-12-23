import KeepIdentity

/-!
# The homogeneous boundary is the derivative of log avoidance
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

def partition (H : Graph V) (W : Finset V) (a : ℝ) :=
  op W (odds a) (okay H)

theorem partition_pos (hb : Based H W) (ha : 0 < a) : 0 < partition H W a :=
  (div_pos_iff_of_pos_right (pow_pos (Real.exp_pos a) W.card)).mp
    (log_okay (fun E he => (hb E he).1) ha.le W).1

theorem derivative (hb : Based H W) (ha : 0 < a) (d : ℝ) :
    boundary H W (fun _ => odds a) (fun _ => d) (fun _ => 1) =
    partition H W a * (odds a * d * deriv (fun t => Routing.loss (odds t) H W) a) := by
  have hc := core_total hb ha
  have hp : 0 < Real.exp a ^ W.card := pow_pos (Real.exp_pos a) _
  simp only [accept,show testFn (Legal H) = okay H from rfl,law] at hc
  field_simp at hc
  rw [full hb,partition,(loss_rate (fun E he => (hb E he).1) ha W).deriv]
  simp only [volume,product,prod_const,charge,one_mul,sum_const,nsmul_eq_mul,
    ←mul_assoc,←sum_mul]
  change op W (odds a) (fun Z => ((core H Z).card : ℝ)) * d = _
  rw [hc]
  ring

def persistence (H : Graph V) (W : Finset V) (a d : ℝ) :=
  observedMass H W (fun _ => odds a) (fun _ => d) (fun _ => 1) / partition H W a

theorem normalized (hb : Based H W) (ha : 0 < a) (d : ℝ) :
    odds a * d * deriv (fun t => Routing.loss (odds t) H W) a - persistence H W a d =
      gap H W (fun _ => odds a) (fun _ => d) (fun _ => 1) / partition H W a := by
  have hp := partition_pos hb ha
  rw [persistence,gap,derivative hb ha]
  field_simp

end
end Flagship.Containers.Routing.Persistence
