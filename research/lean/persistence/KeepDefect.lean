import KeepBoundary

/-!
# An exact identity for the loss at positive deletion probability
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

def failures (H : Graph V) (Z : Finset V) :=
  (spare H Z).powerset.filter fun R => Legal H (Z \ R)

def miss (H : Graph V) (p : V → ℝ) (Z : Finset V) :=
  ∑ R ∈ failures H Z, weight p (spare H Z) R

theorem complement (H : Graph V) (p : V → ℝ) (Z : Finset V) :
    1 - hit H p Z = miss H p Z := by
  rw [hit,mean,←Rounding.total (spare H Z) p,←sum_sub_distrib,miss,failures,sum_filter]
  refine sum_congr rfl fun R _ => ?_
  by_cases hl : Legal H (Z \ R) <;> simp [hl,Rounding.total]

def gap (H : Graph V) (W : Finset V) (z p w : V → ℝ) :=
  boundary H W z p w - observedMass H W z p w

theorem loss (hb : Based H W) (z p w : V → ℝ) :
    gap H W z p w = volume W z (fun Z =>
      charge (fun v => w v * p v) (core H Z) * miss H p Z) := by
  rw [gap,full hb,marked hb,volume,volume,←sum_sub_distrib]
  refine sum_congr rfl fun Z _ => ?_
  dsimp only
  rw [←complement]
  ring

theorem upper (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v) :
    observedMass H W z p w ≤ boundary H W z p w := by
  apply sub_nonneg.mp
  change 0 ≤ gap H W z p w
  rw [loss hb]
  exact sum_nonneg fun Z _ => mul_nonneg (Rounding.product_nn hz Z)
    (mul_nonneg (sum_nonneg fun v _ => mul_nonneg (hw v) (hp v).1)
      (sum_nonneg fun _ _ => Rounding.nonneg hp ..))

end
end Flagship.Containers.Routing.Persistence
