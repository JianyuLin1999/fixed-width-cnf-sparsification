import KeepCentre
import KeepEnvelope

/-!
# The defect and cubic term of a star at any common deletion probability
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

theorem star_gap (hu : u ∉ S) (hx : 0 ≤ x) (hd : 0 < d) (hd' : d ≤ 1) :
    gap (spokes u S) (insert u S) (fun _ => x/d) (fun _ => d) (fun _ => 1) =
      x * ((1+x)^S.card - 1 - S.card * x) := by
  rw [leaf_gap hu (fun _ => div_nonneg hx hd.le)
    (fun _ _ => div_mul_cancel₀ x hd.ne') hd hd',div_mul_cancel₀ _ hd.ne']

theorem star_cubic (hu : u ∉ S) (x : ℝ) (hd : 0 < d) :
    cubic (spokes u S) (insert u S) (fun _ => x/d) (fun _ => d) (fun _ => 1) =
    x * ((S.card.choose 2:ℝ) * x^2) := by
  rw [leaf_cubic hu (fun _ _ => div_mul_cancel₀ x hd.ne'),div_mul_cancel₀ _ hd.ne',model]

def share (t : ℝ) (n : ℕ) := t / ((n:ℝ)+1)

def ratio (t : ℝ) (n : ℕ) :=
  ((1+share t n)^n - 1 - n * share t n) / ((n.choose 2:ℝ) * (share t n)^2)

theorem star_ratio (hu : u ∉ S) (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) :
    gap (spokes u S) (insert u S) (fun _ => share t S.card/d) (fun _ => d) (fun _ => 1) /
    cubic (spokes u S) (insert u S) (fun _ => share t S.card/d) (fun _ => d) (fun _ => 1)
      = ratio t S.card := by
  have hx : 0 < share t S.card := by unfold share; positivity
  rw [star_gap hu hx.le hd hd',star_cubic hu _ hd,mul_div_mul_left _ _ hx.ne',ratio]

end
end Flagship.Containers.Routing.Persistence
