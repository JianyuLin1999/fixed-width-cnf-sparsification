import KeepDiscount

/-!
# A rank-dependent lower bound from the exchanges of size two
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

theorem cubic_lower (hb : Based H W) (hk : 0 < k) (hr : ∀ E ∈ H, E.card ≤ k+1)
    (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v) :
    (1/(k:ℝ))^2 * cubic H W z p w ≤ gap H W z p w := by
  simpa [discount,Transversal.activity,hk.ne'] using
    boxed_lower hb hr hz hp hw (fun v => (hp v).2) zero_lt_one le_rfl

end
end Flagship.Containers.Routing.Persistence
