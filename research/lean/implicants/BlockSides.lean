import BlockSingle

/-!
# The load on part of a required row
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

namespace Family
variable (T : Family V k)

def loads (E : Finset V) := ∑ v ∈ E, T.load v

theorem portion (hk : 0 < k) (he : T.required E) (hc : E.card ≤ k) (hs : S ⊆ E) :
    (penalty k * k) * T.loads S ≤ S.card * (penalty k * T.total + 2 * T.gap) := by
  rw [loads,mul_sum]
  refine le_trans (sum_le_sum (g:=fun _ => penalty k * T.total + 2 * T.gap) ?_)
    (by rw [sum_const,nsmul_eq_mul])
  intro v hv
  linarith only [T.account hk he hc (hs hv),T.nonneg (he.1 (hs hv))]

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
