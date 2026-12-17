import OrdersBijection

/-!
# Uniform order and uniform chain give the same expectation
-/
namespace Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
open Finset Function Filter OrderLaw
open scoped Classical Topology
noncomputable section
variable {V : Type*} [DecidableEq V] {W A : Finset V} {P : Finset (Finset V)}
variable {n m k i j h Δ : ℕ} {p q ρ ε : ℝ}

theorem count (W : Finset V) : Fintype.card (Listing W) = W.card.factorial := by
  let f : Listing W ≃ Equiv.Perm (Fin W.card) := Equiv.equivCongr (Equiv.refl _) W.equivFin
  rw [Fintype.card_congr f,Fintype.card_perm,Fintype.card_fin]

theorem average (W : Finset V) (F : Finset (Finset V) → ℝ) :
    mean W F = (∑ e : Listing W, F (chain e)) / W.card.factorial := by
  rw [mean,←all_orders W,sum_image (distinct W).injOn,
    card_image_of_injective _ (distinct W),card_univ,count]

end
end Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
