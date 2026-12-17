import Projected

/-!
# A finite contract for the branching tree of the original paper

The order of the quantifiers matters. In particular the input size
may depend on the exponent, and no polynomial factor is charged.
-/
namespace Robust.Upper
open Flagship.Projected
noncomputable section

def Partition {n m : ℕ} (F : CNF (Fin n)) (G : Fin m → CNF (Fin n)) :=
  (∀ x, Sat F x ↔ ∃ i, Sat (G i) x) ∧
  ∀ x i j, Sat (G i) x → Sat (G j) x → i = j

def Tree (k : ℕ) :=
  ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ n : ℕ, 0 < n → ∀ F : CNF (Fin n), Width F k →
    ∃ (m : ℕ) (G : Fin m → CNF (Fin n)),
      (m:ℝ) ≤ (2:ℝ)^(ε*n) ∧ Partition F G ∧ (∀ i, Width (G i) k) ∧
      ∀ i, ((G i).card:ℝ) ≤ b*n*(Real.log (1/ε)/ε)^(k-1)

end
end Robust.Upper
