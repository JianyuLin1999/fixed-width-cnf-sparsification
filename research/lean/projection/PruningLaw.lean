import CleanSlots

/-!
# Charging a data-dependent pruning decision to fixed subfamilies
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

variable {S : Finset (Finset V)} {Q : Finset V} {T : X → Finset V}
    {A : X → Finset I} {f : X → I → Finset V} {μ : X → ℝ} {Ω : Finset X} {q a b z : ℝ}

structure Certificate (Ω : Finset X) (μ : X → ℝ) (T : X → Finset V) (A : X → Finset I)
    (f : X → I → Finset V) (q : ℝ) (d r : ℕ) (S : Finset (Finset V)) : Prop where
  nn : ∀ x, 0 ≤ μ x
  qnn : 0 ≤ q
  qone : q ≤ 1
  distinct : ∀ x ∈ Ω, (↑(A x) : Set I).PairwiseDisjoint (f x)
  price : S.card * q^d ≤ r/2
  escape_mass : ∀ Q, mass μ (Ω.filter fun x => escape S (T x) (A x) (f x) d r Q) ≤
    Real.exp (-(r:ℝ))*q^Q.card*mass μ Ω

end
end Robust.Explicit
