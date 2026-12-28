import QuadSixteen

/-!
# Distributions of rows through a common complement
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K : Finset I} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

/-- A distribution of omission rows carrying K, with a uniform
lower bound on the probability of hitting each label in P. -/
structure Witness (f : I → Finset V) (J P Q K : Finset I) (a : ℝ) where
  support : Finset V
  prob : V → ℝ
  pos : ∀ v ∈ support, 0 ≤ prob v
  total : ∑ v ∈ support, prob v = 1
  row : ∀ v ∈ support, RowAt f J (omissions f J v)
  away : ∀ v ∈ support, Disjoint Q (omissions f J v)
  through : ∀ v ∈ support, K ⊆ omissions f J v
  hits : ∀ v ∈ support, (P ∩ omissions f J v).Nonempty
  covers : ∀ i ∈ P, a ≤ ∑ v ∈ support, if i ∈ omissions f J v then prob v else 0

def Witness.avoid {b : ℝ} (d : Witness f J P Q K b) (R : Finset I) : ℝ :=
  ∑ v ∈ d.support, if Disjoint (omissions f J v) R then d.prob v else 0

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
