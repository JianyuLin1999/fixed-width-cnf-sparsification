import JointTrace

/-!
# Reference labels shared by a group of covers
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W : Finset V} {f : I → Finset V} {P J : Finset I} {i : I}

/-- The labels whose cover contains every vertex varying across `P`. -/
def jointRefs (W : Finset V) (f : I → Finset V) (J P : Finset I) : Finset I :=
  J.filter fun i => living W f P ⊆ f i

theorem mem_jointRefs : i ∈ jointRefs W f J P ↔ i ∈ J ∧ living W f P ⊆ f i :=
  mem_filter

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
