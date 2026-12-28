import SeventeenTriple

/-!
# Pointwise counts for six binary patterns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem six_bits : ∀ x y u v c d : Bool,
    (if !u && !v && !d && y then 1 else 0) +
    (if !u && !v && !d && c then 1 else 0) +
    (if !x && !y && !c && u then 1 else 0) +
    (if !x && !y && !c && d then 1 else 0) +
    (if !u && !v && !c && x then 1 else 0) +
    (if !u && !v && !c && d then 1 else 0) +
    (if !x && !y && !d && v then 1 else 0) +
    (if !x && !y && !d && c then 1 else 0) +
    (if !y && !v && !d && x then 1 else 0) +
    (if !y && !v && !d && u then 1 else 0) +
    (if !x && !u && !c && y then 1 else 0) +
    (if !x && !u && !c && v then 1 else 0) ≤ 2 := by
  decide

theorem endpoint_load (R : Finset I) (x y u v c d : I) :
    (if Disjoint {u,v,d} R ∧ y ∈ R then (1:ℕ) else 0) +
    (if Disjoint {u,v,d} R ∧ c ∈ R then (1:ℕ) else 0) +
    (if Disjoint {x,y,c} R ∧ u ∈ R then (1:ℕ) else 0) +
    (if Disjoint {x,y,c} R ∧ d ∈ R then (1:ℕ) else 0) +
    (if Disjoint {u,v,c} R ∧ x ∈ R then (1:ℕ) else 0) +
    (if Disjoint {u,v,c} R ∧ d ∈ R then (1:ℕ) else 0) +
    (if Disjoint {x,y,d} R ∧ v ∈ R then (1:ℕ) else 0) +
    (if Disjoint {x,y,d} R ∧ c ∈ R then (1:ℕ) else 0) +
    (if Disjoint {y,v,d} R ∧ x ∈ R then (1:ℕ) else 0) +
    (if Disjoint {y,v,d} R ∧ u ∈ R then (1:ℕ) else 0) +
    (if Disjoint {x,u,c} R ∧ y ∈ R then (1:ℕ) else 0) +
    (if Disjoint {x,u,c} R ∧ v ∈ R then (1:ℕ) else 0) ≤ 2 := by
  have h := six_bits (decide (x ∈ R)) (decide (y ∈ R)) (decide (u ∈ R)) (decide (v ∈ R)) (decide (c ∈ R)) (decide (d ∈ R))
  simpa [and_assoc,disjoint_insert_left,disjoint_singleton_left] using h

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
