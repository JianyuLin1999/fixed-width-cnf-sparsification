import JumpRules

/-!
# Total overlap with a distinguished column
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
omit [DecidableEq I] in
theorem mass_biUnion (hw : ∀ v, 0 < w v) (L : Finset I) (C : I → Finset V) :
    mass w (L.biUnion C) ≤ ∑ i ∈ L, mass w (C i) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [mass]
  | @insert i L hi ih =>
    have he : (insert i L).biUnion C = C i ∪ L.biUnion C := by ext; simp
    rw [he,sum_insert hi]
    exact (mass_union hw _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq I] in
theorem shared_bound (hw : ∀ v, 0 < w v) (L : Finset I) (C : I → Finset V) (B : Finset V) :
    mass w (B ∩ L.biUnion C) ≤ ∑ i ∈ L, mass w (C i ∩ B) := by
  rw [show B ∩ L.biUnion C = L.biUnion (fun i => C i ∩ B) by
    ext v
    simp only [mem_inter,mem_biUnion]
    grind]
  exact mass_biUnion hw L (fun i => C i ∩ B)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
