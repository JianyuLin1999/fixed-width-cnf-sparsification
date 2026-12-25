import JumpShape
import JumpDisjoint

/-!
# Overlaps determine a unique center at the threshold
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
theorem star {C : I → Finset V} (hw : ∀ v, 0 < w v) (hr' : 1 ≤ r)
    (hk : L.card = r+1) (hr : ranked H W r) (hc : Costly H w T)
    (hi : Injective C) (hp : ∀ i ∈ L, Pure H W w T (C i))
    (ht : (r:ℝ)*(T-1) ≤ T) (hu : T < 2) :
    ∃ o ∈ L, C o ⊆ (L.erase o).biUnion C ∧ Star L w C o T := by
  obtain ⟨o,ho,he⟩ := center hw hr' hk hr hc hi hp ht
  have ht' := lengths ho hw hk hc hi hp ht he
  refine ⟨o,ho,he,ht',?_⟩
  intro i h₁ j h₂ hne
  exact tails hw hc (hp _ ho) (hp _ (mem_of_mem_erase h₁)) (hp _ (mem_of_mem_erase h₂))
    (hi.ne (mem_erase.mp h₁).1.symm) (hi.ne (mem_erase.mp h₂).1.symm)
    (hi.ne hne) (no_triple ho hw hk hc hi hp ht he h₁ h₂ hne)
    hu (ht' _ h₁).2 (ht' _ h₂).2

/-- The graph of positive intersections has exactly the edges of a star. -/
def Hub (e : I → I → Prop) (L : Finset I) (o : I) : Prop :=
  o ∈ L ∧ ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (e i j ↔ i = o ∨ j = o)

theorem Star.hub {C : I → Finset V} {o : I} (h : Star L w C o T) (ho : o ∈ L)
    (ht : 1 < T) : Hub (fun i j => 0 < mass w (C i ∩ C j)) L o := by
  refine ⟨ho,?_⟩
  intro i hi j hj hne
  change 0 < mass w (C i ∩ C j) ↔ _
  by_cases h₁ : i = o
  · subst i
    rw [inter_comm,(h.1 _ (mem_erase.mpr ⟨hne.symm,hj⟩)).1]
    simp [ht]
  by_cases h₂ : j = o
  · subst j
    rw [(h.1 _ (mem_erase.mpr ⟨hne,hi⟩)).1]
    simp [ht]
  rw [(h.2 _ (mem_erase.mpr ⟨h₁,hi⟩) _ (mem_erase.mpr ⟨h₂,hj⟩) hne).1]
  simp [h₁,h₂]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
