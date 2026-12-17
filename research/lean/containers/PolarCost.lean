import PolarOp

/-!
# A lossless relative estimate for independently supplied witnesses
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def enter (A : Graph V) (L : Finset V → Finset V → Prop) (X R : Finset V) : Prop :=
  ∃ E ∈ A, E ⊆ R ∧ L E (X ∪ E)

theorem start (A : Graph V) (L : Finset V → Finset V → Prop) (X R : Finset V) :
    test A L ∅ X R ↔ enter A L X R := by
  simp only [test,enter,fits,notMem_empty,if_false]
  rfl

theorem finish (hw : ∀ E ∈ A, E ⊆ W) (X R : Finset V) :
    test A L W X R ↔ inPlace A L X := by
  have hh : ∀ E ∈ A, fits W X R E ↔ E ⊆ X := fun E he =>
    ⟨fun h _ hv => by simpa [hw E he hv] using h _ hv,
     fun h _ hv => by rw [if_pos (hw E he hv)]; exact h hv⟩
  constructor
  · rintro ⟨E,he,hf,hl⟩
    have hs := (hh E he).mp hf
    exact ⟨E,he,hs,by rwa [union_eq_left.mpr hs] at hl⟩
  · rintro ⟨E,he,hf,hl⟩
    exact ⟨E,he,(hh E he).mpr hf,by rwa [union_eq_left.mpr hf]⟩

/-- This uses E ⊆ R, not just E ⊆ X ∪ R. No bound on the rank is needed. -/
theorem polar (hw : ∀ E ∈ A, E ⊆ W) (hd : Down L) (hb : 0 ≤ b) (ha : b ≤ a) :
    law W a (fun X => law W b (fun R => bit (enter A L X R))) ≤
      law W a (fun X => bit (inPlace A L X)) := by
  have ht := total_up (A := A) hd (Subset.refl W) (odds_nonneg hb)
    (show odds b ≤ odds a from sub_le_sub_right (Real.exp_le_exp.mpr ha) 1)
  have hh : law W a (fun X => law W b (fun R => bit (test A L ∅ X R))) ≤
      law W a (fun X => law W b (fun R => bit (test A L W X R))) := by
    rw [total_law,total_law]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht (by positivity)) (by positivity)
  simpa only [start,finish hw,law_const] using hh

end Shadow

end
end Flagship.Containers.Routing
