import TreeTail

/-!
# Integral-cover fingerprints for arbitrary read-once formulas
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem tree_section_price (h : TreeModel H U r) (hr : 2 ≤ r) (hq : 0 < q) :
    SectionPrice H U (2 * Real.log r * q) q 2 := by
  obtain ⟨P,T,k,hP,hk,he⟩ := h
  intro S W hU hdj hs
  have hS : P S := (he S (subset_union_left.trans hU)).mp hs
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  let a := 2 * Real.log r * q
  have ha : 0 ≤ a := by unfold a; positivity
  have hh := (hP.sections hS ha hq W).weaken (Q:=fun X => P (S ∪ X))
    Subset.rfl (fun _ _ => Iff.rfl) hP.bound hk ha hq.le
  have hb : Based (residual H S W) W := by
    intro E hm
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hm
    obtain ⟨hF,hu⟩ := mem_filter.mp hf
    exact ⟨sdiff_nonempty.mpr (hs F hF),cut.mpr hu⟩
  have h₁ : ∀ X ⊆ W, Legal (residual H S W) X ↔ P (S ∪ X) :=
    fun X hx => (residual_legal hx).trans (he _ ((union_subset_union_right hx).trans hU))
  obtain ⟨G,hg,hu⟩ := tree_outcome hh hb h₁ (by omega) ha hq
  have h₂ : Real.log r ≤ rateCurve r (a/q) := by
    refine le_trans ?_ (rate_lower (by omega : 0 < r) (by positivity))
    dsimp only [a]
    rw [mul_div_cancel_right₀ _ hq.ne']
    linarith
  refine ⟨G,hg,?_⟩
  calc
    _ = 2*q*(Real.log r * bill q G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h₂ (bill_pos hq.le G)).trans hu) (by positivity)

theorem tree_maps (h : TreeModel H U r) (hr : 2 ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 2) :
    Maps H U q δ (4 * Real.log r) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  rw [show 4 * Real.log r = 2 * (2 * Real.log r) by ring]
  exact section_maps (by positivity) hd' hq hd (fun _ => tree_section_price h hr hq)



end
end Flagship.Containers.Routing
