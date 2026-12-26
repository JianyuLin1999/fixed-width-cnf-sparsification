import FlexInduced
import FlexCharge

/-!
# Logarithmic containers with vertex-dependent prices and tolerances
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def Cells (H : Graph V) (W : Finset V) (w β : V → ℝ) (t c : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, I ⊆ W → Legal H I →
    f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧
    (∀ J, Legal H J → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
    (∀ A ⊆ W, fee w β t (f I) + excess w β t H A ≤ base w β t (W \ g (f I))) ∧
    Local H w β c (f I) (g (f I))

theorem vertex_thresholds (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, β i < 1)
    (h₁ : 1 ≤ r) (hr : ∀ E ∈ H, E.card ≤ r) (ht : Erasure.scale r ≤ t) (W : Finset V) :
    Cells H W w β t (Erasure.coefficient (5/12) r t) := by
  have ht₀ := (Erasure.scale_pos r).trans_le ht
  obtain ⟨D,hD,hm⟩ := minimum H ∅ W w β t
  obtain ⟨f,g,h⟩ := build (H:=H) hw ht₀ hb (disjoint_empty_left W) D hD
  refine ⟨f,g,fun I hI hi => ?_⟩
  obtain ⟨_,ha,hc,hd,he,hf,hg⟩ := h I hi (empty_subset _) (by simpa using hI)
  rw [empty_union] at hd
  refine ⟨ha,hc,hd,he,?_,hereditary hw ht h₁ (hi.mono ha) hr hg⟩
  intro A hA
  exact priced hw ht₀ (hi.mono (empty_subset _)) (ha.trans hc) hd
    (fun B hB => hf.trans (hm B hB)) hA

theorem logarithmic_cells (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, β i < 1)
    (h₁ : 1 ≤ r) (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Cells H W w β (Erasure.scale r) (1/3) := by
  obtain ⟨f,g,h⟩ := vertex_thresholds hw hb h₁ hr le_rfl W
  refine ⟨f,g,fun I hI hi => ?_⟩
  obtain ⟨ha,hc,hd,he,hf,hg⟩ := h I hI hi
  refine ⟨ha,hc,hd,he,hf,?_⟩
  intro A hA
  obtain ⟨G,hG,hb',hu⟩ := hg A hA
  exact ⟨G,hG,hb',(mul_le_mul_of_nonneg_right (le_max_left _ _) (price_nn hw G)).trans hu⟩

end
end Flagship.Containers.Routing.WeightedCells
