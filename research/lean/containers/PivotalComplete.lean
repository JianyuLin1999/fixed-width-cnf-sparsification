import PivotalLimit

/-!
# The complete uniform test family
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

/-- The expected price under the independent-set law at the given odds. -/
def avg (H : Graph V) (W : Finset V) (q w : ℝ) :=
  op W w (fun X => okay H X * bill q (live H X)) / op W w (okay H)

omit [DecidableEq V] in
theorem full_rank (W : Finset V) (hr : 0 < r) : ranked (powersetCard r W) W r := by
  intro E he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  exact ⟨card_pos.mp (hc.symm ▸ hr),hs,hc.le⟩

omit [DecidableEq V] in
theorem legal_card (hx : X ⊆ W) : Legal (powersetCard r W) X ↔ X.card < r := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨E,he,he'⟩ := exists_subset_card_eq hc
    exact h E (mem_powersetCard.mpr ⟨he.trans hx,he'⟩) he
  · intro h E he hs
    exact h.not_ge ((mem_powersetCard.mp he).2.symm.le.trans (card_le_card hs))

theorem core_complete (hZ : Z ⊆ W) (hc : Z.card = r) :
    core (powersetCard r W) Z = Z := by
  apply Subset.antisymm (filter_subset _ _)
  intro v hv
  refine mem_filter.mpr ⟨hv,fun hl => hl Z (mem_powersetCard.mpr ⟨hZ,hc⟩) (Subset.refl _),?_⟩
  intro E he hs
  have hm := eq_of_subset_of_card_le hs (by rw [hc,(mem_powersetCard.mp he).2])
  exact hm.symm ▸ hv

theorem core_empty (hZ : Z ⊆ W) (hc : Z.card ≠ r) :
    core (powersetCard r W) Z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,h₁,h₂⟩ := mem_filter.mp hv
  have hlt : r < Z.card := lt_of_le_of_ne
    (le_of_not_gt (fun h => h₁ ((legal_card hZ).mpr h))) (Ne.symm hc)
  obtain ⟨E,he,he'⟩ := exists_subset_card_eq
    (show r ≤ (Z.erase v).card by rw [card_erase_of_mem hv]; omega)
  exact notMem_erase v Z (he (h₂ _ (mem_powersetCard.mpr
    ⟨he.trans ((erase_subset _ _).trans hZ),he'⟩) (he.trans (erase_subset _ _))))

end Pivotal

end
end Flagship.Containers.Routing
