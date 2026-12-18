import CoreTwoScales
import Pointing

/-!
# The remaining local hypothesis concerns only links of minimal obstructions
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

/-- The part of the minimal forbidden family that is needed to cover H. -/
def needed (K H : Graph V) :=
  (trim K).filter fun F => ∃ E ∈ H, F ⊆ E

def around (A : Graph V) (v : V) := A.filter fun F => v ∈ F

theorem minimal_cover (hb : Based K W) (he : Refines W K H) (hr : ranked H W r) :
    Covers (needed K H) H ∧ ranked (needed K H) W r := by
  have hm : ∀ F ∈ needed K H, F ∈ K ∧ ∃ E ∈ H, F ⊆ E :=
    fun _ h => ⟨trim_subset _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  refine ⟨⟨?_,fun F hf => ⟨(hb _ (hm _ hf).1).1,(hm _ hf).2⟩⟩,?_⟩
  · intro E hE
    have h : ¬Legal K E := fun hl => he E (hr E hE).2.1 hl E hE Subset.rfl
    unfold Legal at h
    push Not at h
    obtain ⟨F,hF,hFE⟩ := h
    obtain ⟨S,hS,hSF⟩ := trim_cover K F hF
    have hs := hSF.trans hFE
    exact ⟨S,mem_filter.mpr ⟨hS,_,hE,hs⟩,hs⟩
  · intro F hf
    obtain ⟨hf',E,he',hs⟩ := hm F hf
    exact ⟨(hb _ hf').1,(hb _ hf').2,(card_le_card hs).trans (hr E he').2.2⟩

theorem point_stars (hr : ranked A W r) : Points W A (around A) := by
  refine ⟨?_,fun _ _ _ h => (mem_filter.mp h).symm⟩
  intro E he
  obtain ⟨v,hv⟩ := (hr E he).1
  exact ⟨v,(hr E he).2.1 hv,mem_filter.mpr ⟨he,hv⟩⟩

theorem star_trials (ha : A ⊆ trim K) (hv : ∀ E ∈ A, v ∈ E) :
    ∀ F ∈ spokes A v, Legal K F ∧ ¬ Legal K (insert v F) := by
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨hE,hm⟩ := mem_filter.mp (ha he)
  refine ⟨?_,?_⟩
  · intro S hs hu
    have h := hm S hs (hu.trans (erase_subset _ _))
    exact notMem_erase _ _ (hu (h.symm ▸ hv E he))
  · rw [insert_erase (hv E he)]
    exact fun hl => hl E hE Subset.rfl

/-- A sufficient condition, not a theorem about general hypergraphs. -/
def LinkBound (V : Type*) [DecidableEq V] (r : ℕ) (q p : ℝ) : Prop :=
  ∀ (W : Finset V) (K : Graph V) (t : ℝ), Interior K W p t → ∀ v ∈ W,
    ∀ A ⊆ trim K, ranked A W r → (∀ E ∈ A, v ∈ E) →
      1 ≤ 2 * blockedProb K W t v ∨
        ∃ G, Covers G (spokes A v) ∧ bill q G ≤ 2 * blockedProb K W t v

end
end Flagship.Containers.Routing.Regular
