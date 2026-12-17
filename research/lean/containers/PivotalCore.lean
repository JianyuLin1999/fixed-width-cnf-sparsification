import RootDensityCheck

/-!
# A lossless correspondence between minimal differences and pivotal deletions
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

/-- Points common to all edges in a failing set. Empty for a legal set. -/
def core (H : Graph V) (Z : Finset V) :=
  Z.filter fun v => ¬ Legal H Z ∧ ∀ E ∈ H, E ⊆ Z → v ∈ E

theorem size_core (hr : ranked H W r) (Z : Finset V) : (core H Z).card ≤ r := by
  by_cases he : Legal H Z
  · simp [core,he]
  unfold Legal at he
  push Not at he
  obtain ⟨E,he,hs⟩ := he
  exact (card_le_card (show core H Z ⊆ E from
    fun _ hm => (mem_filter.mp hm).2.2 E he hs)).trans (hr _ he).2.2

theorem enter (hx : Legal H X) (hf : F ∈ live H X) :
    Disjoint X F ∧ F.Nonempty ∧ F ⊆ core H (X ∪ F) := by
  obtain ⟨⟨A,ha,he⟩,hn⟩ := lives hf
  have he' : A ⊆ X ∪ F := cut.mp he.subset
  refine ⟨by rw [←he]; exact disjoint_sdiff,hn,?_⟩
  intro v hv
  refine mem_filter.mpr ⟨mem_union_right _ hv,fun hh => hh _ ha he',?_⟩
  intro E hE hs
  have ht := is_tail.mpr ⟨⟨E,hE,rfl⟩,sdiff_nonempty.mpr (hx E hE)⟩
  have ht' := (mem_filter.mp hf).2 _ ht (cut.mpr hs)
  exact sdiff_subset (ht'.symm.subset hv)

theorem leave (hn : F.Nonempty) (hs : F ⊆ core H Z) :
    F ⊆ Z ∧ Legal H (Z \ F) ∧ F ∈ live H (Z \ F) := by
  have h : F ⊆ Z := hs.trans (filter_subset _ _)
  have h₀ (E : Finset V) (he : E ∈ H) (hE : E ⊆ Z) : F ⊆ E :=
    fun _ hv => (mem_filter.mp (hs hv)).2.2 E he hE
  obtain ⟨v,hv⟩ := hn
  have h₁ := (mem_filter.mp (hs hv)).2.1
  unfold Legal at h₁
  push Not at h₁
  obtain ⟨A,ha,ha'⟩ := h₁
  refine ⟨h,fun E he hE => (mem_sdiff.mp (hE (h₀ E he (hE.trans sdiff_subset) hv))).2 hv,?_⟩
  have he : A \ (Z \ F) = F := by
    ext w
    simp only [mem_sdiff]
    have h₂ : w ∈ A → w ∈ Z := fun h => ha' h
    have h₃ : w ∈ F → w ∈ A := fun h => h₀ _ ha ha' h
    tauto
  refine mem_filter.mpr ⟨is_tail.mpr ⟨⟨A,ha,he⟩,⟨v,hv⟩⟩,?_⟩
  intro D hd hd'
  obtain ⟨⟨E,hE,rfl⟩,_⟩ := is_tail.mp hd
  have hw := cut.mp hd'
  rw [sdiff_union_of_subset h] at hw
  exact Subset.antisymm hd' (fun w hm =>
    mem_sdiff.mpr ⟨h₀ _ hE hw hm,fun ht => (mem_sdiff.mp ht).2 hm⟩)

end Pivotal

end
end Flagship.Containers.Routing
