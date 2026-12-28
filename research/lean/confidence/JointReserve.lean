import JointOrder

/-!
# Retaining a unit witness on each side of an ordered split
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

variable {D₀ : V → Finset V} {g : I → Finset V}


def funded (w : V → ℝ) (A U : Finset V) (J : Finset I)
    (f : I → Finset V) (D : V → Finset V) :=
  ∀ v ∈ U, splitsAt f J v → ∀ j ∈ J, v ∈ f j → 1 ≤ mass w ((A ∩ D v) \ f j)

theorem funded.next (h : funded w A U J f D₀)
    (hs : P ⊆ J)
    (hn : ∀ j ∈ J, v₀ ∉ f j → D₀ v₀ ⊆ f j)
    (hp : (∀ j ∈ P, v₀ ∉ f j) ∨
      (∀ u ∈ U, splitsAt f P u → Disjoint (D₀ v₀) (D₀ u))) :
    funded w (A \ D₀ v₀) U P f D₀ := by
  intro u hu he j hj ht
  have h₁ := h u hu (he.up hs) j (hs hj) ht
  have hg : ((A \ D₀ v₀) ∩ D₀ u) \ f j = (A ∩ D₀ u) \ f j := by
    apply Subset.antisymm (sdiff_subset_sdiff_left _ (inter_subset_inter sdiff_subset Subset.rfl))
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨ha,hd⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha,?_⟩,hd⟩,hx'⟩
    intro hd'
    rcases hp with hp|hp
    · exact hx' (hn j (hs hj) (hp j hj) hd')
    exact disjoint_left.mp (hp u hu he) hd' hd
  rwa [hg]

theorem funded.cost (h : funded w A U J f D₀)
    (hw : ∀ v, 0 < w v) (hv : v₀ ∈ U) (he : splitsAt f J v₀) (hj : j ∈ J)
    (hg : g j ⊆ f j) (hd : v₀ ∉ f j → Disjoint (g j) (D₀ v₀)) :
    mass w ((A \ D₀ v₀) \ g j) + 1 ≤ mass w (A \ g j) := by
  have hh : 1 ≤ mass w ((A ∩ D₀ v₀) \ g j) := by
    by_cases ht : v₀ ∈ f j
    · exact (h v₀ hv he j hj ht).trans (vol_mono hw (sdiff_subset_sdiff Subset.rfl hg))
    obtain ⟨i,hi,hi'⟩ := he.1
    refine (h v₀ hv he i hi hi').trans (vol_mono hw fun x hx => ?_)
    have hx' := (mem_sdiff.mp hx).1
    exact mem_sdiff.mpr ⟨hx',fun ht' => disjoint_left.mp (hd ht) ht' (mem_inter.mp hx').2⟩
  have h₁ : Disjoint ((A \ D₀ v₀) \ g j) ((A ∩ D₀ v₀) \ g j) :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (mem_sdiff.mp hx).1).2
      (mem_inter.mp (mem_sdiff.mp hx').1).2
  have h₂ : ((A \ D₀ v₀) \ g j) ∪ ((A ∩ D₀ v₀) \ g j) = A \ g j := by
    ext
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  rw [←h₂,mass,mass,sum_union h₁]
  exact add_le_add le_rfl hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
