import UnionPolynomial

/-!
# Disjoint incoming increments in the union closure
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem bridge (hf : F ∈ live H X) (hu : U ∈ hull H) (hu' : U ⊆ X ∪ F)
    (hx : x ∈ F) (hx' : x ∈ U) : F ⊆ U := by
  obtain ⟨E,he,hv,hs⟩ := in_hull.mp hu x hx'
  have hh : E \ X ⊆ F := by
    intro v h
    exact (mem_union.mp (hu' (hs (mem_sdiff.mp h).1))).resolve_left (mem_sdiff.mp h).2
  have he' : E \ X ∈ tails H X :=
    is_tail.mpr ⟨⟨E,he,rfl⟩,x,mem_sdiff.mpr ⟨hv,fun h => disjoint_left.mp (apart hf) h hx⟩⟩
  have h := (mem_filter.mp hf).2 _ he' hh
  exact h ▸ (sdiff_subset.trans hs : E \ X ⊆ U)

def moves (H : Graph V) (Y : Finset V) : Graph V :=
  Y.powerset.filter fun F => Y \ F ∈ hull H ∧ F ∈ live H (Y \ F)

theorem member (hx : X ∈ hull H) (hf : F ∈ live H X) :
    F ∈ moves H (X ∪ F) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr subset_union_right,?_⟩
  rw [union_sdiff_cancel_right (apart hf)]
  exact ⟨hx,hf⟩

theorem backward (hf : F ∈ moves H Y) (hd : D ∈ moves H Y)
    (hx : x ∈ F) (hy : x ∈ D) : F ⊆ D := by
  obtain ⟨hf₀,_,hf'⟩ := mem_filter.mp hf
  obtain ⟨hd₀,hd₁,hd'⟩ := mem_filter.mp hd
  have hs := mem_powerset.mp hf₀
  intro v hv
  by_contra h
  have h₁ : Y \ D ⊆ Y \ F ∪ F := by rw [sdiff_union_of_subset hs]; exact sdiff_subset
  have h₂ := bridge hf' hd₁ h₁ hv (mem_sdiff.mpr ⟨hs hv,h⟩)
  exact (mem_sdiff.mp (h₂ hx)).2 hy

theorem apart_moves (hf : F ∈ moves H Y) (hd : D ∈ moves H Y) (hne : F ≠ D) :
    Disjoint F D := by
  intro X h₁ h₂ v hv
  exact (hne (Subset.antisymm (backward hf hd (h₁ hv) (h₂ hv))
    (backward hd hf (h₂ hv) (h₁ hv)))).elim


end Growth
end
end Flagship.Containers.Fragments
