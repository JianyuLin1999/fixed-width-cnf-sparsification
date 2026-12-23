import BlockPackSigned

/-!
# The available pairs of literals for two clauses
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

variable {U₁ U₂ R₀ : Finset (Lit V)}

omit [DecidableEq V] in
theorem flip_absent (hr : coherent R₀) {l : Lit V} (hl : l ∈ R₀) : negLit l ∉ R₀ := by
  rcases l with ⟨v,s⟩
  cases s
  · exact fun h => hr v h hl
  exact hr v hl

theorem outside (E F : Finset V) : E \ (E ∩ F) = E \ F := by
  ext v
  simp only [mem_sdiff,mem_inter]
  tauto

def pairScreen (he : U₁.card ≤ k) (hf : U₂.card ≤ k) : Screen (Lit V) k where
  root := U₁
  alone := U₁ ∩ U₂
  second := fun _ => U₂
  keep := fun l => (U₂ \ U₁).erase (negLit l)
  size := he
  sub := inter_subset_left
  row := by
    rw [outside]
    exact fun l hl => ⟨hf,(mem_sdiff.mp hl).2,(erase_subset ..).trans sdiff_subset⟩

theorem pair_inside (he : U₁.card ≤ k) (hf : U₂.card ≤ k) :
    (pairScreen he hf).support ⊆ U₁ ∪ U₂ := by
  apply union_subset subset_union_left
  intro l hl
  obtain ⟨_,_,hh⟩ := mem_biUnion.mp hl
  exact mem_union_right _ hh

theorem compatible (he : U₁.card ≤ k) (hf : U₂.card ≤ k) (hr : coherent R₀)
    (h₁ : ¬Disjoint U₁ R₀) (h₂ : ¬Disjoint U₂ R₀) :
    (pairScreen he hf).accepts R₀ := by
  refine ⟨h₁,fun _ _ => h₂,?_⟩
  change Disjoint (U₁ ∩ U₂) R₀ → ∃ l ∈ U₁ \ (U₁ ∩ U₂), l ∈ R₀ ∧
    ¬Disjoint ((U₂ \ U₁).erase (negLit l)) R₀
  intro hd
  obtain ⟨l,hl,hl'⟩ := not_disjoint_iff.mp h₁
  obtain ⟨m,hm,hm'⟩ := not_disjoint_iff.mp h₂
  refine ⟨l,mem_sdiff.mpr ⟨hl,disjoint_right.mp hd hl'⟩,hl',
    not_disjoint_iff.mpr ⟨m,mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨hm,?_⟩⟩,hm'⟩⟩
  · rintro rfl
    exact flip_absent hr hl' hm'
  exact fun h => disjoint_right.mp hd hm' (mem_inter.mpr ⟨h,hm⟩)

end Stability

end
end Flagship.Containers.Routing.Transversal
