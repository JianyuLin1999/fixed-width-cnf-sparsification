import BlockRigid

/-!
# A new clause on fresh variables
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

variable {L K : Graph (Lit V)} {P₀ Q₀ E₀ F₀ R₀ : Finset (Lit V)} {l₀ : Lit V}

theorem used (h : minimal H R) (hv : v ∈ R) : ∃ E ∈ H, v ∈ E := by
  by_contra! hh
  have he : meets H (R.erase v) := by
    intro E hE
    obtain ⟨u,hu,hr⟩ := not_disjoint_iff.mp (h.1 E hE)
    exact not_disjoint_iff.mpr ⟨u,hu,mem_erase.mpr
      ⟨by rintro rfl;exact hh E hE hu,hr⟩⟩
  exact (erase_ne_self.mpr hv) (h.2 _ (erase_subset ..) he)

theorem fresh (hr : minimal L R₀) (ha : ∀ F ∈ L, apartVars E₀ F) :
    apartVars E₀ R₀ := by
  intro l hl m hm
  obtain ⟨F,hf,hu⟩ := used hr hm
  exact ha F hf l hl m hu

theorem new_coherent (ha : apartVars E₀ R₀) (hc : coherent R₀) (hl : l₀ ∈ E₀) :
    coherent (insert l₀ R₀) := by
  intro v ht hf
  rcases mem_insert.mp ht with h|h
  · subst l₀
    exact ha _ hl _ ((mem_insert.mp hf).resolve_left (by simp)) rfl
  rcases mem_insert.mp hf with h'|h'
  · subst l₀
    exact ha _ hl _ h rfl
  exact hc _ h h'

theorem new_minimal (hr : minimal L R₀) (ha : ∀ F ∈ L, apartVars E₀ F)
    (hl : l₀ ∈ E₀) : minimal (insert E₀ L) (insert l₀ R₀) := by
  constructor
  · intro E he
    rcases mem_insert.mp he with rfl|h
    · exact not_disjoint_iff.mpr ⟨l₀,hl,mem_insert_self ..⟩
    exact mono hr.1 (subset_insert ..) _ h
  intro S hs hm
  obtain ⟨l,h₁,h₂⟩ := not_disjoint_iff.mp (hm _ (mem_insert_self ..))
  have he : l = l₀ :=
    (mem_insert.mp (hs h₂)).resolve_right fun h => fresh hr ha l h₁ l h rfl
  have hy : meets L (S.erase l₀) := by
    intro F hf
    obtain ⟨m,hm,hS⟩ := not_disjoint_iff.mp (hm F (mem_insert_of_mem hf))
    exact not_disjoint_iff.mpr ⟨m,hm,mem_erase.mpr
      ⟨by rintro rfl;exact ha _ hf _ hl _ hm rfl,hS⟩⟩
  have hS : S.erase l₀ ⊆ R₀ := fun _ hu =>
    (mem_insert.mp (hs (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
  exact Subset.antisymm hs (insert_subset (he ▸ h₂)
    ((hr.2 _ hS hy).symm.subset.trans (erase_subset ..)))

end Stability

end
end Flagship.Containers.Routing.Transversal
