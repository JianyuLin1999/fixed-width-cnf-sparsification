import BlockEquality

/-!
# Prime terms using one or two literal choices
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
variable {L : Graph (Lit V)} {E₁ E₂ R₀ : Finset (Lit V)} {l₁ l₂ : Lit V}

def choices₂ (E F : Finset (Lit V)) :=
  (E \ F).sigma fun l => (F \ E).erase (negLit l)

def terms₁ (E F : Finset (Lit V)) :=
  (E ∩ F).image fun l => ({l} : Finset (Lit V))

def terms₂ (E F : Finset (Lit V)) :=
  (choices₂ E F).image fun x => ({x.1,x.2} : Finset (Lit V))

theorem two_ok (he : coherent E₁) (hf : coherent E₂) :
    ∀ E ∈ ({E₁,E₂} : Graph (Lit V)), coherent E := by
  intro E h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> assumption

theorem shared (he : coherent E₁) (hf : coherent E₂) (hw : E₁ ⊆ literals W)
    (hl : l₁ ∈ E₁ ∩ E₂) : {l₁} ∈ primes {E₁,E₂} W := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hl
  refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (hw h₁)),
    (prime_iff (two_ok he hf)).mpr ⟨?_,?_,?_⟩⟩
  · intro v hv hh
    exact he v ((singleton_subset_iff.mpr h₁) hv) ((singleton_subset_iff.mpr h₁) hh)
  · intro E h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> exact not_disjoint_iff.mpr ⟨_,by assumption,mem_singleton_self _⟩
  intro S hs h
  obtain ⟨u,_,hu⟩ := not_disjoint_iff.mp (h E₁ (mem_insert_self ..))
  exact Subset.antisymm hs (singleton_subset_iff.mpr ((mem_singleton.mp (hs hu)) ▸ hu))

theorem paired_choice (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W)
    (hl : l₁ ∈ E₁ \ E₂) (hm : l₂ ∈ (E₂ \ E₁).erase (negLit l₁)) :
    {l₁,l₂} ∈ primes {E₁,E₂} W := by
  obtain ⟨h₁,h₁'⟩ := mem_sdiff.mp hl
  obtain ⟨hn,hm⟩ := mem_erase.mp hm
  obtain ⟨h₂,h₂'⟩ := mem_sdiff.mp hm
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (hw h₁) (singleton_subset_iff.mpr
    (hw' h₂))), (prime_iff (two_ok he hf)).mpr ⟨?_,?_,?_⟩⟩
  · intro v ht hs
    simp only [mem_insert,mem_singleton] at ht hs
    rcases ht with h|h <;> rcases hs with h'|h'
    · exact Bool.noConfusion (congrArg Prod.snd (h.trans h'.symm))
    · rw [←h,←h'] at hn
      exact hn rfl
    · rw [←h,←h'] at hn
      exact hn rfl
    exact Bool.noConfusion (congrArg Prod.snd (h.trans h'.symm))
  · intro E h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact not_disjoint_iff.mpr ⟨_,h₁,mem_insert_self ..⟩
    exact not_disjoint_iff.mpr ⟨_,h₂,mem_insert_of_mem (mem_singleton_self _)⟩
  intro S hs h
  obtain ⟨l,hl,hL⟩ := not_disjoint_iff.mp (h E₁ (mem_insert_self ..))
  obtain ⟨m,hm,hM⟩ := not_disjoint_iff.mp (h E₂ (mem_insert_of_mem (mem_singleton_self _)))
  have hx := (mem_insert.mp (hs hL)).resolve_right
    fun ht => h₂' ((mem_singleton.mp ht) ▸ hl)
  have hy := mem_singleton.mp ((mem_insert.mp (hs hM)).resolve_left fun ht => h₁' (ht ▸ hm))
  exact Subset.antisymm hs (insert_subset (hx ▸ hL) (singleton_subset_iff.mpr (hy ▸ hM)))

end Stability

end
end Flagship.Containers.Routing.Transversal
