import BlockPairTerms

/-!
# Classification and enumeration of prime terms for two clauses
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

theorem pair_union (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W) :
    primes {E₁,E₂} W = terms₁ E₁ E₂ ∪ terms₂ E₁ E₂ := by
  have h := two_ok he hf
  ext R
  rw [mem_union]
  constructor
  · intro hr
    obtain ⟨hc,hm,ht⟩ := (prime_iff h).mp (mem_filter.mp hr).2
    by_cases hd : Disjoint (E₁ ∩ E₂) R
    · right
      have hp := (compatible (Nat.le_max_left E₁.card E₂.card)
        (Nat.le_max_right E₁.card E₂.card) hc (hm _ (mem_insert_self ..))
        (hm _ (mem_insert_of_mem (mem_singleton_self _)))).2.2 hd
      change ∃ l ∈ E₁ \ (E₁ ∩ E₂), l ∈ R ∧ ¬Disjoint ((E₂ \ E₁).erase (negLit l)) R at hp
      rw [outside] at hp
      obtain ⟨l,hl,hl',hh⟩ := hp
      obtain ⟨m,hm,hm'⟩ := not_disjoint_iff.mp hh
      have hu := paired_choice he hf hw hw' hl hm
      have hs := ht {l,m} (insert_subset hl' (singleton_subset_iff.mpr hm'))
        (prime_ready h W _ hu).2.1
      exact mem_image.mpr ⟨⟨l,m⟩,mem_sigma.mpr ⟨hl,hm⟩,hs⟩
    left
    obtain ⟨l,hl,hR⟩ := not_disjoint_iff.mp hd
    have hu := shared he hf hw hl
    exact mem_image.mpr ⟨l,hl,ht {l} (singleton_subset_iff.mpr hR) (prime_ready h W _ hu).2.1⟩
  rintro (hh|hh)
  · obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
    exact shared he hf hw hl
  obtain ⟨⟨l,m⟩,h,rfl⟩ := mem_image.mp hh
  exact paired_choice he hf hw hw' (mem_sigma.mp h).1 (mem_sigma.mp h).2

theorem distinct₁₂ (h : (⟨l₁,l₂⟩ : Sigma (fun _ : Lit V => Lit V)) ∈ choices₂ E₁ E₂) :
    l₁ ∈ E₁ ∧ l₂ ∉ E₁ ∧ l₁ ≠ l₂ := by
  obtain ⟨hl,hm⟩ := mem_sigma.mp h
  have ht := (mem_sdiff.mp hl).1
  have hu := (mem_sdiff.mp (mem_erase.mp hm).2).2
  exact ⟨ht,hu,by rintro rfl;exact hu ht⟩

theorem two_size (h : R₀ ∈ terms₂ E₁ E₂) : R₀.card = 2 := by
  obtain ⟨⟨l,m⟩,hm,rfl⟩ := mem_image.mp h
  simp only [card_pair (distinct₁₂ hm).2.2]

theorem cardinality₂ (E F : Finset (Lit V)) :
    (terms₂ E F).card + oppositeCount E F = (E \ F).card * (F \ E).card := by
  rw [terms₂,card_image_of_injOn,choices₂,card_sigma]
  · exact partners_count E F
  rintro ⟨l,m⟩ h ⟨l',m'⟩ h' he
  obtain ⟨hl,hm,hn⟩ := distinct₁₂ h
  obtain ⟨hl',hm',_⟩ := distinct₁₂ h'
  change ({l,m} : Finset _) = {l',m'} at he
  have hx : l ∈ ({l',m'} : Finset _) := he ▸ mem_insert_self ..
  have hy := (mem_insert.mp hx).resolve_right
    fun hh => hm' ((mem_singleton.mp hh) ▸ hl)
  subst l'
  have hi : m ∈ ({l,m'} : Finset _) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  have ht := mem_singleton.mp ((mem_insert.mp hi).resolve_left (Ne.symm hn))
  subst m'
  rfl

end Stability

end
end Flagship.Containers.Routing.Transversal
