import EventInsertion

/-!
# The balanced two-part threshold for insertion probabilities
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}


def gap (r : ℕ) (a : ℝ) := a^(r/2)+a^(r-r/2)-1

theorem at_most (r : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) : gap r a ≤ 1 := by
  rw [gap]
  linarith only [pow_le_one₀ ha ha' (n:=r/2),pow_le_one₀ ha ha' (n:=r-r/2)]

theorem balance (ha : 0 ≤ a) (ha' : a ≤ 1) (hi : i ≤ j) (hr : i+j ≤ r) :
    gap r a ≤ a^i+a^j-1 := by
  have h₁ : a^(r-r/2) ≤ a^i := pow_le_pow_of_le_one ha ha' (by omega)
  have h₂ : a^(r/2-i) ≤ 1 := pow_le_one₀ ha ha'
  have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have he : a^i*a^(r/2-i) = a^(r/2) := by rw [← pow_add];congr;omega
  have hf : a^(r-r/2)*a^(r/2-i) = a^(r-i) := by rw [← pow_add];congr;omega
  have h₄ : a^(r-i) ≤ a^j := pow_le_pow_of_le_one ha ha' (by omega)
  rw [gap]
  linarith only [h₃,he,hf,h₄]

theorem least (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : i+j ≤ r) :
    gap r a ≤ a^i+a^j-1 := by
  rcases le_total i j with h|h
  · exact balance ha ha' h hr
  rw [add_comm (a^i)]
  exact balance ha ha' h (by omega)

variable {G : Graph V}
structure Local (G : Graph V) (r : ℕ) : Prop where
  no_empty : ∅ ∉ G
  small : ∀ E ∈ G, E.card ≤ r
  minimal : ∀ E ∈ G, ∀ U, U ⊂ E → Legal G U

variable [Fintype V] [DecidableEq V]

structure Good (G : Graph V) (r : ℕ) (p a : ℝ) : Prop extends Local G r where
  pp : 0 < p
  ps : p < 1/2
  nn : 0 ≤ a
  cap : a ≤ 1
  tested : Tested G p a

theorem Good.separated (h : Good G r p a) {A E : Finset V} (ha : A.Nonempty)
    (hd : 0 < d) (he : E ∈ link G A d) :
    deficit G (mu p G) A + deficit G (mu p G) (E \ A) ≤ 1-gap r a := by
  obtain ⟨hh,hA,hc⟩ := mem_link.mp he
  have h₁ : A ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hA,by intro he; subst E;omega⟩
  have h₂ : E \ A ⊂ E := by
    obtain ⟨v,hv⟩ := ha
    exact ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs (hA hv))).2 hv⟩
  have ht := least h.nn h.cap (show A.card + (E \ A).card ≤ r by
    rw [card_sdiff_of_subset hA]
    have := h.small _ hh
    omega)
  linarith only [ht,h.tested A (h.minimal _ hh _ h₁),h.tested _ (h.minimal _ hh _ h₂)]

end
end Flagship.Containers.Test
