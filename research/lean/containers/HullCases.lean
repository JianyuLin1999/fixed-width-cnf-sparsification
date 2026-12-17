import HullLower
import HullLeaves

/-!
# A price in pairs or an exponential family of distinct unions
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}

namespace Private
variable {s : ℕ}


variable {A : Graph (Vtx s)}

def easy (A : Graph (Vtx s)) := univ.filter (fun i : I s => ∃ D ∈ A, D ⊆ pair i)
def hard (A : Graph (Vtx s)) := univ.filter (fun i : I s => ¬ ∃ D ∈ A, D ⊆ pair i)
def forced (A : Graph (Vtx s)) := hard A ×ˢ (univ : Finset (Fin (s^5)))

theorem count (A : Graph (Vtx s)) :
    (easy A).card + (hard A).card = s^6 := by
  rw [easy,hard,card_filter_add_card_filter_not,pair_count]

theorem forced_count (A : Graph (Vtx s)) :
    (forced A).card = (hard A).card*s^5 := by simp [forced]

theorem few (ha : Covers A (family s)) (hp : 0 < p) (hp' : p ≤ 1) :
    p^(2*s^3) * (1+p)^(#(hard A)*s^5) ≤ ordinary A p := by
  have hh (j : J s) : ∃ D ∈ A, D ⊆ triple j := ha.1 _ (mem_image_of_mem triple (mem_univ _))
  choose g hg hu using hh
  have ht (i : J s) (hi : i ∈ forced A) : tip i ∈ g i := by
    have h := (mem_filter.mp (mem_product.mp hi).1).2
    by_contra h'
    exact h ⟨g i,hg i,fun _ hv => (mem_insert.mp (hu i hv)).resolve_left
      (by intro he; exact h' (he ▸ hv))⟩
  rw [←base_card,←forced_count]
  refine indexed _ g tip (fun i _ => hg i) (fun i hi j _ =>
    ⟨fun h => (tip_in i j).mp (hu j h),fun h => h ▸ ht i hi⟩) ?_ hp hp'
  intro j _ v hv
  rcases mem_insert.mp (hu j hv) with h|h
  · exact mem_insert.mpr (Or.inl h)
  refine mem_insert_of_mem ?_
  rcases mem_insert.mp h with h|h
  · exact mem_image.mpr ⟨_,mem_univ _,h.symm⟩
  exact mem_image.mpr ⟨_,mem_univ _,(mem_singleton.mp h).symm⟩

theorem many (ha : Covers A (family s)) (hp : 0 ≤ p) :
    1 + p ≤ ordinary A p ∨ 1 + (easy A).card*p^2 ≤ ordinary A p := by
  by_cases hh : ∃ D ∈ A, D.card = 1
  · obtain ⟨D,hd,he⟩ := hh
    have h := plus hp (singleton_subset_iff.mpr hd) (k:=1)
      (fun E hE => by rw [mem_singleton.mp hE];exact ⟨card_pos.mp (by omega),he⟩)
    exact Or.inl (by simpa using h)
  have h : (easy A).image pair ⊆ A := by
    intro E hE
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hE
    obtain ⟨D,hd,hsub⟩ := (mem_filter.mp hi).2
    have hD := (ha.2 D hd).1.card_pos
    have hd' : D.card ≠ 1 := fun h => hh ⟨D,hd,h⟩
    have heq : D = pair i := eq_of_subset_of_card_le hsub (by rw [pair_card];omega)
    rwa [←heq]
  have hl := plus hp h (k:=2) (fun E hE => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hE
    exact ⟨card_pos.mp (by rw [pair_card]; decide),pair_card i⟩)
  rw [card_image_of_injective _ pair_inj] at hl
  exact Or.inr hl


end Private

end Growth
end
end Flagship.Containers.Fragments
