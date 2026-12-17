import HitAgreement
import OrderTwins

/-!
# Two disjoint copies of a bounded set of exceptional vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

namespace Twins
variable {π : Equiv.Perm (Fin n)}

theorem other (hn : 2*S.card ≤ n) :
    ∃ T, Disjoint S T ∧ S.card = T.card := by
  have h : S.card ≤ (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,ht,hc⟩ := le_card_iff_exists_subset_card.mp h
  exact ⟨T,disjoint_left.mpr fun _ hv hx => (Finset.mem_sdiff.mp (ht hx)).2 hv,hc.symm⟩

theorem exchange (hd : Disjoint S T) (hc : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin n), S.map π.toEmbedding = T ∧
      ∀ v ∉ S ∪ T, π v = v := by
  let e := Finset.equivOfCardEq hc
  let f (v : Fin n) : Fin n := if h : v ∈ S then e ⟨v,h⟩ else
    if h : v ∈ T then e.symm ⟨v,h⟩ else v
  have hf : Involutive f := by
    intro v
    by_cases hv : v ∈ S
    · have hh := (e ⟨v,hv⟩).property
      have hu : (e ⟨v,hv⟩).val ∉ S := fun h => disjoint_left.mp hd h hh
      simp [f,hv,hu,hh]
    by_cases ht : v ∈ T
    · have hh := (e.symm ⟨v,ht⟩).property
      simp [f,hv,ht,hh]
    simp [f,hv,ht]
  let π := hf.toPerm
  refine ⟨π,?_,?_⟩
  · refine eq_of_subset_of_card_le ?_ (by rw [card_map,hc])
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    change f v ∈ T
    simpa only [f,dif_pos hv] using (e ⟨v,hv⟩).property
  intro v hv
  change f v = v
  simp only [Finset.mem_union,not_or] at hv
  simp [f,hv.1,hv.2]

def block (S : Finset (Fin n)) : Host n := (pairs n).filter fun E => ¬Disjoint E S
theorem block_sub (S : Finset (Fin n)) : block S ⊆ pairs n := filter_subset _ _

theorem block_eq (hπ : S.map π.toEmbedding = T) :
    (block S).image (Finset.map π.toEmbedding) = block T := by
  have h (E : Finset (Fin n)) :
      E.map π.toEmbedding ∈ block T ↔ E ∈ block S := by
    rw [←hπ]
    simp only [block,pairs,mem_filter,mem_powersetCard,subset_univ,card_map,Finset.disjoint_map]
  ext E
  obtain ⟨U,rfl⟩ : ∃ U, Finset.map π.toEmbedding U = E :=
    ⟨E.map π.symm.toEmbedding,by ext v; simp⟩
  rw [h,Finset.mem_image]
  simp only [(Finset.map_injective π.toEmbedding).eq_iff,exists_eq_right]

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
