import KeepExchange
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Identification with a matroid on the specified ground set
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def matroidal (H : Graph V) (W : Finset V) :=
  ∃ M : Matroid V, M.E = (W : Set V) ∧
    ∀ I : Finset V, M.Indep (I : Set V) ↔ I ⊆ W ∧ Legal H I

theorem matroid_iff (hb : Based H W) : matroidal H W ↔ regular H W := by
  rw [regular_iff]
  constructor
  · rintro ⟨M,_,hm⟩ I hi J hj hI hJ hc
    have ht : (I : Set V).encard < (J : Set V).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hc
    obtain ⟨v,⟨hv,hv'⟩,hx⟩ :=
      ((hm I).mpr ⟨hi,hI⟩).exists_insert_of_encard_lt ((hm J).mpr ⟨hj,hJ⟩) ht
    rw [←coe_insert] at hx
    exact ⟨v,hv,hv',((hm _).mp hx).2⟩
  intro ha
  let L (I : Finset V) := I ⊆ W ∧ Legal H I
  have he : L ∅ := by
    refine ⟨empty_subset _,fun E hE hs => ?_⟩
    obtain ⟨v,hv⟩ := (hb E hE).1
    exact notMem_empty _ (hs hv)
  have hd : ∀ ⦃I J⦄, L J → I ⊆ J → L I :=
    fun _ _ h hs => ⟨hs.trans h.1,legal_sub h.2 hs⟩
  have hg : ∀ ⦃I J⦄, L I → L J → I.card < J.card → ∃ v ∈ J, v ∉ I ∧ L (insert v I) := by
    intro I J hi hj hc
    obtain ⟨v,hv,hn,ht⟩ := ha I hi.1 J hj.1 hi.2 hj.2 hc
    exact ⟨v,hv,hn,insert_subset (hj.1 hv) hi.1,ht⟩
  have hs : ∀ ⦃I⦄, L I → (I : Set V) ⊆ W := fun _ h => coe_subset.mpr h.1
  refine ⟨(IndepMatroid.ofFinset W L he hd hg hs).matroid,rfl,fun I => ?_⟩
  exact IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep W L he hd hg hs)

end
end Flagship.Containers.Routing.Persistence
