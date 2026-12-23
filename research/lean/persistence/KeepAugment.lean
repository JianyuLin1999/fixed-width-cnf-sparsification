import KeepPair

/-!
# A two-vertex repair gives a failure of augmentation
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

def augment (H : Graph V) (W : Finset V) :=
  ∀ I ⊆ W, ∀ J ⊆ W, Legal H I → Legal H J → I.card < J.card →
    ∃ v ∈ J, v ∉ I ∧ Legal H (insert v I)

theorem of_augment (ha : augment H W) : regular H W := by
  by_contra hn
  obtain ⟨Z,hz,⟨u,hu⟩,R,hr,hc⟩ := witness hn
  have hv := core_sub _ _ hu
  have hi := (repair_iff.mp hr).2.1
  have hj := (pivotal hv (mem_filter.mp hu).2.1).mp hu
  have ht : (Z \ R).card < (Z.erase u).card := by
    have hl := card_le_card (repair_sub hr)
    rw [card_sdiff_of_subset (repair_sub hr),card_erase_of_mem hv]
    omega
  obtain ⟨v,hv,hn,hy⟩ := ha _ (sdiff_subset.trans hz) _
    ((erase_subset u Z).trans hz) hi hj ht
  have h : v ∈ R := by
    by_contra he
    exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,he⟩)
  exact erased hr h hy

def fork (H : Graph V) (W : Finset V) :=
  ∃ Y ⊆ W, Legal H Y ∧ ∃ R, fan H W Y R ∧ R.card = 2 ∧ (pivots H Y R).Nonempty

theorem of_fan (hy : Legal H Y) (hf : fan H W Y R) (hp : (pivots H Y R).Nonempty) :
    bad H (Y ∪ R) := by
  rw [pivot_set hy hf] at hp
  exact bad_iff.mpr ⟨hp,R,recover hy hf⟩

theorem fork_iff : fork H W ↔ ¬regular H W := by
  constructor
  · rintro ⟨Y,hs,hy,R,hf,_,hp⟩ hr
    exact hr _ (union_subset hs (inside hf)) (of_fan hy hf hp)
  intro hn
  obtain ⟨Z,hz,hc,R,hr,ht⟩ := witness hn
  obtain ⟨x,hx⟩ := hc
  obtain ⟨hy,hf⟩ := reverse hz (mem_filter.mp hx).2.1 hr
  refine ⟨Z \ R,sdiff_subset.trans hz,hy,R,hf,ht,?_⟩
  rw [pivot_set hy hf,sdiff_union_of_subset (repair_sub hr)]
  exact ⟨x,hx⟩

end
end Flagship.Containers.Routing.Persistence
