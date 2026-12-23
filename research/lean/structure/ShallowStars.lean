import HalfCost
import PivotalTrade

/-!
# Repricing a minimal difference by the cost of its entire star
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


/-- Sets in the indicated family contain all the marked points. -/
def through (H : Graph V) (F : Finset V) := H.filter fun E => F ⊆ E

def fee (q : ℝ) (H : Graph V) (F : Finset V) := Half.τ q (through H F)

theorem based (hb : Based H W) (F : Finset V) : Based (through H F) W :=
  fun E he => hb E (mem_filter.mp he).1

theorem assembly (hb : Based H W) (hq : 0 ≤ q) (hc : Covers A H) :
    ∃ G, Covers G H ∧ bill q G ≤ ∑ F ∈ A, fee q H F := by
  choose g hg he _ using fun F => Half.optimal (based hb F) q
  refine ⟨A.biUnion g,⟨?_,?_⟩,?_⟩
  · intro E hm
    obtain ⟨F,hf,hs⟩ := hc.1 E hm
    obtain ⟨T,ht,hu⟩ := (hg F).1 E (mem_filter.mpr ⟨hm,hs⟩)
    exact ⟨T,mem_biUnion.mpr ⟨F,hf,ht⟩,hu⟩
  · intro T ht
    obtain ⟨F,_,hm⟩ := mem_biUnion.mp ht
    obtain ⟨hn,E,he',hs⟩ := (hg F).2 T hm
    exact ⟨hn,E,(mem_filter.mp he').1,hs⟩
  · simp only [fee,←he]
    clear hc
    induction A using Finset.induction_on with
    | empty => simp [bill_none]
    | @insert F A hf ih =>
      rw [biUnion_insert,sum_insert hf]
      exact (subadd (fun _ => hq) _ _).trans (add_le_add le_rfl ih)

/-- All distinct nonempty traces on C, including traces of size one. -/
def view (H : Graph V) (C : Finset V) :=
  (H.image (fun E => E ∩ C)).erase ∅

theorem mem_view : T ∈ view H C ↔ T.Nonempty ∧ ∃ E ∈ H, E ∩ C = T := by
  rw [view,mem_erase,nonempty_iff_ne_empty,mem_image]

theorem inside (ht : T ∈ view H C) : T ⊆ C := by
  obtain ⟨_,E,_,rfl⟩ := mem_view.mp ht
  exact inter_subset_right

theorem restrict (hb : Based H W) (hn : F.Nonempty) (hs : F ⊆ C) (q : ℝ) :
    fee q H F ≤ bill q (through (view H C) F) := by
  refine Half.lower (based hb F) q _ ⟨?_,?_⟩
  · intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    have hm := subset_inter h' hs
    exact ⟨E ∩ C,mem_filter.mpr ⟨mem_view.mpr ⟨hn.mono hm,E,h,rfl⟩,hm⟩,inter_subset_left⟩
  · intro T ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    obtain ⟨hn',E,he,rfl⟩ := mem_view.mp h
    exact ⟨hn',E,mem_filter.mpr ⟨he,h'.trans inter_subset_left⟩,inter_subset_left⟩

end
end Flagship.Containers.Routing.Traces
