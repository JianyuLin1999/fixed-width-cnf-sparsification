import RoundBilling
import RoundHot

/-!
# Constructing an integral cover from the two samples
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def raw (A : Graph V) (b : Finset V → ℝ) (W X : Finset V) (G : Graph V) :=
  pins (hot A b X) ∪ ((G.image fun S => S \ X) ∪
    ((demands A b W X).filter fun T => Disjoint G (batch A X T)))

def useful (H G : Graph V) :=
  G.filter fun T => T.Nonempty ∧ ∃ E ∈ H, T ⊆ E

theorem hits (hs : ∀ S ∈ A, S.Nonempty) (hb : ∀ S ∈ A, 0 ≤ b S)
    (he : E.Nonempty) (hE : E ⊆ W) (hd : (E.card:ℝ) - 1/2 ≤ full A b E)
    (X : Finset V) (G : Graph V) : ∃ T ∈ raw A b W X G, T.Nonempty ∧ T ⊆ E := by
  by_cases h : ∃ v ∈ E, v ∈ hot A b X
  · obtain ⟨v,hv,hu⟩ := h
    exact ⟨{v},mem_union_left _ (mem_image.mpr ⟨v,hu,rfl⟩), singleton_nonempty _,
      singleton_subset_iff.mpr hv⟩
  obtain ⟨T,ht,hT⟩ := extract hE (enough hs hb he hd fun v hv hx => h ⟨v,hv,hx⟩)
  by_cases hu : Disjoint G (batch A X T)
  · exact ⟨T,mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ht,hu⟩)),
      (keeper ht).2.2.1.1,hT⟩
  obtain ⟨S,hg,hh⟩ := not_disjoint_iff.mp hu
  obtain ⟨_,hn,h₁⟩ := mem_filter.mp hh
  exact ⟨S \ X,mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨S,hg,rfl⟩)),
    hn,h₁.trans hT⟩

theorem cover (hs : ∀ S ∈ A, S.Nonempty) (hb : ∀ S ∈ A, 0 ≤ b S)
    (he : ∀ E ∈ H, E.Nonempty) (hW : ∀ E ∈ H, E ⊆ W)
    (hd : ∀ E ∈ H, (E.card:ℝ) - 1/2 ≤ full A b E) (X : Finset V) (G : Graph V) :
    Covers (useful H (raw A b W X G)) H := by
  refine ⟨fun E h => ?_,fun _ h => (mem_filter.mp h).2⟩
  obtain ⟨T,ht,hn,hT⟩ := hits hs hb (he E h) (hW E h) (hd E h) X G
  exact ⟨T,mem_filter.mpr ⟨ht,hn,E,h,hT⟩,hT⟩

end
end Flagship.Containers.Routing.Rounding
