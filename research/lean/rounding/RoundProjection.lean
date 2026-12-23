import RoundTrace

/-!
# Minimal dense sets after deleting a sample
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def full (A : Graph V) (b : Finset V → ℝ) (E : Finset V) :=
  ∑ S ∈ A, if S ⊆ E then b S else 0

def projected (A : Graph V) (b : Finset V → ℝ) (X T : Finset V) :=
  ∑ S ∈ A, if (S \ X).Nonempty ∧ S \ X ⊆ T then b S else 0

def thick (A : Graph V) (b : Finset V → ℝ) (X T : Finset V) :=
  T.Nonempty ∧ (T.card:ℝ) - 1/2 ≤ projected A b X T

def minimal (A : Graph V) (b : Finset V → ℝ) (X T : Finset V) :=
  thick A b X T ∧ ∀ U, U ⊂ T → ¬thick A b X U

def demands (A : Graph V) (b : Finset V → ℝ) (W X : Finset V) :=
  (W \ X).powerset.filter (minimal A b X)

theorem extract (he : E ⊆ W) (h : thick A b X (E \ X)) :
    ∃ T ∈ demands A b W X, T ⊆ E := by
  let R := (E \ X).powerset.filter (thick A b X)
  obtain ⟨T,ht,hm⟩ := R.exists_min_image card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  have hs := mem_powerset.mp (mem_filter.mp ht).1
  refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (sdiff_subset_sdiff he Subset.rfl)),
    (mem_filter.mp ht).2,fun U hu hh => ?_⟩,hs.trans sdiff_subset⟩
  exact (not_lt.mpr (hm U (mem_filter.mpr
    ⟨mem_powerset.mpr (hu.1.trans hs),hh⟩))) (card_lt_card hu)

theorem keeper (h : T ∈ demands A b W X) :
    T ⊆ W ∧ Disjoint X T ∧ minimal A b X T := by
  obtain ⟨hs,ht⟩ := mem_filter.mp h
  have h₁ := mem_powerset.mp hs
  exact ⟨h₁.trans sdiff_subset,disjoint_left.mpr fun _ hx hv =>
    (mem_sdiff.mp (h₁ hv)).2 hx,ht⟩

end
end Flagship.Containers.Routing.Rounding
