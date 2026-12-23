import KeepExactTail

/-!
# Encoding all allowed exchanges at one vertex as faces on the other vertices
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

def optionAt (H : Graph V) (W Y : Finset V) (u : V) (R : Finset V) :=
  R ⊆ available H W Y u ∧ allows H Y u R

theorem closed_options (H : Graph V) (W Y : Finset V) (u : V) :
    closedUnder (optionAt H W Y u) :=
  fun _ _ h hs => ⟨hs.trans h.1,allows_sub h.2 hs⟩

theorem options_sub (hy : Legal H Y) (hu : u ∈ Y) : available H W Y u ⊆ W.erase u := by
  intro v hv
  obtain ⟨hv,hn⟩ := mem_filter.mp (mem_filter.mp hv).1
  refine mem_erase.mpr ⟨?_,hv⟩
  rintro rfl
  exact hn (by rwa [insert_eq_of_mem hu])

def pivotMass (H : Graph V) (W Y : Finset V) (q : V → ℝ) (u : V) :=
  ∑ P ∈ (available H W Y u).powersetCard 2, product q P * (if allows H Y u P then 1 else 0)

theorem all_options (hy : Legal H Y) (hu : u ∈ Y) (W : Finset V) (q : V → ℝ) :
    sumAt H W Y q u = tail (optionAt H W Y u) q (W.erase u) := by
  rw [sumAt,tail]
  let g (R : Finset V) := product q R * (if 2 ≤ R.card ∧ optionAt H W Y u R then 1 else 0)
  refine Eq.trans (b:=∑ R ∈ (available H W Y u).powerset, g R) (sum_congr rfl ?_)
    (sum_subset (powerset_mono.mpr (options_sub hy hu)) ?_)
  · intro R hr
    simp [g,optionAt,mem_powerset.mp hr]
  intro R _ hn
  simp [g,optionAt,mt mem_powerset.mpr hn]

theorem pair_options (hy : Legal H Y) (hu : u ∈ Y) (W : Finset V) (q : V → ℝ) :
    pivotMass H W Y q u = faceMass (optionAt H W Y u) q (W.erase u) 2 := by
  rw [pivotMass,faceMass]
  have he : faces (optionAt H W Y u) (W.erase u) 2 =
      ((available H W Y u).powersetCard 2).filter (allows H Y u) := by
    ext P
    simp only [faces,mem_filter,mem_powersetCard,optionAt]
    exact ⟨fun h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩,fun h =>
      ⟨⟨h.1.1.trans (options_sub hy hu),h.1.2⟩,h.1.1,h.2⟩⟩
  simp [he,sum_filter,mul_ite]

end
end Flagship.Containers.Routing.Persistence
