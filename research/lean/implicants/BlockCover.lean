import BlockCross

/-!
# Single and paired choices covering every term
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

namespace Family
variable (T : Family V k)

variable {D : V → Finset V}

def rect (R X : Finset V) (D : V → Finset V) :=
  ∑ v ∈ X, ∑ u ∈ D v, if v ∈ R then T.part R u else 0

theorem rect_nn (R X : Finset V) (D : V → Finset V) : 0 ≤ T.rect R X D :=
  sum_nonneg fun v _ => sum_nonneg fun u _ => by
    split
    · exact T.part_nn R u
    exact le_rfl

theorem pair_fee (hv : v ∈ X) (hr : v ∈ R) (hy : ¬Disjoint (D v) R) :
    T.atom R ≤ T.rect R X D := by
  obtain ⟨u,hu,hs⟩ := not_disjoint_iff.mp hy
  have ht : ∀ v : V, ∀ u : V, 0 ≤ if v ∈ R then T.part R u else 0 := by
    intro v u
    split
    · exact T.part_nn R u
    exact le_rfl
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ l ∈ D i, if i ∈ R then T.part R l else 0)
    (fun i _ => sum_nonneg fun l _ => ht i l) hv)
  refine le_trans ?_ (single_le_sum (f:=fun l => if v ∈ R then T.part R l else 0)
    (fun l _ => ht v l) hu)
  simp [hr,hs,part]

theorem cover
    (h : ∀ R ∈ T.sets, Disjoint S R → ∃ v ∈ E \ S, v ∈ R ∧ ¬Disjoint (D v) R) :
    T.total ≤ T.loads S + T.cross (E \ S) D := by
  have ht : T.cross (E \ S) D = ∑ R ∈ T.sets, T.rect R (E \ S) D := by
    simp only [rect,cross,joint]
    rw [sum_comm (s:=T.sets)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [ht,loads]
  simp only [load]
  rw [sum_comm (s:=S),←sum_add_distrib,←T.sum_atom]
  refine sum_le_sum fun R hr => ?_
  by_cases hd : Disjoint S R
  · obtain ⟨v,hv,hR,hh⟩ := h R hr hd
    exact (T.pair_fee hv hR hh).trans
      (le_add_of_nonneg_left (sum_nonneg fun u _ => T.part_nn ..))
  obtain ⟨v,hv,hR⟩ := not_disjoint_iff.mp hd
  have hs := single_le_sum (f:=T.part R) (fun u _ => T.part_nn R u) hv
  rw [part,if_pos hR] at hs
  exact hs.trans (le_add_of_nonneg_right (T.rect_nn ..))

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
