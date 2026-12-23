import KeepPivot

/-!
# The exact correction for nonuniform deletion in a linear hypergraph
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

def petalPrice (H : Graph V) (p : V → ℝ) (u v : V) :=
  ∑ E ∈ H, if u ∈ E ∧ v ∈ E then
     (1 - Transversal.rests p (E.erase u)) / (E.erase u).card else 0

theorem on_row (hl : linear H) (he : E ∈ H) (hu : u ∈ E) (hv : v ∈ E.erase u) (p : V → ℝ) :
    petalPrice H p u v = (1 - Transversal.rests p (E.erase u)) / (E.erase u).card := by
  rw [petalPrice,sum_eq_single_of_mem E he]
  · exact if_pos ⟨hu,(mem_erase.mp hv).2⟩
  intro F hf hn
  refine if_neg fun h => (mem_erase.mp hv).1 ?_
  exact hl F hf E he hn u h.1 hu v h.2 (mem_erase.mp hv).2

theorem tight_row (hl : linear H) (p : V → ℝ) (u : V) :
    balanced H p (petalPrice H p u) u := by
  intro E he hu
  by_cases hn : (E.erase u).Nonempty
  · have ht : (0:ℝ) < (E.erase u).card := by exact_mod_cast card_pos.mpr hn
    rw [sum_congr rfl (fun v hv => on_row hl he hu hv p),sum_const,nsmul_eq_mul]
    field_simp
  simp [not_nonempty_iff_eq_empty.mp hn,Transversal.rests]

theorem identity (hb : Based H W) (hl : linear H) (z p w : V → ℝ) :
    gap H W z p w = ∑ u ∈ W,
      fanSum H W z (fun v => z v * petalPrice H p u v) (unitAt (fun v => w v * p v) u) :=
  by_vertex hb hl (tight_row hl p) z w

end
end Flagship.Containers.Routing.Persistence
