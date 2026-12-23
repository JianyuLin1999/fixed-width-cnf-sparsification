import BlockWeights

/-!
# Incidence sums for required rows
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

theorem cost_two (hv : v ∈ T.free) (hne : u ≠ v) :
    scalar k * (T.yes hv).load u = T.joint v u := by
  have hi : Set.InjOn (fun R : Finset V => R.erase v)
      ↑(T.sets.filter fun R => v ∈ R) := by
    intro R hr S hs he
    exact (insert_erase (mem_filter.mp hr).2).symm.trans
      ((congrArg (insert v) he).trans (insert_erase (mem_filter.mp hs).2))
  have hy : (T.yes hv).sets = found T.sets v := rfl
  rw [load,joint,hy,found,sum_image hi,mul_sum,←sum_filter]
  refine sum_congr rfl fun R hr => ?_
  have ht := (mem_filter.mp hr).2
  have he : scalar k * (T.yes hv).atom (R.erase v) = T.atom R := by
    change scalar k * (T.saved.mult * (product (fun _ => scalar k) (R.erase v) *
      T.reward (insert v (R.erase v)))) = _
    rw [atom,insert_erase ht,mul_left_comm,←mul_assoc (scalar k),product,product]
    rw [show scalar k * ∏ _ ∈ R.erase v, scalar k = ∏ _ ∈ R, scalar k from
      mul_prod_erase R (fun _ => scalar k) ht]
  simp only [part,mem_erase,hne,ne_eq,not_false_eq_true,true_and,mul_ite,he,mul_zero]

theorem row (he : T.required E) : T.total ≤ ∑ v ∈ E, T.load v := by
  rw [←T.sum_atom]
  simp only [load]
  rw [sum_comm (s:=E)]
  refine sum_le_sum fun R hr => ?_
  obtain ⟨v,hv,hR⟩ := not_disjoint_iff.mp (he.2 R hr)
  have h := single_le_sum (s:=E) (f:=T.part R) (fun u _ => T.part_nn R u) hv
  simpa only [part,hR,↓reduceIte] using h

theorem largest (he : T.required E) (hn : E.Nonempty) :
    ∃ v ∈ E, T.total ≤ E.card * T.load v := by
  obtain ⟨v,hv,hm⟩ := E.exists_max_image T.load hn
  exact ⟨v,hv,(T.row he).trans ((sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul]))⟩

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
