import EdgeSlack

/-!
# A local description of the equality graphs
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

/-- Every path of three steps closes, allowing repeated vertices in the path. -/
def ClosedPairs (H : Graph V) : Prop :=
  ∀ i j x y, ({i,j} : Finset V) ∈ H → ({i,x} : Finset V) ∈ H →
    ({j,y} : Finset V) ∈ H → ({x,y} : Finset V) ∈ H

/-- Each nonisolated site has weighted degree one. -/
def UnitDegrees (H : Graph V) (W : Finset V) (w : V → ℝ) : Prop :=
  ∀ i j, ({i,j} : Finset V) ∈ H → deg H W w i = 1

theorem pair_in (hb : Based H W) (h : ({i,j} : Finset V) ∈ H) : i ∈ W ∧ j ∈ W :=
  ⟨(hb _ h).2 (by simp),(hb _ h).2 (by simp)⟩

theorem single_legal (hr : ranked H W 2) (ho : Loopless H) (i : V) :
    Legal H {i} := (legal_at hr ho hr.base.empty_ok i).2 (by simp)

theorem blocked_by (hb : Based H W) (h : ({i,j} : Finset V) ∈ H) (hj : j ∈ X) :
    i ∈ blocked H W X :=
  mem_filter.mpr ⟨(pair_in hb h).1,fun he => he _ h (insert_subset
    (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hj)))⟩

theorem tight.local_form (he : tight H W w t T) (hr : ranked H W 2)
    (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w T) :
    Loopless H ∧ UnitDegrees H W w ∧ ClosedPairs H := by
  have ho := he.loopless hr hw ht hc
  have hv := he.full hr hw ht hc
  subst T
  refine ⟨ho,?_,?_⟩
  · intro i j hij
    exact (he.each hr ho hw ht hc (singleton_subset_iff.mpr (pair_in hr.base hij).2)
      (single_legal hr ho j) (blocked_by hr.base hij (mem_singleton_self _))).1
  intro i j x y hij hix hjy
  by_contra hn
  have hx : Legal H {x,y} := by
    rw [legal_at hr ho (single_legal hr ho y)]
    simp [adj,hn]
  have hs : ({x,y} : Finset V) ⊆ W := insert_subset (pair_in hr.base hix).2
    (singleton_subset_iff.mpr (pair_in hr.base hjy).2)
  have hi := blocked_by hr.base hix (mem_insert_self x ({y} : Finset V))
  have hj := blocked_by hr.base hjy (show y ∈ ({x,y} : Finset V) by simp)
  have hz := (he.each hr ho hw ht hc hs hx hi).2
  have hp : w j ≤ deg H (blocked H W {x,y}) w i :=
    single_le_sum (f:=w) (fun v _ => (hw v).le) (adj_mem.mpr ⟨hj,hij⟩)
  exact (hw j).not_ge (hp.trans_eq hz)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
