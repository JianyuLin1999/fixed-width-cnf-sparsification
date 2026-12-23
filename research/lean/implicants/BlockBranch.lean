import BlockRow

/-!
# How a subfamily of minimal transversals changes after a query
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

def remaining (H : Graph V) (v : V) := H.filter fun E => v ∉ E
def found (A : Graph V) (v : V) := (A.filter (fun R => v ∈ R)).image fun R => R.erase v
def addBack (v : V) (b : Finset V → ℝ) := fun Q => b (insert v Q)

theorem meets_true (h : meets H R) (v : V) : meets (remaining H v) (R.erase v) := by
  intro E he hd
  obtain ⟨hE,hv⟩ := mem_filter.mp he
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp (h E hE)
  exact disjoint_left.mp hd hu (mem_erase.mpr ⟨by rintro rfl;exact hv hu,hu'⟩)

theorem extend (h : meets (remaining H v) S) : meets H (insert v S) := by
  intro E he hd
  have hv : v ∉ E := fun hv => disjoint_left.mp hd hv (mem_insert_self ..)
  exact h _ (mem_filter.mpr ⟨he,hv⟩) (hd.mono_right (subset_insert ..))

theorem erase_minimal (h : minimal H R) (hv : v ∈ R) :
    minimal (remaining H v) (R.erase v) := by
  refine ⟨meets_true h.1 v,fun S hS hs => ?_⟩
  have hx : insert v S = R := h.2 _ (insert_subset hv (hS.trans (erase_subset ..))) (extend hs)
  have hn : v ∉ S := fun hh => notMem_erase _ _ (hS hh)
  exact (erase_insert hn).symm.trans (congrArg (fun X => X.erase v) hx)

theorem on_success (ha : ready H W A) (v : V) :
    ready (remaining H v) (W.erase v) (found A v) := by
  intro S hs
  obtain ⟨R,hR,rfl⟩ := mem_image.mp hs
  obtain ⟨hr,hv⟩ := mem_filter.mp hR
  exact ⟨erase_subset_erase _ (ha _ hr).1,erase_minimal (ha _ hr).2 hv⟩

theorem on_miss (ha : ready H W A) (v : V) :
    ready H (W.erase v) (remaining A v) := by
  intro R hr
  obtain ⟨hr,hv⟩ := mem_filter.mp hr
  exact ⟨fun u hu => mem_erase.mpr ⟨by rintro rfl;exact hv hu,(ha _ hr).1 hu⟩,(ha _ hr).2⟩

end
end Flagship.Containers.Routing.Transversal
