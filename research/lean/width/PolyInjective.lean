import PolyGrid
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Poly
open Grid Roots
variable {k : ℕ} {K B : Type*} [Field K]

/-- Every full transversal of distinct columns has at most one interpolant. -/
theorem interpolate_unique (E : Fin k × B ↪ K) (x : Fin k → B)
    {v w : Vec K k} (h : ∀ i, value v (E (i,x i)) = value w (E (i,x i))) : v = w := by
  let t := fun i => E (i, x i)
  have ht : Function.Injective t := fun _ _ he => congrArg Prod.fst (E.injective he)
  have hu : IsUnit (Matrix.vandermonde t) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact ht
  apply Matrix.mulVec_injective_of_isUnit hu
  funext i
  simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, value, t, mul_comm] using h i

lemma draw_cell (E : Fin k × B ↪ K) (x : Fin k → B) (v : Vec K k) (i : Fin k) :
    cell E v i (x i) ∈ draw E (x,v) :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem draw_injective (E : Fin k × B ↪ K) : Function.Injective (draw E) := by
  rintro ⟨x,v⟩ ⟨y,w⟩ h
  have same (i : Fin k) : cell E v i (x i) = cell E w i (y i) := by
    have hm := draw_cell E x v i
    rw [h] at hm
    obtain ⟨j,_,he⟩ := mem_image.mp hm
    have hij : j = i := congrArg Prod.fst he
    subst j
    exact he.symm
  have hxy : x = y := funext fun i => congrArg (fun p => p.2.1) (same i)
  subst y
  have hvw : v = w := interpolate_unique E x (fun i => congrArg (fun p => p.2.2) (same i))
  rw [hvw]

end Flagship.Poly
