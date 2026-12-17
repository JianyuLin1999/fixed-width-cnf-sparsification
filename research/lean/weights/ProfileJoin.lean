import ProfileSingle

/-!
# Products of local observations
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}

def Apart (pool : I → Finset V) := ∀ i j, i ≠ j → Disjoint (pool i) (pool j)

def readout (keys : Finset I) (pool : I → Finset V) (emit : I → Finset V → Finset J)
    (X : Finset V) := keys.biUnion (fun i => emit i (X ∩ pool i))

omit [DecidableEq I] in
theorem fresh (h : Apart pool) (ho : o ∉ keys) :
    Disjoint (pool o) (keys.biUnion pool) := by
  exact (disjoint_biUnion_right ..).mpr fun i hi => h _ _ (by rintro rfl;contradiction)

theorem join (h : Apart pool) (ho : o ∉ keys)
    (hx : X ⊆ pool o) (hy : Y ⊆ keys.biUnion pool)
    (emit : I → Finset V → Finset J) :
    readout (insert o keys) pool emit (X ∪ Y) =
      emit o X ∪ readout keys pool emit Y := by
  have hh := fresh h ho
  have he : Y ∩ pool o = ∅ := disjoint_iff_inter_eq_empty.mp (hh.symm.mono_left hy)
  rw [readout,biUnion_insert,union_inter_distrib_right,he,union_empty,inter_eq_left.mpr hx]
  congr 1
  apply biUnion_congr rfl
  intro i hi
  have hd := hh.mono hx (subset_biUnion_of_mem pool hi)
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union]

omit [DecidableEq J] [DecidableEq V] in
theorem flip (W : Finset V) (labels : Finset J) (cost : J → ℝ) (p T : ℝ)
    (f : Finset V → Finset J → ℝ) :
    law W p (fun Y => mean labels cost T (f Y)) =
      mean labels cost T (fun Z => law W p (fun Y => f Y Z)) := by
  simp only [mean,law,op,div_eq_mul_inv,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Flagship.Containers.Routing.Profile
