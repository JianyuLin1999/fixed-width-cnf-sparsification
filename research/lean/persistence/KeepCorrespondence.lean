import KeepFan

/-!
# Blocked insertions correspond to minimal repairs away from the core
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

theorem recover (hy : Legal H Y) (hf : fan H W Y R) :
    R ∈ repairs H (Y ∪ R) := by
  apply make_repair (not_core hy hf)
  · rwa [union_sdiff_cancel_right (avoid hy hf)]
  rw [union_sdiff_cancel_right (avoid hy hf)]
  exact fun _ hv => (mem_filter.mp (hf.1 hv)).2

theorem reverse (hw : Z ⊆ W) (hz : ¬Legal H Z) (hr : R ∈ repairs H Z) :
    Legal H (Z \ R) ∧ fan H W (Z \ R) R := by
  refine ⟨(repair_iff.mp hr).2.1,fun v hv => mem_filter.mpr ⟨?_,erased hr hv⟩,
    at_least_two hz hr⟩
  exact hw (mem_sdiff.mp ((repair_iff.mp hr).1 hv)).1

theorem repair_sub (hr : R ∈ repairs H Z) : R ⊆ Z :=
  (repair_iff.mp hr).1.trans sdiff_subset

theorem switch (H : Graph V) (W : Finset V) (R : Finset V) (z w : V → ℝ) :
    (∑ Y ∈ W.powerset, if Legal H Y ∧ fan H W Y R then
      product z Y * (product z R * charge w (pivots H Y R)) else 0) =
    ∑ Z ∈ W.powerset, if ¬Legal H Z ∧ R ∈ repairs H Z then
      product z Z * charge w (core H Z) else 0 := by
  rw [←sum_filter,←sum_filter]
  apply sum_bij' (fun Y _ => Y ∪ R) (fun Z _ => Z \ R)
  · intro Y hy
    obtain ⟨hy,h₀,hf⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hy)
      (inside hf)),illegal hf,recover h₀ hf⟩
  · intro Z hz
    obtain ⟨hz,h₀,hr⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hz)),
      reverse (mem_powerset.mp hz) h₀ hr⟩
  · intro Y hy
    obtain ⟨_,h₀,hf⟩ := mem_filter.mp hy
    exact union_sdiff_cancel_right (avoid h₀ hf)
  · intro Z hz
    exact sdiff_union_of_subset (repair_sub (mem_filter.mp hz).2.2)
  intro Y hy
  obtain ⟨_,h₀,hf⟩ := mem_filter.mp hy
  rw [pivot_set h₀ hf,product,product,product,prod_union (avoid h₀ hf),mul_assoc]

end
end Flagship.Containers.Routing.Persistence
