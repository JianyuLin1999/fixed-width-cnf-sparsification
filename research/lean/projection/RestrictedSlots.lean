import PruningCost

/-!
# Applying the weighted star argument on a subset of coordinates
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
variable {L : Type} [Fintype I] [DecidableEq I] [DecidableEq L] {s G : Finset I} {u v : I → L}
    {A : Finset (I → L)} {T : Finset L}

omit [Fintype I] [DecidableEq L] in
theorem shatter_sub {B : Finset (I → L)} (h : Shatters B T d s u) (hh : B ⊆ A) :
    Shatters A T d s u := by
  intro J hJ hc a ha
  obtain ⟨w,hw,hf⟩ := h J hJ hc a ha
  exact ⟨w,hh hw,hf⟩

omit [Fintype I] [DecidableEq L] in
theorem shatter_value (h : Shatters A T d s u) (hd : 0 < d)
    {i : I} (hi : i ∈ s) {z : L} (hz : z ∈ T) : ∃ w ∈ A, w i = z := by
  have hs := singleton_subset_iff.mpr hi
  obtain ⟨w,hw,hf⟩ := h {i} hs (by simpa) (fun _ => z) (fun _ => hz)
  exact ⟨w,hw,congrFun ((fits_child hs u w _).mp hf).2 ⟨i,mem_singleton_self i⟩⟩

omit [Fintype I] [DecidableEq L] in
theorem shatter_witness (h : Shatters A T d s u) : ∃ w ∈ A, Fits s u w := by
  let J := (∅ : Finset I)
  have hj : J ⊆ s := empty_subset _
  obtain ⟨w,hw,hf⟩ := h J hj (by simp [J]) (fun i => u i)
    (fun i => (notMem_empty _ i.property).elim)
  exact ⟨w,hw,((fits_child hj u w _).mp hf).1⟩

def sectionOf (A : Finset (I → L)) (G : Finset I) (v : I → L) :=
  A.filter (Fits G v)

omit [Fintype I] [DecidableEq L] in
theorem shatter_inside (hd : 0 < d) (ht : ∃ a ∈ T, ∃ b ∈ T, a ≠ b)
    (h : Shatters (sectionOf A G v) T d s u) : s ⊆ G := by
  obtain ⟨a,ha,b,hb,hne⟩ := ht
  intro i hi
  by_contra hx
  obtain ⟨x,hx₁,hx₂⟩ := shatter_value h hd hi ha
  obtain ⟨y,hy₁,hy₂⟩ := shatter_value h hd hi hb
  exact hne (hx₂.symm.trans (((mem_filter.mp hx₁).2 i hx).trans
    (((mem_filter.mp hy₁).2 i hx).symm.trans hy₂)))

omit [DecidableEq I] [DecidableEq L] in
theorem section_mass (p : L → ℝ) (A : Finset (I → L)) (G : Finset I) (v : I → L) :
    Flagship.Projected.Slots.mass p (sectionOf A G v) G v =
    Flagship.Projected.Slots.mass p A G v := by
  unfold Flagship.Projected.Slots.mass sectionOf
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

end
end Robust.Explicit
