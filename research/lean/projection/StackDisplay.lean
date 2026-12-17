import StackBlocks

/-!
# Displaying all live slots and counting possible visibility patterns
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


omit [DecidableEq I] in
@[simp] theorem readout_mem {x : Sample I k d g w l} {i : I} {v : Var k d g w l}
    {a : Pattern I k w} :
    (i,v) ∈ readout x a ↔ v ∈ output (x i) (unfoldAt a i) := by simp [readout]

theorem stack_display {x : Sample I k d g w l} (hx : x ∈ world I k d g w l) :
    Display (marked x) (present x) (slots x) (wire x) (readout x) := by
  have h := fun i => display_local (coordinate hx i)
  constructor
  · rintro a ⟨i,v⟩ hv
    simp only [marked,mem_inter,tagged_mem,readout_mem] at hv
    simp only [present,tagged_mem]
    apply (h i).on_points (unfoldAt a i)
    simpa only [mem_inter]
  · rintro ⟨i,j⟩ hij _ hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    simp only [marked,tagged_mem]
    exact (h i).marked j (slots_mem.mp hij) hb
  · rintro ⟨i,j⟩ hij
    obtain ⟨q,hq,he⟩ := (h i).letters j (slots_mem.mp hij)
    refine ⟨fun t => (i,q t),?_,fun a t => ?_⟩
    · simp only [wire,← hq]
      ext; simp only [mem_image]; grind
    rw [readout_mem,he]
    rfl
  rintro a b ⟨i,v⟩ hv hn
  obtain ⟨j,hj,hu,hne⟩ := (h i).changes (unfoldAt a i) (unfoldAt b i) v
    (readout_mem.mp hv) (fun hh => hn (readout_mem.mpr hh))
  exact ⟨(i,j),slots_mem.mpr hj,mem_image.mpr ⟨_,hu,rfl⟩,hne⟩

def palettes (I : Type) [Fintype I] [DecidableEq I] (k d g w l : ℕ) :=
  (univ : Finset (Finset I)).image fun s =>
    tagged (fun i : I => if i ∈ s then points k d g w l else ∅)

theorem palette_size : (palettes I k d g w l).card ≤ 2^Fintype.card I := by
  exact card_image_le.trans (by simp)

theorem palette_ok (x : Sample I k d g w l) : marked x ∈ palettes I k d g w l := by
  refine mem_image.mpr ⟨univ.filter (fun i => (x i).isLeft),mem_univ _,?_⟩
  unfold marked
  congr 1
  funext i
  cases h : x i <;> simp [h,visible]

end
end Robust.Explicit
