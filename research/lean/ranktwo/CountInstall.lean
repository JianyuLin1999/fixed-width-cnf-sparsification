import CountProject

/-!
# Installing a block with no links to the remaining vertices

After deleting B, the part X is isolated and so costs nothing to
remove. Trimming A \ X from the remaining layout costs at most its
mass. This is the only cost in addition to erasing the two margins
and installing the block X, Y.
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {U X Y A B : Finset V} {w : V → ℝ}

theorem rho_install_rest (hw : ∀ i, 0 < w i) (H : Graph V)
    (ha : A ⊆ U) (hd : Disjoint A B) (hl : X ⊆ A)
    (hx : ∀ i ∈ X, ∀ j ∈ U \ B, ({i,j} : Finset V) ∉ H) :
    rho H w (U \ (A ∪ B)) ≤ rho H w (U \ B) + (vol w A - vol w X) := by
  have hX : X ⊆ U \ B := subset_sdiff.mpr ⟨hl.trans ha,hd.mono_left hl⟩
  have hi := rho_unisolated hw H (show (U \ B) \ X ⊆ U \ B from sdiff_subset)
    (by rw [Finset.sdiff_sdiff_eq_self hX]; exact hx)
  have hs : U \ (A ∪ B) ⊆ (U \ B) \ X := by
    intro i hi
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,fun h => hn (mem_union_right _ h)⟩,
      fun h => hn (mem_union_left _ (hl h))⟩
  have he : ((U \ B) \ X) \ (U \ (A ∪ B)) ⊆ A \ X := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    tauto
  exact (rho_trim hw H hs).trans (add_le_add hi ((vol_mono hw he).trans
    (by linarith only [vol_sub hl w])))

theorem rho_install (hw : ∀ i, 0 < w i) (H : Graph V) (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint A B) (hl : X ⊆ A) (hr : Y ⊆ B)
    (hx : ∀ i ∈ X, ∀ j ∈ U \ B, ({i,j} : Finset V) ∉ H)
    (hy : ∀ i ∈ Y, ∀ j ∈ U \ A, ({i,j} : Finset V) ∉ H) :
    rho H w U ≤ rho H w (U \ B) + 2 * (vol w A - vol w X) +
      (vol w B - vol w Y) + offer H w X Y := by
  let R := U \ (A ∪ B)
  have hs : X ∪ Y ⊆ A ∪ B := union_subset_union hl hr
  have hu : A ∪ B ⊆ U := union_subset ha hb
  have hf : Free H (X ∪ Y) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · simpa using hx i h i (mem_sdiff.mpr ⟨ha (hl h),disjoint_left.mp hd (hl h)⟩)
    simpa using hy i h i (mem_sdiff.mpr ⟨hb (hr h),disjoint_left.mp hd.symm (hr h)⟩)
  have hz : links H w (X ∪ Y) R = 0 := by
    apply links_vanish
    intro i hi j hj
    rcases mem_union.mp hi with h|h
    · exact hx i h j (sdiff_subset_sdiff_right U subset_union_right hj)
    exact hy i h j (sdiff_subset_sdiff_right U subset_union_left hj)
  have hd' : Disjoint (X ∪ Y) R := disjoint_sdiff_self_right.mono_left hs
  have hj := rho_join hw H (show X ∪ Y ⊆ (X ∪ Y) ∪ R from subset_union_left)
  rw [union_sdiff_cancel_left hd',hz] at hj
  have he := rho_erase hw H (show (A ∪ B) \ (X ∪ Y) ⊆ U from sdiff_subset.trans hu)
  rw [sdiff_sdiff_eq_sdiff_union (hs.trans hu),union_comm (U \ (A ∪ B))] at he
  have hv := vol_sub hs w
  rw [vol_add (hd.mono hl hr),vol_add hd] at hv
  have hp := (Layout.block (w:=w) X Y (hd.mono hl hr) hf).bound hw
  have ht := rho_install_rest hw H ha hd hl hx
  unfold R at hj
  linarith only [he,hv,hj,hp,ht]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
