import OmitMapCore

/-!
# Counting optimal vertex covers from a single reference cover

The bijection sends D to C \ D. Its inverse exchanges an independent
subset of C for its external neighbors of the same total weight.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {W C D S : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}

theorem anchor_mass (H : Graph V) (w : V → ℝ) (W : Finset V) (hs : S ⊆ C) :
    mass w ((C \ S) ∪ anchorNbr H W C S) =
      mass w C - mass w S + mass w (anchorNbr H W C S) := by
  have hd : Disjoint (C \ S) (anchorNbr H W C S) :=
    disjoint_sdiff_self_right.mono sdiff_subset (anchorNbr_sub H W C S)
  unfold mass
  rw [sum_union hd,sum_sdiff_eq_sub hs]

theorem anchor_tight (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (ht : Costly H w T) (hc : Pure H W w T C) (hd : Pure H W w T D) :
    Legal H (C \ D) ∧ mass w (C \ D) = mass w (anchorNbr H W C (C \ D)) := by
  refine ⟨cover_legal hd.2.2 disjoint_sdiff_self_right,?_⟩
  have he := anchor_mass H w W (show C \ D ⊆ C from sdiff_subset)
  rw [anchor_restore hw hr hf ht hc hd] at he
  have h₁ : mass w C = T := hc.2.1
  have h₂ : mass w D = T := hd.2.1
  linarith only [he,h₁,h₂]

theorem anchor_pure (hr : ranked H W 2) (hf : Loopless H) (hc : Pure H W w T C)
    (hs : S ⊆ C) (hl : Legal H S) (he : mass w S = mass w (anchorNbr H W C S)) :
    Pure H W w T ((C \ S) ∪ anchorNbr H W C S) := by
  refine ⟨union_subset (sdiff_subset.trans hc.1) ((anchorNbr_sub _ _ _ _).trans sdiff_subset),
    ?_,anchor_cover hr hf hc.2.2 hl⟩
  change mass w _ = T
  rw [anchor_mass H w W hs,←he,sub_add_cancel]
  exact hc.2.1

theorem anchor_inverse (H : Graph V) (W : Finset V) (hs : S ⊆ C) :
    C \ ((C \ S) ∪ anchorNbr H W C S) = S := by
  ext u
  have h : u ∈ S → u ∈ C := fun h => hs h
  have hn : u ∈ anchorNbr H W C S → u ∉ C :=
    fun h => (mem_sdiff.mp (anchorNbr_sub _ _ _ _ h)).2
  simp only [mem_sdiff,mem_union]
  tauto

theorem anchor_card (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (ht : Costly H w T) (hc : Pure H W w T C) :
    (W.powerset.filter (Pure H W w T)).card =
      (C.powerset.filter fun S => Legal H S ∧ mass w S = mass w (anchorNbr H W C S)).card := by
  refine card_bij' (fun D _ => C \ D) (fun S _ => (C \ S) ∪ anchorNbr H W C S)
    ?_ ?_ ?_ ?_
  · intro D hd
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      anchor_tight hw hr hf ht hc (mem_filter.mp hd).2⟩
  · intro S hs
    obtain ⟨hs,hl,he⟩ := mem_filter.mp hs
    have hp := anchor_pure hr hf hc (mem_powerset.mp hs) hl he
    exact mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp⟩
  · exact fun D hd => anchor_restore hw hr hf ht hc (mem_filter.mp hd).2
  exact fun S hs => anchor_inverse H W (mem_powerset.mp (mem_filter.mp hs).1)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
