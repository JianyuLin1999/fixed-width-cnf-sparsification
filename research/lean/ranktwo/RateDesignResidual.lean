import RepairNormal

/-!
# The cost left after buying the singleton tests
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {V : Type*} [DecidableEq V] {H G : Graph V} {U : Finset V} {w : V → ℝ}

theorem remaining_pairs (hr : ranked H U 2) (hg : Hits G H) :
    induced H (U \ sites G U) ⊆ G \ singles (sites G U) := by
  intro E hE
  obtain ⟨he,hs⟩ := mem_filter.mp hE
  obtain ⟨F,hf,hfe⟩ := hg.1 E he
  have hn (v : V) (hv : v ∈ E) : ({v} : Finset V) ∉ G := by
    have h := mem_sdiff.mp (hs hv)
    exact fun hh => h.2 (mem_filter.mpr ⟨h.1,hh⟩)
  have hl : F.card ≠ 1 := by
    intro h
    obtain ⟨v,rfl⟩ := card_eq_one.mp h
    exact hn v (singleton_subset_iff.mp hfe) hf
  have hpos := card_pos.mpr (hg.2 F hf)
  have hcard := (hr E he).2.2
  have eq := eq_of_subset_of_card_le hfe (by omega)
  subst F
  refine mem_sdiff.mpr ⟨hf,?_⟩
  intro h
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact hn _ (mem_singleton_self _) hf

theorem lower_by_links (hr : ranked H U 2) (ho : Loopless H) (hw : ∀ v, 0 < w v)
    (hg : Hits G H) :
    vol w (sites G U) + links H w (U \ sites G U) (U \ sites G U)/2 ≤ Fragments.price w G := by
  let S := sites G U
  let B := U \ S
  have hi : Loopless (induced H B) := fun v h => ho v (mem_filter.mp h).1
  have hl : links H w B B = 2 * Fragments.price w (induced H B) := by
    rw [(induced_agrees H B).links_eq Subset.rfl Subset.rfl]
    exact cross_total (induced_rank hr B) hi w
  have hp : Fragments.price w (induced H B) ≤ Fragments.price w (G \ singles S) :=
    sum_le_sum_of_subset_of_nonneg (remaining_pairs hr hg)
      (fun _ _ _ => prod_nonneg fun v _ => (hw v).le)
  have he : Fragments.price w (G \ singles S) + Fragments.price w (singles S) =
      Fragments.price w G := sum_sdiff (sites_sub _ _)
  rw [sites_price] at he
  change (∑ v ∈ S, w v) + links H w B B/2 ≤ _
  linarith only [hl,hp,he]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
