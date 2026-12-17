import RobustCharge

/-!
# Distance and the remaining cover price after a successful round
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

def Heavy (q x : ℝ) (H : Graph V) : Prop :=
  ∀ G, Covers G H → x ≤ bill q G

omit [DecidableEq V] in
theorem Heavy.has (hh : Heavy q x H) (hx : 0 < x) : H.Nonempty := by
  by_contra! h
  rw [h] at hh
  have h' := hh ∅ (by simp [Covers])
  rw [bill_none] at h'
  exact hx.not_ge h'

theorem reach (hx : Legal H X) (hg : Covers G (small H r X)) :
    Covers (big H r X ∪ G) H := by
  have hl : ∀ D ∈ live H X, ∃ E ∈ H, D ⊆ E := by
    intro D hd
    obtain ⟨E,he,rfl⟩ := (lives hd).1
    exact ⟨E,he,sdiff_subset⟩
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨E,he,rfl⟩,sdiff_nonempty.mpr (hx E he)⟩)
    rcases le_or_gt F.card (r/2) with hu|hu
    · obtain ⟨D,hd,hD⟩ := hg.1 F (mem_filter.mpr ⟨hf,hu⟩)
      exact ⟨D,mem_union_right _ hd,(hD.trans hs).trans sdiff_subset⟩
    · exact ⟨F,mem_union_left _ (mem_filter.mpr ⟨hf,hu⟩),hs.trans sdiff_subset⟩
  · intro F hf
    rcases mem_union.mp hf with hu | hu
    · exact ⟨(lives (big_live hu)).2,hl F (big_live hu)⟩
    obtain ⟨hn,D,hd,hs⟩ := hg.2 F hu
    obtain ⟨E,he,he'⟩ := hl D (mem_filter.mp hd).1
    exact ⟨hn,E,he,hs.trans he'⟩

theorem shrink (hq : 0 ≤ q) (hx : Legal H X)
    (hh : Heavy q (x+y) H) (hb : bill q (big H r X) ≤ x) :
    Heavy q y (small H r X) := by
  intro G hg
  have hu : bill q (big H r X ∪ G) ≤ bill q (big H r X) + bill q G :=
    subadd (fun _ => hq) _ _
  linarith [hh _ (reach hx hg)]

theorem far_step (hxy : Far H h (X ∪ Y)) (r : ℕ) :
    Far (small H r X) h Y := by
  intro F hf
  obtain ⟨E,he,rfl⟩ := (lives (mem_filter.mp hf).1).1
  have hh := hxy E he
  rwa [Finset.sdiff_sdiff_left', ←Finset.sdiff_union_distrib]

theorem rank_step (hw : ∀ E ∈ H, E ⊆ W) (hs : r+1 = 2*s)
    (X : Finset V) (hf : F ∈ small H r X) : F ⊆ W ∧ F.card < s := by
  obtain ⟨hl,hu⟩ := mem_filter.mp hf
  obtain ⟨E,he,rfl⟩ := (lives hl).1
  exact ⟨sdiff_subset.trans (hw _ he),by omega⟩

end
end Flagship.Containers.Routing
