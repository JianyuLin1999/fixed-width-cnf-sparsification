import FutureEnds

/-!
# Which differences are left to pay after the rank drop
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

def remain (H G : Graph V) (X : Finset V) : Graph V :=
  (live H X).filter (Legal G)

theorem upgrade (hx : Legal H X) (hg : Covers A (rare H W X t c s)) :
    Covers (remain H (rare H W X t c s) X ∪ A) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hu⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨_,he,rfl⟩,sdiff_nonempty.mpr (hx _ he)⟩)
    by_cases hy : Legal (rare H W X t c s) F
    · exact ⟨F,mem_union_left _ (mem_filter.mpr ⟨hf,hy⟩),hu.trans sdiff_subset⟩
    obtain ⟨U,hU,hs⟩ : ∃ U ∈ rare H W X t c s, U ⊆ F := by simpa [Legal] using hy
    obtain ⟨T,ht,hh⟩ := hg.1 _ hU
    exact ⟨T,mem_union_right _ ht,hh.trans (hs.trans (hu.trans sdiff_subset))⟩
  · intro T hT
    rcases mem_union.mp hT with h|h
    · obtain ⟨⟨E,he,rfl⟩,hn⟩ := lives (mem_filter.mp h).1
      exact ⟨hn,_,he,sdiff_subset⟩
    obtain ⟨hn,S,hs,ht⟩ := hg.2 T h
    obtain ⟨E,he,hh⟩ := (mem_filter.mp hs).2.2.2.1
    exact ⟨hn,_,he,ht.trans hh⟩

theorem survives (hr : ranked H W k) (hf : F ∈ remain H (rare H W X t c s) X)
    (hu : U.Nonempty) (hU : U ⊆ F) (hs : U.card ≤ s) :
    c^U.card * Z H W t X ≤ Z H W t (X ∪ U) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hf
  have h := hU.trans (active_size hr hm).1
  obtain ⟨E,he,hh⟩ := (lives hm).1
  refine le_of_not_gt fun hy => hl U (mem_filter.mpr ⟨mem_powerset.mpr h,hu,hs,?_,hy⟩) hU
  exact ⟨_,he,hU.trans (hh.symm.subset.trans sdiff_subset)⟩

theorem large (ht : 0 ≤ t) (hc : 0 < c) (hr : ranked H W k) (hx : Legal H X)
    (hf : F ∈ remain H (rare H W X t c s) X) : s < F.card := by
  refine lt_of_not_ge fun hh => ?_
  have hm := (mem_filter.mp hf).1
  have he := survives hr hf (lives hm).2 Subset.rfl hh
  rw [Z_zero (hazard Subset.rfl hm)] at he
  exact (mul_pos (pow_pos hc _) (Z_pos ht hx _)).not_ge he

theorem split_size (hj : 4 ≤ j) (hk : 2 ≤ k) (hm : k-s = drops k j)
    (hh : s < n) (hn : n ≤ k) :
    0 < k-s ∧ k ≤ 2 * (n-(k-s)) ∧ n-(k-s) ≤ s := by
  have ha : 4 * (k/j) ≤ k := (Nat.mul_le_mul_right _ hj).trans (Nat.mul_div_le _ _)
  unfold drops at hm
  omega

end Sprinkle

end
end Flagship.Containers.Routing
