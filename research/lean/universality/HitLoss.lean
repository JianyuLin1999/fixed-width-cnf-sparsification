import HitKeep

/-!
# A simultaneous pointwise comparison over the whole suffix
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

variable {σ : Fin m ↪ Fin n} {i₀ : Fin m}

def gapAfter (Δ : ℕ) (B : Host n) (R : Finset (Host n)) (U : Finset (Fin n)) :=
  ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G ≤ 0 ∧ ¬available G (Δ+1) U

theorem gap_pointwise (hr : Run (pairs n) R) (he : univ.map σ = univ \ U) (B : Host n) (Δ : ℕ) :
    mark (gapAfter Δ B R U) + (intact Δ B R U).card ≤
      mark (ordinary Δ (subrun σ R)) + isolatedCount Δ (inside σ B) := by
  have ht : ((intact Δ B R U).card:ℝ) ≤ isolatedCount Δ (inside σ B) := by
    have h := card_le_card (intact_keep (B:=B) (Δ:=Δ) hr he)
    rw [oldUnhit,card_map] at h
    exact Nat.cast_le.mpr h
  by_cases hm : ordinary Δ (subrun σ R)
  · rw [mark_true hm]; exact add_le_add (mark_upper _) ht
  by_cases h : gapAfter Δ B R U
  · rw [mark_true h]
    obtain ⟨G,hg,hb,hc,ha⟩ := h
    have hu : 0 < isolatedCount Δ (inside σ G) := by
      refine lt_of_not_ge fun hh => hm ⟨inside σ G,mem_image_of_mem _ hg,hh,?_⟩
      exact mt (extend_inside he) ha
    have hx : intact Δ B R U ∪ oldUnhit Δ σ G ⊆ oldUnhit Δ σ B :=
      union_subset (intact_keep hr he) (map_subset_map.mpr (hit_more (inside_mono σ hb) Δ))
    have hl := card_le_card hx
    rw [card_union_of_disjoint (intact_gone hr he hg hc),oldUnhit,oldUnhit,card_map,card_map] at hl
    refine le_trans ?_ (le_add_of_nonneg_left (mark_nonneg _))
    unfold isolatedCount at *
    exact_mod_cast (show 1 + (intact Δ B R U).card ≤ (unhit Δ (inside σ B)).card by omega)
  rw [mark_false h,zero_add]
  exact ht.trans (le_add_of_nonneg_left (mark_nonneg _))

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
