import ForceLaw
import StarThinning
import ExpandMaps

/-!
# The mass of a new forbidden set at two intensities
-/
namespace Flagship.Containers.Routing.DualTime
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem deletion (hx : X ⊆ W) (H : Graph V) (t : ℝ) :
    law W t (okay H) - law W t (okay (insert X H)) =
      chance t ^ X.card * Sprinkle.Z H W t X := by
  have he := pin_legal hx H t ∅
  simp only [empty_union] at he
  rw [←he,show law W t (okay H) - law W t (okay (insert X H)) =
    1*law W t (okay H) + (-1)*law W t (okay (insert X H)) by ring,←law_pair]
  refine law_congr (fun Y _ => ?_) t
  have hl : Legal (insert X H) Y ↔ ¬ X ⊆ Y ∧ Legal H Y := by
    constructor
    · exact fun h => ⟨h X (mem_insert_self ..),fun E he => h E (mem_insert_of_mem he)⟩
    · rintro ⟨h,h'⟩ E he
      rcases mem_insert.mp he with rfl|he
      · exact h
      · exact h' E he
  by_cases h : X ⊆ Y <;> simp [okay,hl,h]
  split <;> norm_num

theorem pressure (ha : 0 ≤ a) (hb : 0 ≤ b) (H : Graph V) (W X : Finset V) :
    Sprinkle.Z H W (a+b) X ≤
    Real.exp ((blocked H W X).card * -b) * Sprinkle.Z H W a X := by
  rw [Sprinkle.Z,←law_union,Sprinkle.Z,←law_scale]
  refine law_mono ha fun Y _ => ?_
  rw [←absent_law (show blocked H W X ⊆ W from filter_subset _ _),mul_comm,←law_scale]
  refine law_mono hb fun U _ => ?_
  by_cases h : Legal H (X ∪ (Y ∪ U))
  · have hx := h.mono (union_subset_union_right (subset_union_left (s₂:=U)))
    have hu : Disjoint (blocked H W X) U := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      exact (mem_filter.mp hv).2 (h.mono
        (insert_subset (mem_union_right _ (mem_union_right _ hv')) subset_union_left))
    simp [okay,absent,h,hu,hx]
  · simp only [okay,if_neg h,absent];split <;> split <;> norm_num

end
end Flagship.Containers.Routing.DualTime
