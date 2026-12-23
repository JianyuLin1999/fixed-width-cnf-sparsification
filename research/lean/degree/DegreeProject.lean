import DegreeCount

/-!
# Sections on one coordinate, with tests indexed before projection
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

def safe (H : Graph V) (W X : Finset V) : ℝ :=
  if ∀ E ∈ H, ¬ E ∩ W ⊆ X then 1 else 0

theorem off (hv : v ∉ W) (hX : X ⊆ W) (H : Graph V) :
    safe H (insert v W) X = safe (H.filter fun E => v ∉ E) W X := by
  unfold safe
  congr 1
  ext
  constructor
  · intro h E he he'
    exact h E (mem_filter.mp he).1 (by rw [inter_insert_of_notMem (mem_filter.mp he).2];exact he')
  · intro h E he he'
    have hn : v ∉ E := fun hm => hv (hX (he' (mem_inter.mpr ⟨hm,mem_insert_self _ _⟩)))
    rw [inter_insert_of_notMem hn] at he'
    exact h E (mem_filter.mpr ⟨he,hn⟩) he'

theorem present (hv : v ∉ W) (X : Finset V) (H : Graph V) :
    safe H (insert v W) (insert v X) = safe H W X := by
  unfold safe
  congr 1
  ext
  constructor
  · intro h E he he'
    refine h E he fun z hz => ?_
    obtain ⟨hm,ht⟩ := mem_inter.mp hz
    exact mem_insert.mpr ((mem_insert.mp ht).imp_right
      fun hW => he' (mem_inter.mpr ⟨hm,hW⟩))
  · intro h E he he'
    refine h E he fun z hz => ?_
    obtain ⟨hm,ht⟩ := mem_inter.mp hz
    have hzv : z ≠ v := by rintro rfl;exact hv ht
    exact (mem_insert.mp (he' (mem_inter.mpr ⟨hm,mem_insert_of_mem ht⟩))).resolve_left hzv

theorem section_step (hv : v ∉ W) (a : ℝ) (H : Graph V) :
    law (insert v W) a (safe H (insert v W)) =
      (1-chance a) * law W a (safe (H.filter fun E => v ∉ E) W) +
      chance a * law W a (safe H W) := by
  rw [law_insert hv,law_congr (fun _ h => off hv h H),funext (fun X => present hv X H)]

theorem zero_section (hn : ¬ ∀ E ∈ H, (E ∩ W).Nonempty) (a : ℝ) :
    law W a (safe H W) = 0 := by
  push Not at hn
  obtain ⟨E,he,h⟩ := hn
  have hz : safe H W = fun _ => 0 := by
    funext X
    exact if_neg fun ht => ht E he (by simp [h])
  rw [hz,law_const]

end
end Flagship.Containers.Routing.Degree
