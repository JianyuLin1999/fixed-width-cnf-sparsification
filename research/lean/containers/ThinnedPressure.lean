import AlertsSample

/-!
# From simultaneous deletion counts to a comparison at two intensities
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

theorem seen_subset_sample (hj : Points W H J) (hy : Y ⊆ X) :
    seen W J Y ⊆ X := by
  intro v hv
  obtain ⟨hw,hl⟩ := mem_filter.mp hv
  by_contra h
  exact hl fun E he hu => h (hy (hu (hj.2 v hw E he).1))

theorem seen_restrict (hj : Points W H J) (hx : X ⊆ W) (hy : Y ⊆ X) :
    seen W J Y = seen X J Y := by
  have hs := seen_subset_sample hj hy
  exact Subset.antisymm (fun _ hv => mem_filter.mpr ⟨hs hv,(mem_filter.mp hv).2⟩)
    (fun _ hv => mem_filter.mpr ⟨hx (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)

theorem static_thinning (h : Static H W J b) (hb : 0 ≤ b)
    (hr : Based H W) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (ha : chance a = chance t * chance c) :
    charge W a J ≤ chance c * ((1+b*chance c)*law W t (edits H)) := by
  unfold charge
  rw [←law_thin ha,←law_scale,←law_scale]
  refine law_mono ht fun X hx => ?_
  have he : law X c (fun Y => ((seen W J Y).card:ℝ)) = charge X c J :=
    law_congr (fun Y hy => by rw [seen_restrict h.1 hx hy]) c
  rw [he,pressure_restricted h.1 hx]
  exact mul_le_mul_of_nonneg_left (static_pressure h hb hr hx hc) (chance_nn hc)

theorem pick_retention (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ c, 0 ≤ c ∧ chance c = p := by
  have hh : 0 < 1-p := by linarith
  exact ⟨-Real.log (1-p), neg_nonneg.mpr (Real.log_nonpos hh.le (by linarith)),
    by rw [chance,neg_neg,Real.exp_log hh]; ring⟩



end
end Flagship.Containers.Routing
