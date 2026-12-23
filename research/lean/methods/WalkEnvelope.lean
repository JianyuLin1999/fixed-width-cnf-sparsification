import WalkPenalty

/-!
# The finite bound throughout the logarithmic window
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates
variable {j : ℕ}

theorem space (hr : 0 < r) (hl : 8 ≤ log m)
    (hs : (log m)^5 ≤ m) (hg : gap m r ≤ (log m)^2) :
    ((log m)^2+2)^2 ≤ r := by
  have hv : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have he : log r ≤ (r:ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h := mul_le_mul hs hv (by norm_num) (Nat.cast_nonneg _)
  have ha : 4 ≤ (log m)^2 := by nlinarith
  unfold gap at hg
  nlinarith only [h,he,hg,ha,mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (log m)^4 by positivity),sq_nonneg ((log m)^2-4)]

theorem window (hm : 0 < m) (hr : 0 < r)
    (hl : 8 ≤ log m) (ht : log m/2 ≤ base (log m))
    (hs : (log m)^5 ≤ m) (hg : gap m r ≤ (log m)^2)
    (hd : expense m r ≤ d) (hd' : d ≤ penalty m r) :
    threshold m r ≤ cap (log m) d + remainder m := by
  have h₀ := tax_pos (load_pos (m:=m) hr (labels_bound hl).1)
  refine valid hm hl ht hs (space hr hl hs hg) (h₀.le.trans hd) (hd'.trans ?_) hd
  unfold penalty
  have hu := max_le hg (sq_nonneg (log m))
  nlinarith only [hl,hu,sq_nonneg (log m-8)]

theorem upper (hm : 0 < m) (hr : 0 < r)
    (hl : 8 ≤ log m) (ht : log m/2 ≤ base (log m))
    (hs : (log m)^5 ≤ m) (hg : gap m r ≤ (log m)^2) :
    threshold m r ≤ cap (log m) (penalty m r) + remainder m :=
  window hm hr hl ht hs hg (estimate hl hr) le_rfl

end Gates

end
end Flagship.Containers.Routing.Half.Walk
