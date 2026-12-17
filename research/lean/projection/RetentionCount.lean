import RetentionAverage

/-!
# Transfer to the number of physical assignments using only relevant supports
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


theorem relevant_count (hk : 2 ≤ k) (hg : 1 ≤ g)
    {a q : ℝ} (ha : 1 ≤ a) (ha' : a ≤ g*floorMass k)
    {S W : Finset (Finset (I × Var k d g w l))} (hw : Controlled S W)
    (hs : ∀ B ∈ palettes I k d g w l,
      Certificate (world I k d g w l) measure present slots wire q (k+1) r
        (footprint B (relevant k (layer I (solutions k d g w l)) S))) :
    let Z := layer I (solutions k d g w l)
    ((W ∩ Z).card:ℝ) ≤
      ((2:ℝ)^Fintype.card I * Real.exp (-(r:ℝ)/2) + Real.exp (-(loss k (k+1)))^r) * Z.card +
      ((W \ Z).card:ℝ) / a^r := by
  dsimp only
  have h := relevant_average hk hg (by omega : 0 < k+1) ha ha' measure_nn palette_ok (fun _ => stack_display)
    (fun _ => stack_failure) hw (fun _ hx => free_short (stack_separate hx)
      (fun _ hi => mem_forbidden.mp (wire_forbidden hi))) hs
  have h₀ : 0 < k := by omega
  rw [legal_count h₀ hg,total_count h₀ hg,readout_count h₀ hg] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) _) (by positivity))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (by
      intro z hz; simp only [mem_inter,mem_sdiff] at hz ⊢; exact hz.1))) (by positivity)))
  exact_mod_cast palette_size

end
end Robust.Explicit
