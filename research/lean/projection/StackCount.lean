import StackWeights

/-!
# From product weights to counts on the physical Boolean cube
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


theorem legal_count (hk : 0 < k) (hg : 1 ≤ g) (W : Finset (Finset (I × Var k d g w l))) :
    ∑ x ∈ world I k d g w l, measure x * correct g (readout x) W =
      ((W ∩ layer I (solutions k d g w l)).card:ℝ) := by
  have h : W ∩ layer I (solutions k d g w l) ⊆ layer I (extended k d g w l) := by
    intro Z hz
    exact layer_mem.mpr fun i => solutions_sub (layer_mem.mp (mem_inter.mp hz).2 i)
  have h' := readout_count hk hg (W ∩ layer I (solutions k d g w l))
  rw [inter_eq_left.mpr h] at h'
  refine Eq.trans ?_ h'
  exact sum_congr rfl fun x hx => congrArg (measure x * ·) (correct_value hk hx W)

theorem correct_all (hk : 0 < k) (g : ℕ) [Fintype V] (F : Masks I k → Finset V) :
    correct g F univ = 1 := by
  refine Eq.trans ?_ (norm_slots (I:=I) (legal_total hk g))
  rw [correct,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : proper a <;> simp [wt_legal,h]

theorem total_count (hk : 0 < k) (hg : 1 ≤ g) :
    Robust.mass measure (world I k d g w l) =
      ((layer I (solutions k d g w l)).card:ℝ) := by
  have h := legal_count hk hg (univ : Finset (Finset (I × Var k d g w l)))
  simpa only [correct_all hk,mul_one,univ_inter,Robust.mass] using h

theorem certified_count (hk : 2 ≤ k) (hg : 1 ≤ g) {p : ℕ} (hp : 0 < p)
    {a q : ℝ} (ha : 1 ≤ a) (ha' : a ≤ g*floorMass k)
    {S W : Finset (Finset (I × Var k d g w l))} (hw : Controlled S W)
    (hs : ∀ B ∈ palettes I k d g w l,
      Certificate (world I k d g w l) measure present slots wire q p r (footprint B S)) :
    let Z := layer I (solutions k d g w l)
    ((W ∩ Z).card:ℝ) ≤
      ((2:ℝ)^Fintype.card I * Real.exp (-(r:ℝ)/2) + Real.exp (-(loss k p))^r) * Z.card +
      ((W \ Z).card:ℝ) / a^r := by
  dsimp only
  have h := certified_average hk hg hp ha ha' measure_nn palette_ok (fun _ => stack_display)
    (fun _ => stack_failure) hw hs
  have h₀ : 0 < k := by omega
  rw [legal_count h₀ hg,total_count h₀ hg,readout_count h₀ hg] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) _) (by positivity))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (by
      intro z hz; simp only [mem_inter,mem_sdiff] at hz ⊢; exact hz.1))) (by positivity)))
  exact_mod_cast palette_size

end
end Robust.Explicit
