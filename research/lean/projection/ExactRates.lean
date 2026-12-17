import EssentialCores

/-!
# Explicit rates uniform in the number of rows and the missing fraction
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


variable {β : ℝ} {t : ℕ}

def speed (k : ℕ) := min (1/4) (loss k (k+1))
def constant (k : ℕ) := speed k / (128*(k+1))
def recallFee (k t w : ℕ) (β : ℝ) := 2*Real.exp (-(constant k*β*t*w))
def precisionFee (k t w : ℕ) (β : ℝ) := Real.exp (-(constant k*β*t*w*w))

theorem speed_pos (hk : 0 < k) : 0 < speed k :=
  lt_min (by norm_num) (loss_pos hk (by omega))

theorem constant_pos (hk : 0 < k) : 0 < constant k :=
  div_pos (speed_pos hk) (by positivity)

theorem admissible_exists (k t : ℕ) (hb : 0 ≤ β) (hw : 512*(k+1) ≤ β*w) :
    ∃ r, Admissible k t w r β ∧ β*t*w ≤ 128*(k+1)*r := by
  let x := β*t*w/(64*(k+1))
  have hp : 0 < 64*((k:ℝ)+1) := by positivity
  have hn : 0 ≤ x := by unfold x; positivity
  have he : (8:ℝ)*t ≤ x := by
    unfold x
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) t)]
  have ht : 8*t ≤ ⌊x⌋₊ := (Nat.le_floor_iff hn).mpr (by exact_mod_cast he)
  have hx : (x:ℝ) ≤ 2*⌊x⌋₊ := by
    by_cases h : t = 0
    · simp [x,h]
    have ht' : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊)
    linarith only [ht',Nat.lt_floor_add_one x]
  refine ⟨⌊x⌋₊,⟨hb,by linarith [Nat.cast_nonneg (α:=ℝ) k],by omega,?_⟩,?_⟩
  · have hl := (le_div_iff₀ hp).mp (Nat.floor_le hn)
    linarith only [hl]
  linarith only [(div_le_iff₀ hp).mp hx]

theorem recallFee_le (hk : 0 < k) (ht : 4*t ≤ r)
    (hr : β*t*w ≤ 128*(k+1)*r) : penaltyRate k t r ≤ recallFee k t w β := by
  have hx : constant k*β*t*w ≤ speed k*r := by
    rw [constant]
    have hh := mul_le_mul_of_nonneg_left hr (speed_pos hk).le
    have hp : 0 < (128:ℝ)*(k+1) := by positivity
    field_simp
    linarith only [hh]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) (loss k (k+1))) (Nat.cast_nonneg (α:=ℝ) r)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1/4:ℝ) (loss k (k+1))) (Nat.cast_nonneg (α:=ℝ) r)
  have he : (4:ℝ)*t ≤ r := by exact_mod_cast ht
  unfold speed at hx
  rw [penaltyRate,recallFee,two_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le t) (Real.exp_pos _).le).trans ?_) ?_
  · rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    linarith only [hx,h₁,he]
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [hx,h₂]

end
end Robust.Explicit
