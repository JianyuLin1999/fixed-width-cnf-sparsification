import ScaledDistance

/-!
# Keeping the coefficient in the avoidance comparison
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem fourth_chance (hk : 4 ≤ k) : 8/9 ≤ chance (k:ℝ) := by
  have hn : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have he : 9 ≤ Real.exp k := by
    refine (le_trans ?_ (Real.exp_le_exp.mpr hn))
    rw [show (4:ℝ) = 2+2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  rw [chance,Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos k) (by norm_num : (0:ℝ)<9)).mpr he
  linarith

theorem rate_twenty (hk : 4 ≤ k) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u ≤ 20 * (chance k * chance (u/16)) := by
  have ha : 0 ≤ u/16 := by positivity
  have hh := (div_le_iff₀ (by positivity : 0 < u/16+1)).mp (chance_lower ha)
  have hn := chance_nn ha
  have hl : u ≤ 17 * chance (u/16) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (fourth_chance hk) hn]

theorem loss_nonnegative (ha : 0 ≤ a) (hb : Based H W) : 0 ≤ loss (odds a) H W := by
  simpa using scaled_loss ha (le_refl (0:ℝ)) hb

theorem comparison (hk : 4 ≤ k) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hq : 0 ≤ q) (hb : Based H W)
    (hp : chance k * chance (u/16) * bill q G ≤ q * (b * law W (u/16) (edits H)))
    (hb' : 0 ≤ b) :
    u * bill q G ≤ (4/3*b)*q*loss (odds u) H W := by
  have hl := scaled_loss (show 0 ≤ u/16 by positivity) (by norm_num : (0:ℝ) ≤ 15) hb
  rw [show ((15:ℝ)+1)*(u/16) = u by ring] at hl
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_twenty hk hu hu') (bill_pos hq G)
    _ = 20 * (chance k * chance (u/16) * bill q G) := by ring
    _ ≤ 20 * (q * (b*law W (u/16) (edits H))) := by gcongr
    _ = (4/3*b)*q*(15*law W (u/16) (edits H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)



end
end Flagship.Containers.Routing
