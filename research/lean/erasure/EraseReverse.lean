import EraseContract
import EraseJensen

/-!
# A reverse thinning bound from entropy contraction
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def retain (β : ℝ) := β * level (-1)

theorem retain_pos (hb : 0 < β) : 0 < retain β := mul_pos hb (level_pos _)

theorem retain_lt (hb : 0 < β) (hb' : β < 1) : retain β < 1 := by
  unfold retain
  exact mul_lt_one_of_nonneg_of_lt_one_left hb.le hb' (by linarith [level_le (show (-1:ℝ) ≤ 1 by norm_num)])

theorem retain_lower : (1:ℝ)/128 ≤ retain (1/8) := by
  have hs : exp 1 ^ 2 ≤ 8 := by nlinarith [exp_one_lt_d9,exp_pos 1]
  rw [retain,level,show (-1:ℝ)-1 = -(1+1) by norm_num,exp_neg,exp_add,←sq]
  have hl : (1:ℝ)/8 ≤ (exp 1 ^ 2)⁻¹ := by
    rw [←one_div (exp 1 ^ 2)]; exact one_div_le_one_div_of_le (by positivity) hs
  linarith

theorem lower_point (hh : Good W h) (hb : 0 < β) (hb' : β < 1) :
    h W ≤ point β 1 h W := by
  rw [point,one_mul,← log_le_iff_le_exp (hh.1 _ Subset.rfl)]
  apply avg_below hb.le hb'.le
  intro Y hy
  apply log_le_log (hh.1 _ Subset.rfl)
  exact avg_below (level_pos _).le (by linarith [level_le (le_refl (1:ℝ))])
    (fun Z hz => hh.2 _ _ (hz.trans hy) Subset.rfl)

theorem inv_point (hh : Good W h) (hb : 0 < β) (hb' : β < 1) :
    (avg W (retain β) h)⁻¹ ≤ point β (-1) h W := by
  have hs : level (-1) < 1 := by linarith [level_le (show (-1:ℝ) ≤ 1 by norm_num)]
  rw [point,neg_one_mul,exp_neg,retain,←avg_repeat]
  refine (inv_le_inv₀ (avg_pos hb hb' (fun Y hy => avg_pos (level_pos _) hs (hh.restrict hy).1)) (exp_pos _)).mpr ?_
  · have hu := exp_below_avg hb.le hb'.le W (fun Y => log (avg Y (level (-1)) h))
    rwa [avg_congr (W:=W) (f:=fun Y => exp (log (avg Y (level (-1)) h)))
      (g:=fun Y => avg Y (level (-1)) h) (fun Y hy =>
        exp_log (avg_pos (level_pos _) hs (hh.restrict hy).1)) β] at hu

theorem reverse_thinning (hf : Density W p f) (hb : 0 < β) (hb' : β < 1)
    (hc : Contract W p f β) (hh : Good W h) :
    ex W p f h * ex W p f (fun X => (avg X (retain β) h)⁻¹) ≤ 1 := by
  refine le_trans ?_ (endpoints hf hb hb' hc hh)
  exact mul_le_mul (hf.le (fun _ hx _ => lower_point (hh.restrict hx) hb hb'))
    (hf.le (fun _ hx _ => inv_point (hh.restrict hx) hb hb'))
    (hf.lower (fun _ hx _ => (inv_pos.mpr (avg_pos (retain_pos hb) (retain_lt hb hb')
      (hh.restrict hx).1)).le))
    (hf.positive (fun X _ _ => point_pos β 1 h X)).le

end
end Flagship.Containers.Routing.Erasure
