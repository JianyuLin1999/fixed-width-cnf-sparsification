import RankCover

/-!
# The extra masks cost a sublinear number of pieces
-/
namespace Typical.Ranks
open Finset Extensions Signal Induced Blocks Packing Filter Links Face Trials Tables FirstWindow Profile
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {a c x y d ε h b ρ : ℝ} {M : ℕ → ℕ}

theorem permit_bits (he : 0 < ε) (hc : c < d+ε/2) (hc₀ : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ((dict n 2 (permit c n)).card:ℝ) ≤ (2:ℝ)^((d+ε)*n.choose 2) := by
  apply bits (le_refl 2) _ he
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr hc)
    ).eventually_ge_atTop (d+ε/2)] with n hn
  have hi : (permit c n:ℝ) ≤ c*(n:ℝ)^2/2 := Nat.floor_le (by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n),
    congrArg (fun z => (d+ε/2)*z) (twice_choose n)]

theorem permit_masks (n : ℕ) (hy : 0 ≤ y) (hc : y^2 ≤ c) :
    (maskSize y n).choose 2 ≤ permit c n := by
  apply Nat.le_floor
  have h : (maskSize y n:ℝ) ≤ y*n := Nat.floor_le (by positivity)
  linarith only [twice_choose (maskSize y n),Nat.cast_nonneg (α:=ℝ) (maskSize y n),
    pow_le_pow_left₀ (Nat.cast_nonneg _) h 2,mul_le_mul_of_nonneg_right hc (sq_nonneg (n:ℝ))]

theorem masks_small (ha : 0 < a) (ha' : a < Real.log 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2+(copies a n:ℝ) ≤ ε*n := by
  filter_upwards [margin (le_refl 2) (sub_pos.mpr ha') (4/ε) 0,
    (scale_top (le_refl 2)).eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)] with n hm hr hn
  rw [pow_zero,mul_one,div_le_iff₀ he] at hm
  have he' := Real.one_le_exp (mul_nonneg ha.le hr)
  have hp := mul_le_mul_of_nonneg_right hm (Real.exp_pos (a*scale 2 n)).le
  rw [mul_right_comm _ ε,← Real.exp_add,show (Real.log 2-a)*scale 2 n+a*scale 2 n =
    Real.log 2 * scale 2 n by ring,graph_log hn,Real.exp_log (by positivity)] at hp
  linarith only [copies_le hr ha,hp,he']

theorem enough (ha : 0 < a) (ha' : a < Real.log 2)
    (hx : 0 < x) (hx' : x ≤ 1) (h : demand b x < ρ)
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    ∀ᶠ n : ℕ in atTop,
      slots n (maskSize x n) (maskSize (last b x) n) + copies a n ≤ M n := by
  obtain ⟨t,ht,ht'⟩ := exists_between h
  filter_upwards [masks_small ha ha' (sub_pos.mpr ht),hr.eventually_const_lt ht',
    eventually_gt_atTop (0:ℕ)] with n he hM hn
  have hl := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hM
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add]
  unfold demand at he
  linarith only [slot_bound hx.le (last_ge b hx.le hx') (last_le _ _) n,he,hl]

theorem masks (hb : 1 ≤ b) (hx : 0 < x) (hx' : x ≤ 1) (hh : 0 < h) :
    ∃ a γ y : ℝ, 0 < a ∧ a < Real.log 2 ∧ b < γ ∧ 0 < y ∧
      y^2 ≤ cap b*x^2+4*h ∧
      ∀ᶠ n in atTop, Designed (maskSize x n) (cutoff 2 γ n) (maskSize y n) (copies a n) := by
  have hb₀ : 0 < b := by linarith
  obtain ⟨a,β,v,w,ha,hβ,hv,hw,hw',hc,hbit⟩ := Induced.slack 2
    (div_pos log2_pos hb₀) (show 0 < 8*h by positivity)
  have ha₀ : 0 < a := by
    have hneg := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hβ.le)
      (Real.log_nonpos hv.le (hw.trans hw').le)
    linarith
  have hg : b < β*b := lt_mul_of_one_lt_left hb₀ hβ
  refine ⟨a*b,β*b,x*w,mul_pos ha₀ hb₀,(lt_div_iff₀ hb₀).mp ha,hg,mul_pos hx (hv.trans hw),?_,
    design_power hx hv hw hw' (hb₀.trans hg) (by linarith only [mul_pos hc hb₀])⟩
  rw [Nat.cast_ofNat,show -2*(Real.log 2/b) = -(Real.log 2/b)*2 by ring,← coefficient_zero,
    ← cap_coefficient] at hbit
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hbit.le (sq_nonneg x),
    mul_le_mul_of_nonneg_left (pow_le_one₀ hx.le hx' (n:=2)) hh.le]

end
end Typical.Ranks
