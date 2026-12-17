import PriorityCost

/-!
# Obtaining suitable anchors simultaneously for all cliques
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}
open Ranks (initial)

theorem split_estimate (hy : 0 < y) (hy' : y ≤ 1)
    (he : e ≤ a) (hl : 1 ≤ a*n)
    (ha : |(((initial n (maskSize y n) ∩ nexts H X).card:ℝ) -
        Links.ratio m*(initial n (maskSize y n)).card)| ≤ 2*a*Links.ratio m*n)
    (hw : ((nexts H X).card:ℝ) ≤ (1+e)*(Links.ratio m*n)) :
    ((initial n (maskSize y n) ∩ nexts H X).card:ℝ) ≤
      (y+2*a)*Links.ratio m*n ∧
    ((nexts H X \ initial n (maskSize y n)).card:ℝ) ≤
      (1-y+4*a)*Links.ratio m*n := by
  have hu : (maskSize y n:ℝ) ≤ y*n := Nat.floor_le (by positivity)
  have hr : maskSize y n ≤ n :=
    Nat.cast_le.mp (hu.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hy'))
  have hv : y*n < (maskSize y n:ℝ)+1 := Nat.lt_floor_add_one _
  have hf := Links.ratio_pos m
  have hh := mul_le_mul_of_nonneg_right he (mul_nonneg hf.le (Nat.cast_nonneg n))
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  rw [initial_card hr] at ha₁ ha₂
  have hc : ((nexts H X \ initial n (maskSize y n)).card:ℝ) +
      ((initial n (maskSize y n) ∩ nexts H X).card:ℝ) = ((nexts H X).card:ℝ) := by
    rw [inter_comm,← Nat.cast_add,card_sdiff_add_card_inter]
  constructor
  · linarith only [ha₂,mul_le_mul_of_nonneg_left hu hf.le]
  linarith only [hc,ha₁,hw,hh,mul_lt_mul_of_pos_left hv hf,mul_le_mul_of_nonneg_left hl hf.le]

theorem fitted (hm : 1 ≤ m) (hy : 0 < y) (hy' : y ≤ 1)
    (hu : y*Links.ratio m < u)
    (hs : u*w+(1-y)*Links.ratio m < z) (hw : 0 < w)
    {j M : ℕ → ℕ}
    (hdes : ∀ᶠ n in atTop, Designed (maskSize u n) (j n) (maskSize (u*w) n) (M n)) :
    WHP 2 fun n H => SplitFit m (j n) (maskSize z n) (M n) H (initial n (maskSize y n)) := by
  have hp := Links.ratio_pos m
  have hu₀ := (mul_pos hy hp).trans hu
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min
    (div_pos (sub_pos.mpr hu) (show 0 < 2*Links.ratio m by positivity))
    (div_pos (sub_pos.mpr hs) (show 0 < 4*Links.ratio m by positivity)))
  obtain ⟨he,he'⟩ := lt_min_iff.mp ha'
  rw [lt_div_iff₀ (by positivity)] at he he'
  obtain ⟨e,he₀,he₁⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ)<1) (lt_min ha (show 0 < a^2/16 by positivity)))
  obtain ⟨he₂,he₃⟩ := lt_min_iff.mp he₁
  obtain ⟨he₄,he₅⟩ := lt_min_iff.mp he₃
  let K := m+2*exceptions m (Links.ratio m) a
  have h₀ := anchor_whp (lt_add_one (Links.ratio K))
  apply ((common_whp (m+m) he₀).and h₀).mono
  filter_upwards [hdes,((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n hd hn hn' H hH
  obtain ⟨B,hB,h⟩ := hH.1.sample he₀.le he₂.le hm le_rfl hn' ha
    (by linarith only [he₅]) he₄.le (initial n (maskSize y n))
  have hc : Extendible (m+B.card) H := fun X hx =>
    hH.2.1 X (hx.trans_le (Nat.add_le_add_left hB _))
  apply split_assemble hc hd
  intro X hx hb
  have hh := h X (mem_sets.mpr (mem_filter.mp hx).2) hb
  have hl := (hH.1 X ((mem_filter.mp hx).2.le.trans (Nat.le_add_right _ _))).2
  rw [(mem_filter.mp hx).2] at hl
  obtain ⟨h₁,h₂⟩ := split_estimate hy hy' he₄.le hn hh hl
  refine ⟨Nat.le_floor (h₁.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))),Nat.le_floor ?_⟩
  · linarith only [he]
  rw [Nat.cast_add]
  have hm₀ : (maskSize (u*w) n:ℝ) ≤ u*w*n := Nat.floor_le (by positivity)
  apply (add_le_add hm₀ h₂).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) (Nat.cast_nonneg n)

end
end Typical.Buckets
