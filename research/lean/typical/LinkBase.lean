import LinkBudget

/-!
# Uniform extension bound for every bounded-size anchor
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i b t : ℕ} {H : Graph n 2} {X : Point n} {a γ x d : ℝ}

def Bounds (i : ℕ) (γ a d : ℝ) : Prop :=
  ∃ x : ℝ, 0 < x ∧ ∀ s : ℕ, WHP 2 fun n H =>
    ∀ X ∈ layer i H, ∀ R ∈ Face.regions n 2 s, (R.card:ℝ) ≤ d/4^i*n.choose 2 →
      ((family H X R (length γ i n) x).card:ℝ) ≤ fee i γ a n

theorem unanchored (i : ℕ) (γ : ℝ) (hg : 1 < γ) (hg' : γ < 2)
    (b : ℕ) :
    WHP 2 fun n H => Light i (length γ i n) b (varianceRate (scale 2 n)) H := by
  have hg₀ : 0 < γ := by linarith
  obtain ⟨β,hb,hb',hd⟩ := Escape.choose_prefix (by decide : 0 < 2) hg₀ (by
    simpa using hg')
  have ht := light_whp (le_refl 2) hg₀ hg'.le hd b (fun _ => i) (by
    filter_upwards [((scale_top (le_refl 2)).const_mul_atTop hb).eventually_ge_atTop (i:ℝ),
      (scale_top (le_refl 2)).eventually_ge_atTop 0] with n hi hr
    exact ⟨hi,Nat.le_floor (hi.trans (mul_le_mul_of_nonneg_right (hb'.trans hg).le hr))⟩)
  apply ht.mono
  filter_upwards with n H hH
  exact hH _ (anchor_le 2 2 γ n)

theorem moment_pay (i : ℕ) (ha : a < 0) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^i*2^b ≤
      varianceRate (scale 2 n)*price a (scale 2 n)^b := by
  have hv := neg_pos.mpr ha
  obtain ⟨b,hb⟩ := exists_nat_gt ((i:ℝ)*Real.log 2/(-a))
  have hb' := (div_lt_iff₀ hv).mp hb
  have hp : 0 < (b:ℝ) := (div_nonneg (mul_nonneg (Nat.cast_nonneg _) log2_pos.le)
    hv.le).trans_lt hb
  refine ⟨b,Nat.cast_pos.mp hp,?_⟩
  filter_upwards [margin (le_refl 2) (sub_pos.mpr hb') (2^b) 4,
    (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n he hr hn
  rw [varianceRate,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^i)).trans_eq
  rw [price,← Real.exp_nat_mul,show (n:ℝ)^i = Real.exp ((i:ℝ)*Real.log n) by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)],← Real.exp_add,← graph_log hn]
  congr 1
  ring

theorem count_one (hn : 0 < n) (hr : 1 ≤ scale 2 n) (hb : 0 < b)
    (he : (n:ℝ)^i*2^b ≤ varianceRate (scale 2 n)*price a (scale 2 n)^b)
    (hl : Light i t b (varianceRate (scale 2 n)) H)
    (hx : X ∈ layer i H) :
    ((grows H X t).card:ℝ) ≤ price a (scale 2 n) * ideal n 2 i t := by
  have hv := variance_pos (show 0 < scale 2 n by linarith)
  have ht := variance_low hr
  have hq := ideal_pos hn 2 i t
  have ha := ideal_pos hn 2 0 i
  have hu : ideal n 2 0 i ≤ (n:ℝ)^i := by
    rw [ideal,volume_root (by decide : 0 < 2)]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hw : ((grows H X t).card:ℝ)^b ≤ powerSum H i t b :=
    single_le_sum (f:=fun Y => ((grows H Y t).card:ℝ)^b) (fun _ _ => by positivity) hx
  have hm := (mul_le_mul_of_nonneg_left hw hv.le).trans hl
  have hp := price_pos a (scale 2 n)
  by_contra! h'
  apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h' (mul_pos hp hq).le hb.ne') hv).not_ge
  apply hm.trans
  apply (mul_le_mul hu (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (show 1+varianceRate (scale 2 n) ≤ 2 by linarith) hq.le) b)
    (by positivity) (by positivity)).trans
  rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem base (i : ℕ) (hg : 1 < γ) (hg' : γ < 2) (ha : a < 0) (d : ℝ) :
    Bounds i γ a d := by
  obtain ⟨b,hb,h⟩ := moment_pay i ha
  refine ⟨1,one_pos,?_⟩
  intro s
  apply (unanchored i γ hg hg' b).mono
  filter_upwards [h,(scale_top (le_refl 2)).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n hs hr hn H hl X hx R _ _
  exact le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (count_one hn hr hb hs hl hx)

end
end Typical.Links
