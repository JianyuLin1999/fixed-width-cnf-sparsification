import LinkRate

/-!
# Paying for exceptional vertices and for packing ordinary pair extensions
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter
open scoped Classical Topology
noncomputable section
variable {n i t : ℕ} {a b γ : ℝ}

theorem pay_one (n i t : ℕ) (ht : 1 ≤ t) :
    (n:ℝ)*ideal n 2 (i+1) (t-1) = (t:ℝ)*2^i*ideal n 2 i t := by
  have h := ideal_step (by decide : 0 < 2) n i (t-1)
  rw [Nat.sub_add_cancel ht,Nat.cast_sub ht,Nat.cast_one,sub_add_cancel,loss,
    show 2-1=1 by decide,Nat.choose_one_right] at h
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)] at h
  rw [← h]
  ring

theorem pay_two (n i t : ℕ) (ht : 2 ≤ t) :
    (n:ℝ)^2*ideal n 2 (i+2) (t-2) =
      (t:ℝ)*(↑(t-1:ℕ):ℝ)*(2^i*2^(i+1))*ideal n 2 i t := by
  have h := pay_one n (i+1) (t-1) (by omega)
  rw [Nat.sub_sub] at h
  rw [sq,mul_assoc,h,mul_left_comm,pay_one n i t (by omega)]
  ring

def fee (i : ℕ) (γ a : ℝ) (n : ℕ) :=
  price a (scale 2 n)*ideal n 2 i (length γ i n)

theorem fee_pos (i : ℕ) (γ a : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < fee i γ a n := mul_pos (Moments.price_pos _ _) (ideal_pos hn _ _ _)

theorem comparison (h : a-Real.log 2 < b) (B : ℝ) (p : ℕ) :
    ∀ᶠ n in atTop, B*scale 2 n^p*price b (scale 2 n) ≤ (n:ℝ)*price a (scale 2 n) := by
  have hh : Room 2 (a-b) := Or.inr (by linarith)
  filter_upwards [room_exp (le_refl 2) hh B p] with n hn
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (Moments.price_pos _ _).le)
  rw [mul_assoc _ (Real.exp _),price,price,← Real.exp_add,
    show (a-b)*scale 2 n + -(a*scale 2 n) = -(b*scale 2 n) by ring]

theorem exceptions_cost (i K : ℕ) (hg : 1 < γ) (hg' : γ ≤ 2)
    (h : a-Real.log 2 < b) :
    ∀ᶠ n in atTop, (K:ℝ)*fee (i+1) γ b n ≤ fee i γ a n/2 := by
  filter_upwards [comparison h (4*K*2^i) 1,length_bounds hg hg' i,
    eventually_gt_atTop (0:ℕ)] with n hc ht hn
  let t := length γ i n
  have he : length γ (i+1) n = t-1 := (Nat.sub_sub _ i 1).symm
  have hp := ideal_pos hn 2 i t
  have hb := Moments.price_pos b (scale 2 n)
  have hu := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*K*2^i*price b (scale 2 n) by positivity)
  rw [pow_one] at hc
  have hd : (2:ℝ)*K*2^i*price b (scale 2 n)*t ≤ (n:ℝ)*price a (scale 2 n) :=
    hu.trans (by linarith only [hc])
  rw [fee,he,fee,le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn)
  calc
    _ = (2:ℝ)*K*price b (scale 2 n)*(n*ideal n 2 (i+1) (t-1)) := by ring
    _ ≤ _ := by
      rw [pay_one n i t (by have : 6 ≤ t := ht.1; omega)]
      change _ ≤ (n:ℝ)*(price a (scale 2 n)*ideal n 2 i t)
      linarith only [mul_le_mul_of_nonneg_right hd hp.le]

theorem packing_cost (i s : ℕ) (hg : 1 < γ) (hg' : γ ≤ 2)
    (h : a-Real.log 2 < b) :
    ∀ᶠ n in atTop, (budget n 2 s:ℝ)*(length γ i n).choose 2*fee (i+2) γ b n ≤
      fee i γ a n/2/2 := by
  let B := ((2:ℝ)+1)*s+1
  let c : ℝ := 2^i*2^(i+1)
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < c := by unfold c; positivity
  filter_upwards [comparison h (64*B*c) 4,length_bounds hg hg' i,
    eventually_gt_atTop (0:ℕ)] with n hc ht hn
  let t := length γ i n
  have he : length γ (i+2) n = t-2 := (Nat.sub_sub _ i 2).symm
  have ht₁ : 2 ≤ t := by have : 6 ≤ t := ht.1; omega
  have hu : (budget n 2 s:ℝ) ≤ B*n := by
    simpa only [B,Nat.cast_ofNat,show 2-1=1 by decide,pow_one] using budget_le (le_refl 2) hn s
  have hv : (t.choose 2:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow t 2
  have hf : 0 < fee (i+2) γ b n := fee_pos _ _ _ hn
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hu hv (by positivity) (by positivity)) hf.le).trans
  have hp := ideal_pos hn 2 i t
  have hb := Moments.price_pos b (scale 2 n)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg t) ht.2 4
  have hsub : (↑(t-1:ℕ):ℝ) ≤ t := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hl : 4*B*c*price b (scale 2 n)*((t:ℝ)^3*↑(t-1:ℕ)) ≤ (n:ℝ)*price a (scale 2 n) := by
    have hx := mul_le_mul_of_nonneg_left hsub (show 0 ≤ (t:ℝ)^3 by positivity)
    rw [← pow_succ] at hx
    exact (mul_le_mul_of_nonneg_left (hx.trans hs) (by positivity)).trans (by linarith only [hc])
  rw [fee,he,fee,le_div_iff₀ (by norm_num),le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn)
  calc
    _ = (4:ℝ)*B*t^2*price b (scale 2 n)*((n:ℝ)^2*ideal n 2 (i+2) (t-2)) := by ring
    _ ≤ _ := by
      rw [pay_two n i t ht₁]
      change _ ≤ (n:ℝ)*(price a (scale 2 n)*ideal n 2 i t)
      unfold c at hl
      linarith only [mul_le_mul_of_nonneg_right hl hp.le]

end
end Typical.Links
