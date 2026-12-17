import LinkLoad

/-!
# The deterministic volume of a graph link
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter
open scoped Classical Topology
noncomputable section
variable {n i j t : ℕ} {R : Graph n 2} {x d f C a γ : ℝ}

theorem choose_add (i t : ℕ) : (i+t).choose 2 - i.choose 2 = t.choose 2 + i*t := by
  have hl : ((i+t).choose 2:ℝ) = i.choose 2 + ((t.choose 2:ℝ) + (i:ℝ)*t) := by
    have ht := twice_choose (i+t)
    rw [Nat.cast_add] at ht
    linarith [twice_choose i,twice_choose t]
  have hs : (i+t).choose 2 = i.choose 2 + (t.choose 2 + i*t) := by exact_mod_cast hl
  omega

theorem link_pay (n i t : ℕ) (C : ℝ) :
    price (C+i*Real.log 2) t * ideal n 2 0 t = price C t * ideal n 2 i t := by
  have he : price (C+i*Real.log 2) t = price C t / 2^(i*t) := by
    rw [price,price,show (2:ℝ)^(i*t) = Real.exp ((↑(i*t:ℕ):ℝ)*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_sub,Nat.cast_mul]
    congr 1
    ring
  rw [he,ideal,ideal,volume_root (by decide : 0 < 2),Extensions.volume,choose_add,pow_add]
  have hp := fact_pos t
  field_simp

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem exp_shift (C : ℝ) (i : ℕ) :
    Real.exp (-(C+i*Real.log 2)*2) = Real.exp (-C*2)/4^i := by
  rw [show -(C+i*Real.log 2)*2 = -C*2-(i:ℝ)*(Real.log 2+Real.log 2) by ring,
    Real.exp_sub,Real.exp_nat_mul,Real.exp_add,Real.exp_log (by norm_num)]
  norm_num

def length (γ : ℝ) (i n : ℕ) := sizeAt 2 γ n-i

theorem length_add (hg : 1 < γ) (i p : ℕ) :
    ∀ᶠ n in atTop, i+p ≤ sizeAt 2 γ n := by
  filter_upwards [anchor_lower (le_refl 2) (by decide : 0 < 2) hg,
    (scale_top (le_refl 2)).eventually_ge_atTop (↑(i+p:ℕ))] with n h hn
  rw [one_mul] at h
  exact Nat.cast_le.mp (hn.trans h)

theorem length_bounds (hg : 1 < γ) (hg' : γ ≤ 2) (i : ℕ) :
    ∀ᶠ n in atTop, 6 ≤ length γ i n ∧ (length γ i n:ℝ) ≤ 2*scale 2 n := by
  filter_upwards [length_add hg i 6,sizes (le_refl 2) hg hg' zero_lt_one] with n hi hs
  exact ⟨by unfold length; omega,(Nat.cast_le.mpr (Nat.sub_le _ i)).trans hs.2.2.2⟩

theorem reduce_price (hg : 1 < γ) (hg' : γ ≤ 2)
    (hc : 0 < C) (ha : a < C*γ) (i : ℕ) (F : ℝ) :
    ∀ᶠ n in atTop, ((length γ i n:ℝ)+1)*Real.exp F * price C (length γ i n) ≤
      price a (scale 2 n)/8 := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hh := margin (le_refl 2) (sub_pos.mpr hb) (24*Real.exp (F+C*i)) 1
  have hb₀ : b/C < γ := (div_lt_iff₀ hc).mpr (by linarith)
  filter_upwards [hh,length_bounds hg hg' i,length_add hg i 0,
    anchor_lower (le_refl 2) (by decide : 0 < 2) hb₀,
    (scale_top (le_refl 2)).eventually_ge_atTop 1] with n he ht hq hl hr
  let t := length γ i n
  let r := scale 2 n
  have hv : b*r ≤ C*((t:ℝ)+i) := by
    have hti : t+i=sizeAt 2 γ n := Nat.sub_add_cancel hq
    rw [← Nat.cast_add,hti]
    rw [div_mul_eq_mul_div] at hl
    rw [mul_comm C]
    exact (div_le_iff₀ hc).mp hl
  have hm : (t:ℝ)+1 ≤ 3*r := by linarith only [hr,ht.2]
  rw [le_div_iff₀ (by norm_num),mul_right_comm _ _ (8:ℝ),mul_right_comm _ _ (8:ℝ)]
  rw [pow_one] at he
  have hu : Real.exp F * price C t ≤ Real.exp (F+C*i)*price b r := by
    rw [price,price,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hv]
  calc
    _ = ((t:ℝ)+1)*8*(Real.exp F*price C t) := by ring
    _ ≤ 3*r*8*(Real.exp (F+C*i)*price b r) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num)) hu
        (mul_pos (Real.exp_pos _) (Moments.price_pos _ _)).le (by have : 1 ≤ r := hr; positivity)
    _ = 24*Real.exp (F+C*i)*r*price b r := by ring
    _ ≤ Real.exp ((b-a)*r)*price b r := mul_le_mul_of_nonneg_right he (Moments.price_pos _ _).le
    _ = _ := by rw [price,price,← Real.exp_add]; congr 1; unfold r; ring

theorem link_load (hg : 1 < γ) (hg' : γ ≤ 2) (i : ℕ)
    (hc : 0 < C) (ha : a < C*γ) (hd : 0 < d) (hd' : d < Real.exp (-C*2)) :
    ∃ x : ℝ, 0 < x ∧ ∀ᶠ n in atTop, ∀ R : Graph n 2,
      (R.card:ℝ) ≤ d/4^i*n.choose 2 →
      load (localSets R (length γ i n) x) (edges n 2) ≤
        price a (scale 2 n)*ideal n 2 i (length γ i n)/8 := by
  let F := C+i*Real.log 2
  have hF : 0 ≤ F := add_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) log2_pos.le)
  have hdF : d/4^i < Real.exp (-F*2) := by
    unfold F
    rw [exp_shift]
    exact div_lt_div_of_pos_right hd' (by positivity)
  obtain ⟨f,x,hf,hx,_,he⟩ := choose_inside 2 (C:=F) (d:=d/4^i)
    (by simpa only [Nat.cast_ofNat] using hdF)
  refine ⟨x,hx,?_⟩
  filter_upwards [reduce_price hg hg' hc ha i F,length_bounds hg hg' i,
    eventually_gt_atTop (0:ℕ)] with n hu ht hn R hr
  have hh := load_all ht.1 hx.le hf.le (by positivity) hr hF (by simpa only [Nat.cast_ofNat] using he)
  apply hh.trans
  rw [mul_assoc _ (price F _),show F = C+i*Real.log 2 from rfl,link_pay,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hu (ideal_pos hn _ _ _).le).trans_eq (by ring)

end
end Typical.Links
