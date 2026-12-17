import Chernoff
import RegionDecode

/-!
# Simultaneous balance on all regions

The number of bits needed to describe a union of a fixed number of
proper-face tests is negligible compared to the number of edge bits.
-/
namespace Typical.Signal
open Filter
open scoped Topology
noncomputable section
variable {k : ℕ}

theorem WHP.of_exponential {P : ∀ n, Graph n k → Prop} {f : ℕ → ℝ}
    (ht : Tendsto f atTop atTop)
    (h : ∀ᶠ n in atTop, prob (fails (P n)) ≤ Real.exp (-(f n))) : WHP k P := by
  have he := (Real.tendsto_exp_atTop.comp ht).inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => prob_nonneg _
  filter_upwards [h] with n hn
  rwa [Real.exp_neg] at hn

/-- A coarse but uniform power comparison. -/
theorem power_choose {n k : ℕ} (hn : 2*k ≤ n) :
    (n:ℝ)^k ≤ (2:ℝ)^k * (k.factorial:ℝ) * n.choose k := by
  have ha : n ≤ 2*(n+1-k) := by omega
  have h := Nat.pow_le_pow_left ha k
  rw [mul_pow] at h
  have hb := Nat.pow_sub_le_descFactorial n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hb
  have hh := h.trans (Nat.mul_le_mul_left _ hb)
  rw [← mul_assoc] at hh
  exact_mod_cast hh

theorem lower_power (hk : 0 < k) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, b * (n:ℝ)^(k-1) ≤ c * n.choose k := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop (2*k),
    h.eventually_ge_atTop (b * ((2:ℝ)^k*k.factorial))] with n hn hb
  let a := (2:ℝ)^k * k.factorial
  have hp : 0 < a := by unfold a; positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = b*a*(n:ℝ)^(k-1) := by ring
    _ ≤ c*n*(n:ℝ)^(k-1) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = c*(n:ℝ)^k := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ c*(a*n.choose k) := mul_le_mul_of_nonneg_left (power_choose hn) hc.le
    _ = _ := by ring

end
end Typical.Signal

namespace Typical.Face
open Filter Finset Signal
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {θ : ℝ}

theorem few_bits (hk : 0 < k) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((regions n k m).card:ℝ) ≤ Real.exp (c * n.choose k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [lower_power hk (((k:ℝ)+1)*m*Real.log 2) hc,eventually_ge_atTop 1]
    with n hb hn
  have hf := faces_card k hn
  have hf' : (faces n k).card+1 ≤ (k+1)*n^(k-1) := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add hf (Nat.one_le_pow _ _ hn)
  have hu : (((faces n k).card+1)*m:ℝ) * Real.log 2 ≤ c*n.choose k := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show ((faces n k).card:ℝ)+1 ≤ ((k:ℝ)+1)*n^(k-1)
        by exact_mod_cast hf') (Nat.cast_nonneg m)) hl.le) ?_
    linarith
  have h := Real.exp_le_exp.mpr hu
  rw [show (((faces n k).card+1)*m:ℝ) = ((((faces n k).card+1)*m:ℕ):ℝ) by push_cast; rfl,
    Real.exp_nat_mul,Real.exp_log (by norm_num)] at h
  exact le_trans (by exact_mod_cast regions_card n k m) h

theorem one_region {n : ℕ} (R : Graph n k) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (htθ : t ≤ θ) :
    prob (univ.filter fun H : Graph n k => ¬ ((H ∩ R).card:ℝ) ≤
      (R.card:ℝ)/2 + θ*n.choose k) ≤ Real.exp (-(t^2 * n.choose k)/2) := by
  have hs := Trials.singletons R ht ht' htθ
  simp only [edge_count] at hs
  exact hs

theorem prob_tests {n : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (htθ : t ≤ θ) (m : ℕ) :
    prob (fails (fun H : Graph n k => Balanced H m θ)) ≤
    ((regions n k m).card:ℝ) * Real.exp (-(t^2*n.choose k)/2) := by
  let B := fun R : Graph n k =>
    univ.filter fun H : Graph n k => ¬ ((H ∩ R).card:ℝ) ≤ (R.card:ℝ)/2 + θ*n.choose k
  have hs : fails (fun H : Graph n k => Balanced H m θ) ⊆ (regions n k m).biUnion B := by
    intro H hH
    have h : ¬ ∀ R ∈ regions n k m, ((H ∩ R).card:ℝ) ≤ (R.card:ℝ)/2 + θ*n.choose k :=
      (mem_filter.mp hH).2
    obtain ⟨R,hr⟩ := not_forall.mp h
    obtain ⟨hR,hb⟩ := Classical.not_imp.mp hr
    exact mem_biUnion.mpr ⟨R,hR,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  refine (prob_mono hs).trans ((Trials.prob_biUnion _ B).trans ?_)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun R _ => one_region R ht ht' htθ)

theorem balanced (hk : 0 < k) (m : ℕ) (hθ : 0 < θ) :
    WHP k fun _ H => Balanced H m θ := by
  let t := min θ 1
  have ht : 0 < t := lt_min hθ one_pos
  have hc : 0 < t^2/4 := by positivity
  refine WHP.of_exponential ((choose_tendsto hk).const_mul_atTop hc) ?_
  filter_upwards [few_bits hk m hc] with n hh
  refine (prob_tests ht (min_le_right _ _) (min_le_left _ _) m).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only

end
end Typical.Face
