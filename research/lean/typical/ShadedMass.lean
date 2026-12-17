import Inside

/-!
# The escaping small-clique tail costs exponentially in the number of edges
-/
namespace Typical.Escape
open Finset Blocks Face Extensions Signal
open scoped Classical
noncomputable section
variable {n k p : ℕ} {D R H Q : Graph n k} {u z θ : ℝ}

theorem shade_test (hn : k ≤ n) (hz : 0 ≤ z) (ht : 0 < θ)
    (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H) (hq : Q ∈ tests n k) :
    ∑ e ∈ Q, (shaded D (region (tint z) θ D) z e.val - tint z) ≤
      2*θ*n.choose k := by
  let R := region (tint z) θ D
  have hr : R ∈ regions n k ⌊1/θ⌋₊ := region_small D hn (tint_pos _).le ht
  have hu : ((D ∩ (Q \ R)).card:ℝ) ≤ tint z * (Q \ R).card + θ*n.choose k :=
    uncovered D _ ht.le hq
  have h₁ : ((D ∩ (Q ∩ R)).card:ℝ) ≤ (Q ∩ R).card / 2 + θ * n.choose k :=
    le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter hd Subset.rfl)))
      (hh _ (inter_region hq hr))
  have h₂ : ((Q \ R).card:ℝ) + (Q ∩ R).card = Q.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_inter]
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  rw [sum_sub_distrib,shaded_sum,sum_const,nsmul_eq_mul,← h₂]
  change Real.exp (-z) * (D ∩ (Q ∩ R)).card + (D ∩ (Q \ R)).card -
    (((Q \ R).card:ℝ)+(Q ∩ R).card)*tint z ≤ _
  unfold tint at hu ⊢
  linarith [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-z)).le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ θ*n.choose k by positivity)]

theorem flat (hk : 0 < k) (n p : ℕ) (z : ℝ) :
    mass p k (fun _ : Point n => tint z) ≤
      Real.exp (-(z*p.choose k)) * ideal n k 0 p := by
  have he : tint z ^ (p.choose k) = Real.exp (-(z*p.choose k)) / 2^(p.choose k) := by
    rw [tint,div_pow,← Real.exp_nat_mul,mul_neg,mul_comm _ z]
  have hh (X) (hx : X ∈ sets n p) :
      ∏ _U ∈ X.powersetCard k, tint z = Real.exp (-(z*p.choose k)) / 2^(p.choose k) := by
    rw [prod_const,card_powersetCard,mem_sets.mp hx,he]
  rw [mass,sum_congr rfl hh,sum_const,nsmul_eq_mul,card_sets]
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α:=ℝ) p n) (by positivity :
    0 ≤ Real.exp (-(z*p.choose k)) / 2^(p.choose k))).trans_eq
  rw [ideal,volume_root hk]
  ring

def Fine (k p : ℕ) (z θ : ℝ) : Prop :=
  errorFactor k p*θ ≤ Real.exp (-(z*p.choose k))

theorem fine_exists (k p : ℕ) (hz : 0 < z) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ z/2 ∧ Fine k p z θ := by
  have hp : 0 < errorFactor k p := by unfold errorFactor; positivity
  obtain ⟨θ,hθ,h⟩ := exists_between (lt_min (show 0 < z/2 by positivity)
    (div_pos (Real.exp_pos (-(z*p.choose k))) hp))
  exact ⟨θ,hθ,(lt_min_iff.mp h).1.le,by
    rw [Fine,mul_comm]
    exact (le_div_iff₀ hp).mp (lt_min_iff.mp h).2.le⟩

theorem error_le (hk : 0 < k) (hp : k ≤ p) (ht : 0 ≤ θ) (hf : Fine k p z θ) (n : ℕ) :
    (n.choose (p-k):ℝ)*(2*θ*n.choose k) ≤
      Real.exp (-(z*p.choose k)) * ideal n k 0 p := by
  have he : (n.choose (p-k):ℝ)*n.choose k ≤ (n:ℝ)^p := by
    have hi := Nat.mul_le_mul (Nat.choose_le_pow n (p-k)) (Nat.choose_le_pow n k)
    rw [← pow_add,Nat.sub_add_cancel hp] at hi
    exact_mod_cast hi
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*θ by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (show 0 ≤ ideal n k 0 p by
    unfold ideal Extensions.volume; positivity))
  rw [ideal,volume_root hk,errorFactor]
  have hh : (2:ℝ)^p.choose k * (p.factorial:ℝ) * 2 * θ * ((n:ℝ)^p / 2^(p.choose k) / p.factorial) =
      2*θ*(n:ℝ)^p := by
    have := fact_pos p
    field_simp
  rw [hh]
  linarith

theorem tilt_bound (hk : 2 ≤ k) (hp : k ≤ p) (hn : k ≤ n) (hz : 0 ≤ z)
    (ht : 0 < θ) (hf : Fine k p z θ)
    (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H) :
    (∑ X ∈ layer p D, Real.exp (-(z*p.choose k) * inside (region (tint z) θ D) X)) ≤
      2 * Real.exp (-(z*p.choose k)) * ideal n k 0 p := by
  have h₀ : 0 < k := by omega
  rw [← shaded_count _ _ _ hp,two_mul,add_mul]
  apply (mass_le hk hp _ (fun _ => tint z) (fun U _ => shaded_range D _ hz U)
    (fun _ _ => ⟨(tint_pos _).le,(tint_le hz).trans (by norm_num)⟩)
    (fun _ hq => shade_test hn hz ht hh hd hq)).trans
  exact add_le_add (flat h₀ _ _ _) (error_le h₀ hp ht.le hf _)

theorem away_small (hk : 2 ≤ k) (hp : k ≤ p) (hn : k ≤ n) (hz : 0 ≤ z)
    (ht : 0 < θ) (hf : Fine k p z θ)
    (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H) (u : ℝ) :
    ((away D (region (tint z) θ D) p u).card:ℝ) ≤
      2*Real.exp (-(z*u*p.choose k))*ideal n k 0 p := by
  let R := region (tint z) θ D
  let y := -(z*(p.choose k:ℝ))
  have hy : y ≤ 0 := by unfold y; exact neg_nonpos.mpr (by positivity)
  have hs (X) (hx : X ∈ away D R p u) :
      Real.exp (y*(1-u)) ≤ Real.exp (y*inside R X) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_away.mp hx).2 hy)
  have hr := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul] at hr
  apply le_of_mul_le_mul_right _ (Real.exp_pos (y*(1-u)))
  apply hr.trans
  have hl : away D R p u ⊆ layer p D := filter_subset _ _
  apply (sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => (Real.exp_pos _).le)).trans
  apply (tilt_bound hk hp hn hz ht hf hh hd).trans_eq
  rw [mul_right_comm (2*_) (ideal _ _ _ _) (Real.exp _),mul_assoc 2 _ (Real.exp _),
    ← Real.exp_add]
  unfold y
  rw [show -(z*u*(p.choose k:ℝ))+-(z*p.choose k)*(1-u) = -(z*p.choose k) by ring]

end
end Typical.Escape
