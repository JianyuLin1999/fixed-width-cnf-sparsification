import EscapeBlock

/-!
# Any fixed exponential saving at a short prefix
-/
namespace Typical.Escape
open Finset Filter Extensions Blocks Face Signal Induced
open scoped Classical Topology
noncomputable section
variable {n k p : ℕ} {z u B C β θ : ℝ}

theorem block_scale (hk : 2 ≤ k) (hz : 0 < z) (hu : 0 < u) (C : ℝ) :
    ∃ p : ℕ, k ≤ p ∧ 11 * Real.exp (-(z*u*p.choose k*u)) ≤ price C p := by
  have hf := fact_pos k
  have hx : 0 < z*u^2 / ((2:ℝ)^k*k.factorial) := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hx
  obtain ⟨p,hp,h⟩ := ((eventually_ge_atTop (2*k)).and (ht.eventually_ge_atTop (C+11))).exists
  have hp₀ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hh : (C+11)*(2^k*k.factorial) ≤ z*u^2*p := by
    change C+11 ≤ z*u^2 / ((2:ℝ)^k*k.factorial)*p at h
    rw [div_mul_eq_mul_div] at h
    exact (le_div_iff₀ (by positivity)).mp h
  have hs := (pow_le_pow_right₀ hp₀ hk).trans (power_choose hp)
  have he : (C+11)*p ≤ z*u^2*p.choose k := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^k*k.factorial by positivity)
    linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ z*u^2 by positivity)]
  refine ⟨p,by omega,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (show 11 ≤ Real.exp 10 by
    linarith [Real.add_one_le_exp 10]) (Real.exp_pos _).le)
  rw [price,← Real.exp_add,Real.exp_le_exp]
  linarith

def PrefixRare (k p : ℕ) (β B z θ u : ℝ) (n : ℕ) (H : Graph n k) : Prop :=
  ∀ D ⊆ H, ((away D (region (tint z) θ D) (anchor k p β n) (2*u)).card:ℝ) ≤
    price B (scale k n) * ideal n k 0 (anchor k p β n)

theorem short_prefix (hk : 2 ≤ k) (hz : 0 < z) (hu : 0 < u)
    (hb : 0 < β) (hb' : β < 1) (hB : 0 < B) :
    ∃ p : ℕ, k ≤ p ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ z/2 ∧
      WHP k (PrefixRare k p β B z θ u) := by
  let C := B/(β/2)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨p,hp,hb₀⟩ := block_scale hk hz hu C
  obtain ⟨θ,ht,htz,hf⟩ := fine_exists k p hz
  let b := z*u*p.choose k
  have hb₁ : 0 ≤ b := by unfold b; positivity
  have hpen := penalty_pos b u
  obtain ⟨σ,b₀,hσ,_,hpay⟩ := payment_eventually hk hp (show 0 < 8*penalty b u by positivity)
  obtain ⟨γ,hg,hg'⟩ := exists_between hb'
  have hγ := hb.trans hg
  refine ⟨p,hp,θ,ht,htz,?_⟩
  apply WHP.mono ((control_whp hk hp hγ hg' hσ).and (balanced (by omega) ⌊1/θ⌋₊ ht))
  filter_upwards [hpay,cumulative hk hγ hg' hpen,anchor_add hk hb hg p p,
    anchor_lower hk (by omega : 0 < p) (show β/2 < β by linarith),
    eventually_ge_atTop k] with n hpay' ha hq hl hn H hc D hd
  have hs := away_small hk hp hn hz.le ht hf hc.2 hd u
  apply (escape_bound (t:=blocks k p β n) hc.1 hd hb₁ hu.le ha hpay' hq hs).trans
  apply mul_le_mul_of_nonneg_right _ (ideal_pos hc.1.size _ _ _).le
  apply (pow_le_pow_left₀ (by positivity) hb₀ _).trans
  rw [price,price,← Real.exp_nat_mul,Real.exp_le_exp]
  have he := mul_le_mul_of_nonneg_left hl hC.le
  have heq : C*(β/2)=B := by unfold C; field_simp
  unfold anchor at he
  rw [← mul_assoc,heq,Nat.cast_mul] at he
  linarith

end
end Typical.Escape
