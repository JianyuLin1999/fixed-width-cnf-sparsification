import PartialRate

/-!
# The lower bound with an arbitrarily small net gain over the empty union
-/
namespace Typical.Partial
open Finset Filter Induced Signal Face
open scoped Classical Topology
noncomputable section
variable {k w : ℕ} {M p : ℕ → ℕ} {d : ℕ → ℝ} {α ε : ℝ}

/-- No lower bound on d or on 1-d is assumed, apart from the effective
rate and the requirement that the latter quantity is eventually positive. -/
theorem lower (hk : 2 ≤ k) (hα : 0 ≤ α) (he : 0 < ε)
    (hM : ∀ᶠ n in atTop, 0 < M n) (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n < 1)
    (rate : Effective k M d α) (D : ∀ n, Dictionary n)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (d n))) atTop (𝓝 0) := by
  obtain ⟨A,C,hA,hC,hc⟩ := choose_slack k α he
  obtain ⟨z,hz,hz',hh⟩ := choose_tolerance he
  obtain ⟨m,hm,θ,ht,htz,hcut⟩ := choose_cut hk hz (le_max_left _ _) hc
  let R := fun n => (region (tint z) θ : Graph n k → Graph n k)
  have hp : 0 < k := by omega
  have hread : Reads k A ε (Real.exp (-(k:ℝ)*α)) z R :=
    recovery hk hm ht htz hcut (Moments.transfer hk (Nat.le_mul_of_pos_right k hm)
      (hα.trans_lt hA) hC he)
  have hu := Tendsto.add (show Tendsto _ _ _ from (show WHP k _ from hread)) (gap_tendsto hp he)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  have hv := valid hk hα hA (by norm_num : (0:ℝ)<1) he hz hz' hh (by norm_num : (0:ℝ)<1)
    0 k R (boosted_rate hk hM hd rate)
  have hg := (choose_tendsto hp).const_mul_atTop he
  filter_upwards [hv,budget,hg.eventually_ge_atTop 8,hd,pay_probes hk hA hM hd rate]
    with n h hb hs hδ hpay
  let t := setup n k A ε z (Real.exp (-(k:ℝ)*α)) 1 0 k (R n)
  exact dictionary_gap (edges n k) (R n) (D n) h.recall_nonneg h.precision hδ.1 hpay
    (v := t.v) (L := t.L) (by rw [edge_count]; exact h.sampling)
    (empty_clique hp) (q := t.q) (by rw [edge_count]; exact h.feasible)
    hz hz' (e := t.e) (by rw [edge_count]; exact h.errors) hb h.conditioning
    (g := ε/8 * n.choose k) (by
      rw [edge_count]
      have hv : (Real.exp (-(k:ℝ)*α) - ε/4) * n.choose k ≤ (t.q:ℝ) := h.revealed
      linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (n.choose k) (α:=ℝ))])

theorem projected_lower (hk : 2 ≤ k) (hw : 2 ≤ w) (hα : 0 ≤ α) (he : 0 < ε)
    (hM : ∀ᶠ n in atTop, 0 < M n) (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n < 1)
    (rate : Effective k M d α)
    (hb : ProjectedDictionary.Small k w p (Real.exp (-(k:ℝ)*α)-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (ProjectedDictionary.dict n w (p n))
      (M n) (d n))) atTop (𝓝 0) := by
  apply lower hk hα (show 0 < ε/2 by positivity) hM hd rate
  apply ProjectedDictionary.budget hk hw (by positivity)
  rwa [show Real.exp (-(k:ℝ)*α)-2*(ε/2) = Real.exp (-(k:ℝ)*α)-ε by ring]

end
end Typical.Partial
