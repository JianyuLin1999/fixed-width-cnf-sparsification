import BinaryOptimality

/-!
# Tuning the trace budget in natural logarithms
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem rate_envelope (hD : 0 < D) (hx : 2 ≤ x)
    (hr : 2/x + Real.log x / (8*D) < ε * Real.log 2)
    (hc : D+x+1 ≤ C) (hu : 8*D+1 ≤ R) :
    PartitionAt ε C R := by
  let a := ε * Real.log 2 - (2/x + Real.log x / (8*D))
  have ha : 0 < a := sub_pos.mpr hr
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (Real.log x/a)
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro F hw
  obtain ⟨B,hB,hp⟩ := partition F hw hn' hD hx
  refine hB.index (hp.trans ?_) hc hu
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),envelope,Real.exp_le_exp,Nat.cast_zero]
  have ht := (div_le_iff₀ ha).mp hn
  unfold a at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem choose_cost {L : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) (hL : 0 < L)
    (hq : 0 < q) (hu : q ≤ 1) (hD : D = (1+2*δ)*(L/q)/8)
    (hx : x = 4/(δ*q)) (hl : Real.log x ≤ (1+δ/2)*L)
    (hm : 4/δ + 1 ≤ δ*L/4) :
    0 < D ∧ 2 ≤ x ∧ 2/x + Real.log x / (8*D) < q ∧
    D+x+1 ≤ (1+4*δ)*(L/q)/8 ∧ 8*D+1 ≤ (1+4*δ)*(L/q) := by
  have hu' : δ*q ≤ 1 := mul_le_one₀ (by linarith) hq.le hu
  have hz : 2 ≤ x := by rw [hx]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp : 0 < D := by rw [hD]; positivity
  have hcost : 2/x + Real.log x/(8*D) < q := by
    refine lt_of_le_of_lt (add_le_add_right
      (div_le_div_of_nonneg_right hl (show 0 ≤ 8*D by positivity)) _) ?_
    rw [hx,hD]
    field_simp
    nlinarith
  have hxq : x*q = 4/δ := by rw [hx]; field_simp
  have hh : D+x+1 ≤ (1+4*δ)*(L/q)/8 := by
    apply le_of_mul_le_mul_right _ hq
    have hdq : D*q = (1+2*δ)*L/8 := by rw [hD]; field_simp
    have he : (1+4*δ)*(L/q)/8*q = (1+4*δ)*L/8 := by field_simp
    linarith only [he,hdq,hxq,hm,hu]
  exact ⟨hp,hz,hcost,hh,by linarith only [hh,hz]⟩

end
end Flagship.Binary
