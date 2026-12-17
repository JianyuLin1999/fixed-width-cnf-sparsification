import TwoEntropyPrice

/-!
# Signed partitions achieving density one eighth and peak occurrence one
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem ltwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem bit_scale : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem upper (hα : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, PartitionAt ε ((1+α)*scale ε/8) ((1+α)*scale ε) := by
  let δ := min (α/4) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/2 := min_le_right _ _
  have hα' : 4*δ ≤ α := by linarith [show δ ≤ α/4 from min_le_left _ _]
  let A := 4 / (δ * Real.log 2)
  have hp := ltwo
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    bit_scale.eventually_gt_atTop 0,bit_scale.eventually_ge_atTop (2 * Real.log A / δ),
    bit_scale.eventually_ge_atTop (4 * (4/δ+1) / δ)] with ε he hL ha' hb'
  have he' : 0 < ε := he.1
  let L := Real.log ε⁻¹
  let q := ε * Real.log 2
  let x := 4 / (δ*q)
  have hq : 0 < q := by unfold q; positivity
  have h₁ : q ≤ 1 := mul_le_one₀ he.2.le hp.le (by linarith [Real.log_two_lt_d9])
  have hl : Real.log x ≤ (1+δ/2)*L := by
    rw [show x = A * ε⁻¹ by unfold x A q; field_simp,Real.log_mul ha.ne' (by positivity)]
    unfold L
    linarith only [(div_le_iff₀ hd).mp ha']
  have hm : 4/δ+1 ≤ δ*L/4 := by unfold L; linarith only [(div_le_iff₀ hd).mp hb']
  obtain ⟨hD,hx,hr,hc,hv⟩ := choose_cost (x := x) hd hu hL hq h₁ rfl rfl hl hm
  have hs : (1+4*δ)*(L/q) ≤ (1+α)*scale ε :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hL.le hq.le)
  exact rate_envelope hD hx hr (hc.trans (by linarith only [hs])) (hv.trans hs)

end
end Flagship.Binary
