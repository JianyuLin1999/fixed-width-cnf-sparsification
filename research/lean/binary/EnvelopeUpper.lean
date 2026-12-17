import EnvelopePrice

/-!
# The common curve upper bound with vanishing relative loss
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}

theorem envelope_upper (hα : 0 < α) : ∀ᶠ ε : ℝ in 𝓝[>] 0, Upper ε α := by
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
  obtain ⟨hD,hx,hr,hc,-⟩ := choose_cost (x := x) hd hu hL hq h₁ rfl rfl hl hm
  have hsc : 0 < scale ε := div_pos hL hq
  let D := (1+2*δ)*scale ε/8
  have heq : D = (1+2*δ)*scale ε/8 := rfl
  change D+x+1 ≤ (1+4*δ)*scale ε/8 at hc
  have hhh := mul_le_mul_of_nonneg_right hα' hsc.le
  apply curve_rate (D := D) hD hx hr (by positivity)
  · linarith only [heq,hhh]
  · linarith only [hc,heq,hhh,hx]

end
end Flagship.Binary.Paper
