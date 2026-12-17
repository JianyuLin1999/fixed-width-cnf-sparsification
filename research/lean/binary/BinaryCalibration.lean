import PricedAlphabet
import PowerMesh

/-!
# Uniform calibration at every sufficiently small rate
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


theorem scale_eq (he : 0 < ε) : scale ε * ε * Real.log 2 = Real.log ε⁻¹ := by
  have := ltwo
  unfold scale
  field_simp

theorem log_floor (hp : 0 < p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε⁻¹ ≤ p * scale ε := by
  have ht := ltwo
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    bit_scale.eventually_ge_atTop (Real.log 2/p)] with ε he hl
  have he' := he.1
  have hh := (div_le_iff₀ hp).mp hl
  rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity),← mul_assoc,inv_mul_cancel₀ he'.ne',one_mul]
  rwa [mul_comm]

theorem lower_price (hd : δ < 1) (hh : 14 ≤ δ*(K+2:ℝ))
    (hn : 2 ≤ N) (he : 0 < ε) (hl : ε⁻¹ ≤ (N:ℝ)^(K+2)) :
    (1-δ/2) * Real.log ε⁻¹ ≤ Real.log (spreadPrice N K) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hh' := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hh'
  push_cast at hh'
  rw [price_log (show 0 < N by omega)]
  refine (mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1-δ/2 by linarith)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hn')

theorem calibrate (hx : 0 < x) (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ h M : ℕ, ∃ (Y : Alphabet h M) (B : ℝ), Design Y B δ ∧
      x*(1-δ)*scale ε ≤ h ∧ ε*h*Real.log 2 < x*Real.log B := by
  obtain ⟨K,hK⟩ := exists_nat_ge (max 5 (14/δ))
  obtain ⟨hk,hr⟩ := max_le_iff.mp hK
  have hk' : 5 ≤ K := by exact_mod_cast hk
  have hr' : 14 ≤ δ*(K+2:ℝ) := by linarith only [(div_le_iff₀ hd).mp hr,hd]
  have hp := mul_pos hx (sub_pos.mpr hd')
  have hh : x*(1-δ) < x*(1-δ/2) := by nlinarith
  have hg := mesh (K := K+2) ((designs hk' hd hd').and (eventually_ge_atTop 2))
    (by omega) hp hh
  filter_upwards [scale_top.eventually hg,log_floor hp,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hg hl he
  obtain ⟨N,⟨⟨Y,hy⟩,hn⟩,hlo,hhi⟩ := hg
  refine ⟨_,_,Y,_,hy,by push_cast; exact hlo,?_⟩
  have he' := he.1
  have hb := lower_price hd' hr' hn he' (hl.trans hlo)
  have ht := ltwo
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb hx.le)
  rw [← scale_eq he']
  linarith only [mul_lt_mul_of_pos_right hhi (show 0 < ε * Real.log 2 by positivity)]

end
end Flagship.Binary
