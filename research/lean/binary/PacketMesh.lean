import PacketSystem
import BinaryCalibration

/-!
# Separating the rate and the field choice
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

theorem lower_price (hd : δ < 1) (hk : 10 ≤ K) (hδ : 22 ≤ δ*(K+1:ℝ))
    (hp : 2 ≤ p) (he : 0 < ε) (hl : ε⁻¹ ≤ (p:ℝ)^(K+1)) :
    (1-δ/2) * Real.log ε⁻¹ ≤ Real.log (price p K) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hh
  push_cast at hh
  rw [price,Real.log_pow,Nat.cast_sub hk]
  push_cast
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-δ/2 by linarith)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hp')

/-- Deterministic test for the mesh. The least admissible N is one choice. -/
structure MeshPoint (K t N : ℕ) (δ x ε : ℝ) : Prop where
  field : ∀ p : ℕ, N ≤ p → Threshold K t p δ
  base : 2 ≤ N
  high : x*(1-δ)*scale ε ≤ (N:ℝ)^(K+1)
  low : (N:ℝ)^(K+1) < x*(1-δ/2)*scale ε
  floor : ε⁻¹ ≤ (N:ℝ)^(K+1)
  rate : 0 < ε

theorem available (K t : ℕ) (hx : 0 < x) (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ N, MeshPoint K t N δ x ε := by
  have hp := mul_pos hx (sub_pos.mpr hd')
  have hh : x*(1-δ) < x*(1-δ/2) := by nlinarith
  have hg := mesh (K := K+1) ((threshold_top K t hd).and (eventually_ge_atTop 2))
    (by omega) hp hh
  filter_upwards [scale_top.eventually hg,log_floor hp,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hg hl he
  obtain ⟨N,⟨hfield,hn⟩,h₁,h₂⟩ := hg
  exact ⟨N,hfield,hn,h₁,h₂,hl.trans h₁,he.1⟩

theorem MeshPoint.budget (hw : MeshPoint K t N δ x ε) (hk : 10 ≤ K)
    (hx : 0 < x) (hd : δ < 1) (hδ : 22 ≤ δ*(K+1:ℝ)) (hp : N ≤ p) :
    ε*(N^(K+1):ℕ)*Real.log 2 < x*Real.log (price p K) := by
  have hb := lower_price hd hk hδ (hw.base.trans hp) hw.rate
    (hw.floor.trans (by gcongr))
  have ht := ltwo
  have he := hw.rate
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb hx.le)
  rw [← scale_eq he]
  linarith only [mul_lt_mul_of_pos_right hw.low (show 0 < ε * Real.log 2 by positivity)]


end
end Flagship.Folded
