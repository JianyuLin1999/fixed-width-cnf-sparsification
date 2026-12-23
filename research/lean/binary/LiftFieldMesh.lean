import LiftFieldPower
import LiftField
import PacketMesh

/-!
# Matching all small rates with growing fields and arbitrary repetition counts
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

open Binary.Lift

structure ScalePoint (l : ℕ) (x α ε : ℝ) : Prop where
  field : LargeField (dimension α) l ((α/2)^2)
  lower : x*(1-α/2)*scale ε ≤ (l:ℝ)^(19*(dimension α+1))
  upper : (l:ℝ)^(19*(dimension α+1)) < x*(1-α/4)*scale ε
  floor : ε⁻¹ ≤ (l:ℝ)^(19*(dimension α+1))
  rate : 0 < ε
  small : ε < 1

theorem scale_fields (hx : 0 < x) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ l, ScalePoint l x α ε := by
  have hp := mul_pos hx (show 0 < 1-α/2 by linarith)
  have hh : x*(1-α/2) < x*(1-α/4) := by nlinarith
  have hg := mesh (K := 19*(dimension α+1)) (large_fields (dimension α) ((α/2)^2))
    (by omega) hp hh
  filter_upwards [scale_top.eventually hg,log_floor hp,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hg hl he
  obtain ⟨l,hw,hlo,hhi⟩ := hg
  exact ⟨l,hw,hlo,hhi,hl.trans hlo,he.1,he.2⟩

theorem ScalePoint.gap (hs : ScalePoint l x α ε) (hx : 0 < x) (ha : 0 < α)
    (hu : α < 1) (hp : l^19 ≤ p) :
    (1+α/8)*ε*((l^19)^(dimension α+1):ℕ)*Real.log 2 <
      x*Real.log (price p (dimension α)) := by
  have h₀ := hs.field.large
  have h₂ : 2 ≤ p := (by omega : 2 ≤ l).trans (hs.field.powers hp).1
  have hr := hs.floor
  rw [pow_mul] at hr
  have h₃ : ε⁻¹ ≤ (p:ℝ)^(dimension α+1) :=
    hr.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) _)
  obtain ⟨hk,hd,_⟩ := dimension_bounds ha hu
  have hb := Folded.lower_price (by linarith : α/4 < 1) hk hd h₂ hs.rate h₃
  have ht := ltwo
  have he := hs.rate
  have hc := hs.upper
  rw [pow_mul] at hc
  have hz : 0 < scale ε :=
    pos_of_mul_pos_right (lt_trans (show 0 < ε⁻¹ by positivity)
      (hs.floor.trans_lt hs.upper)) (mul_nonneg hx.le (by linarith))
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb hx.le)
  rw [← scale_eq he]
  have h₁ : (1+α/8)*(1-α/4) ≤ 1-α/4/2 := by nlinarith [sq_nonneg α]
  linarith only [mul_lt_mul_of_pos_right hc (show 0 < (1+α/8)*ε*Real.log 2 by positivity),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x*scale ε*ε*Real.log 2 by positivity)]

end
end Flagship.Folded
