import LiftFieldPrice

/-!
# Finite thresholds for the growing direction set
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

structure LargeField (K l : ℕ) (δ : ℝ) : Prop where
  large : 4 ≤ l
  windows : divisor K ≤ l
  degree : degreeCount K + 2 ≤ l
  dim : 2^(K+1) ≤ l
  small : K ≤ l
  unit : widthCount K 1 ≤ l
  mixture : 2*factor K*(widthCount K 1)^2 ≤ l
  density : 2*((widthCount K 1:ℝ)^2+1)*2^(K+1)/δ ≤ l
  spare : (24*(K:ℝ)+10)/δ ≤ l
  pattern : 2*(((l^19)^(K+1):ℕ):ℝ) ≤ fieldBit l^(l^8)

theorem large_fields (K : ℕ) (δ : ℝ) : ∀ᶠ l in atTop, LargeField K l δ := by
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (divisor K),
    eventually_ge_atTop (degreeCount K + 2),eventually_ge_atTop (2^(K+1)),
    eventually_ge_atTop K,eventually_ge_atTop (widthCount K 1),
    eventually_ge_atTop (2*factor K*(widthCount K 1)^2),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*((widthCount K 1:ℝ)^2+1)*2^(K+1)/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((24*(K:ℝ)+10)/δ)),
    field_pattern K] with l h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩

theorem LargeField.powers (hl : LargeField K l δ) (hp : l^19 ≤ p) :
    l ≤ p ∧ l^7 ≤ p ∧ l^9 ≤ p := by
  have ha := hl.large
  have h : 0 < l := by omega
  exact ⟨(show l ≤ l^19 by simpa using Nat.pow_le_pow_right h (by decide : 1 ≤ 19)).trans hp,(Nat.pow_le_pow_right h (by decide)).trans hp,
    (Nat.pow_le_pow_right h (by decide)).trans hp⟩

theorem LargeField.avoid (hl : LargeField K l δ) (hp : l^19 ≤ p)
    (hh : p^(K+1) ≤ 2^(K+1)*h) : p^K ≤ 4*h := by
  have hu := (hl.powers hp).1
  have hp' : 0 < p := (by have := hl.large; omega : 0 < l).trans_le hu
  have hh' : p^K*p ≤ h*p := by
    rw [← pow_succ,mul_comm h]
    exact hh.trans (Nat.mul_le_mul_right _ (hl.dim.trans hu))
  have he := Nat.le_of_mul_le_mul_right hh' hp'
  omega

variable [Fact p.Prime] {γ : ZMod p} {e : Fin h → Point p K}
  {f : Fin (p^degreeCount K) → Vec p (degreeCount K)}

theorem LargeField.base (hl : LargeField K l δ) (hk : 10 ≤ K)
    (hp : l^19 ≤ p) (hh : p^(K+1) ≤ 2^(K+1)*h)
    (hg : IsPrimitiveRoot γ (p-1)) (he : Injective e) (hf : Injective f) :
    Base (fun b => symbols γ K (rows p K) (f b)) (directions p (widthCount K (l^9)))
      e (l^9) (cutoff p K) (p^(K-4)) := by
  have hk' : 0 < K := by omega
  have hs := (hl.powers hp).1
  have hd := hl.degree
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := rounding hk' (hl.windows.trans hs)
  obtain ⟨h₆,h₇⟩ := direction_growth K (by have := hl.large; omega)
    hl.unit hl.mixture hp
  have hm := concrete_mix (t:=l^9) hk' h₆ hh (Nat.lt_succ_self _) h₅ h₇
  have ha : Frame γ K (rows p K) := ⟨hg,h₂,hk',h₁⟩
  exact ha.base hm he (Nat.sub_le ..) le_rfl h₃ h₄ (by omega : degreeCount K < p-1) f hf

end
end Flagship.Folded
