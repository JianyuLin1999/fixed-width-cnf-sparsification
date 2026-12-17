import PacketConstants

/-!
# An explicit finite threshold, uniform in the chosen prime and primitive root
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

def widthCount (K t : ℕ) := 2*halfDirections K t

structure Threshold (K t p : ℕ) (δ : ℝ) : Prop where
  large : 4 ≤ p
  windows : divisor K ≤ p
  degree : degreeCount K < p-1
  splits : widthCount K t ≤ p
  mixture : 2*factor K*halfDirections K t*widthCount K t ≤ p
  bucket : colors K (widthCount K t) t ≤ p
  palette : 2^colors K (widthCount K t) t ≤ p
  density : 2*(((widthCount K t:ℝ))^2+1)*2^(K+1) ≤ δ*p

theorem threshold_top (K t : ℕ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, N ≤ p → Threshold K t p δ := by
  let C := widthCount K t
  let z := 2*((C:ℝ)^2+1)*2^(K+1)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (divisor K),
    eventually_ge_atTop (degreeCount K + 2),eventually_ge_atTop C,
    eventually_ge_atTop (2*factor K*halfDirections K t*C),eventually_ge_atTop (colors K C t),
    eventually_ge_atTop (2^colors K C t),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (z/δ))] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ p hp
  refine ⟨h₁.trans hp,h₂.trans hp,by omega,h₄.trans hp,h₅.trans hp,h₆.trans hp,h₇.trans hp,?_⟩
  rw [mul_comm δ]
  exact (div_le_iff₀ hd).mp (h₈.trans (Nat.cast_le.mpr hp))

variable [Fact p.Prime] {γ : ZMod p}

theorem Threshold.base (hs : Threshold K t p δ) (hk : 10 ≤ K)
    (hh : p^(K+1) ≤ 2^(K+1)*h)
    (hg : IsPrimitiveRoot γ (p-1)) {e : Fin h → Point p K} (he : Injective e)
    {f : Fin M → Vec p (degreeCount K)} (hf : Injective f) :
    Base (fun b => symbols γ K (rows p K) (f b)) (directions p (widthCount K t))
      e t (cutoff p K) (p^(K-4)) := by
  have hk' : 0 < K := by omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := rounding hk' hs.windows
  have hm := concrete_mix (t:=t) hk' hs.splits hh
    (Nat.lt_succ_self _) h₅ hs.mixture
  have ha : Frame γ K (rows p K) := ⟨hg,h₂,hk',h₁⟩
  exact ha.base hm he (Nat.sub_le ..) le_rfl h₃ h₄ hs.degree f hf


end
end Flagship.Folded
