import LiftFieldSize
import LiftImplications
import LiftRetention

/-!
# A witness-resistant block for every numbering of the folded alphabet
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

variable [Fact p.Prime] {γ : ZMod p}
  {e : Fin ((l^19)^(K+1)) → Point p K} {f : Fin (p^degreeCount K) → Vec p (degreeCount K)}

theorem LargeField.prices (hl : LargeField K l δ) (hk : 10 ≤ K)
    (hd : 0 < δ) (hu : δ < 1) (hp : l^19 ≤ p) (hp' : p ≤ 2*l^19)
    (hg : IsPrimitiveRoot γ (p-1)) (he : Injective e) (hf : Injective f) :
    Lift.Prices (explicitAlphabet (l^9) γ e f) (price p K) (fieldBit l) δ := by
  have h₀ := hl.large
  have hL : 0 < l := by omega
  obtain ⟨h₁,h₂,h₃⟩ := hl.powers hp
  obtain ⟨h₄,h₅,h₆⟩ := coordinates (K:=K) (N:=l^19)
    ((show 2 ≤ l by omega).trans (by
      simpa using Nat.pow_le_pow_right hL (by decide : 1 ≤ 19))) hp hp'
  have hb : 0 < (l^19)^(K+1) := by positivity
  have ht : 0 < l^9 := by positivity
  have ha := hl.base hk hp h₄ hg he hf
  have hw := (direction_growth K hL hl.unit hl.mixture hp).1
  have hs := tolls hk (h₀.trans h₁) hw h₃ (hl.small.trans h₁) h₅
  have hn := hl.avoid hp h₄
  have hpr := (Fact.out : p.Prime).pos
  have hc := directions_size hw
  obtain ⟨hnear,hr⟩ := proximity_small (by omega : 4 ≤ K) hpr h₄ hu
    (direction_density K hd hL hl.density hp)
  obtain ⟨hq,hq'⟩ := field_bit hk (h₀.trans h₁) h₂ hL h₅
  have hy : ∀ v, (closeSet (explicitAlphabet (l^9) γ e f) v).card ≤
      proximity p K (widthCount K (l^9)) := by
    intro v
    have hh := ha.near v
    rw [hc] at hh
    exact hh
  have htol : Tolls K ((l^19)^(K+1)) (p^degreeCount K)
      (directions p (widthCount K (l^9))).card p (p^(K-4)) (l^9) (loss p K) := by
    rwa [hc]
  refine ⟨h₆,by positivity,price_one hpr,Real.one_le_exp_iff.mpr (by positivity),
    positive hy hnear,_,_,3*K,l^8,_,_,ha.hitting ht hn le_rfl,hy,?_,by positivity,
    hl.pattern,hq,hq',field_slack hL hd hl.spare hr⟩
  exact fun hf hw hi => ha.few_targets hf hw hi htol ht hb hn

end
end Flagship.Folded
