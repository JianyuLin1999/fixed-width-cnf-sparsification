import PacketThreshold

/-!
# Concrete algebraic blocks work for every admissible indexing
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

variable [Fact p.Prime] {γ : ZMod p}
  {e : Fin h → Point p K} {f : Fin (p^degreeCount K) → Vec p (degreeCount K)}

/-- The block family uses each folded polynomial once and any injective
numbering of h field points. Yields exactly the separated-pair formula via Binary.input. -/
def explicitAlphabet (t : ℕ) (γ : ZMod p) (e : Fin h → Point p K)
    (f : Fin (p^degreeCount K) → Vec p (degreeCount K)) : Alphabet h (p^degreeCount K) :=
  letters (directions p (widthCount K t)) (fun b => symbols γ K (rows p K) (f b)) e

theorem Threshold.ready (hs : Threshold K t p δ) (hk : 10 ≤ K)
    (hh : p^(K+1) ≤ 2^(K+1)*h) (hh' : h ≤ p^(K+1)) (hb : 2 ≤ h)
    (ht : 0 < t) (hδ : 16 ≤ δ*t) (hd : δ < 1)
    (hg : IsPrimitiveRoot γ (p-1)) (he : Injective e) (hf : Injective f) :
    Ready (explicitAlphabet t γ e f) (price p K) δ := by
  have hp := (Fact.out : p.Prime).pos
  have hcard := directions_size hs.splits
  have hfees := fees hk hs.large hs.splits hs.bucket hs.palette hh'
  obtain ⟨hn,hc⟩ := proximity_small (by omega : 4 ≤ K) hp hh hd hs.density
  have ha := hs.base hk hh hg he hf
  refine ha.ready (R:=colors K (widthCount K t) t) ?_ hb (by positivity)
    (price_one hp) ht hδ (by unfold colors; omega) ?_ ?_ ?_
  · rw [hcard]
    exact hfees
  · rw [hcard]
    exact Nat.le_succ _
  · rw [hcard]
    exact hn
  rw [hcard]
  exact hc

omit [Fact p.Prime] in
theorem coordinates (hn : 2 ≤ N) (hp : N ≤ p) (hp' : p ≤ 2*N) :
    p^(K+1) ≤ 2^(K+1)*N^(K+1) ∧ N^(K+1) ≤ p^(K+1) ∧ 2 ≤ N^(K+1) := by
  rw [← mul_pow]
  exact ⟨Nat.pow_le_pow_left hp' _,Nat.pow_le_pow_left hp _,
    hn.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < N) (show 1 ≤ K+1 by omega))⟩


end
end Flagship.Folded
