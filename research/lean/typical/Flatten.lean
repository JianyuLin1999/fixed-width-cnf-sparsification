import LadderProduct

/-!
# Replacing very large stars by vertex forbiddances can only flatten the envelope
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


structure Flatten (j : ℕ) (p x q : ℝ) : Prop where
  base : 0 ≤ p
  endpt : p*j ≤ 1/2
  width : 0 ≤ x
  small : 8*x ≤ p*j
  slope : q = p-4*x/j
  length : 2 ≤ j

theorem Flatten.natural (h : Flatten j p x q) :
    0 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ x ≤ 1/2 := by
  have hp := h.base
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h.length
  have hj' : 0 < (j:ℝ) := by linarith
  have hx := h.width
  rw [h.slope]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hj').mpr (by linarith [h.small])),
    sub_le_self _ (by positivity),by nlinarith [h.endpt],by linarith [h.small,h.endpt]⟩

theorem Flatten.pays (h : Flatten j p x q) (ha : a*j+8*x ≤ p*j) :
    a ≤ q*(1-x) := by
  have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) h.length
  have hq : q*(j:ℝ) = p*j-4*x := by rw [h.slope,sub_mul,div_mul_cancel₀ _ hj.ne']
  have hq' : q*j ≤ 1/2 := by linarith [h.width,h.endpt]
  apply le_of_mul_le_mul_right _ hj
  linarith only [hq,ha,mul_le_mul_of_nonneg_right hq' h.width,h.width]

theorem Flatten.limits (h : Flatten j p x q) (hi : i < j) :
    0 ≤ line 1 p i ∧ 0 ≤ line (1-x) q i ∧ line (1-x) q i ≤ 1 := by
  obtain ⟨h₁,h₂,_,h₄⟩ := h.natural
  have hc : (i:ℝ)*p ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) h.base).trans
      ((mul_comm _ _).le.trans h.endpt)
  have hd := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) i)).trans hc
  unfold line
  exact ⟨by linarith,by linarith,by linarith [h.width,show 0 ≤ (i:ℝ)*q by positivity]⟩

theorem Flatten.pair (h : Flatten j p x q) (hk : i+s+1 = j) :
    line 1 p i * line 1 p s ≤ line (1-x) q i * line (1-x) q s := by
  obtain ⟨h₁,h₂,_,_⟩ := h.natural
  have h₃ : (2:ℝ) ≤ j := by exact_mod_cast h.length
  have h₄ : (i:ℝ)+s+1 = j := by exact_mod_cast hk
  have ht : 2*x ≤ (p-q)*(i+s) := by
    have hz : 0 < (j:ℝ) := by linarith
    apply le_of_mul_le_mul_right _ hz
    have hq : (p-q)*j = 4*x := by rw [h.slope,sub_sub_cancel,div_mul_cancel₀ _ hz.ne']
    linarith only [congrArg (· * ((i:ℝ)+s)) hq,mul_le_mul_of_nonneg_left h₃ h.width,
      congrArg (· * x) h₄]
  have hL := add_nonneg (h.limits (show i < j by omega)).1 (h.limits (show s < j by omega)).1
  have hU : line 1 p i+line 1 p s ≤ line (1-x) q i+line (1-x) q s := by
    unfold line
    linarith
  have hu := pow_le_pow_left₀ hL hU 2
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (sq_nonneg ((i:ℝ)-s))
  unfold line at hu ⊢
  linarith only [hu,hv]

theorem Flatten.smooth (h : Flatten j p x q) :
    envelope 1 p j ≤ envelope (1-x) q j := by
  apply le_of_sq_le_sq (b:=envelope (1-x) q j) _ (prod_nonneg fun _ hi => (h.limits (mem_range.mp hi)).2.1)
  have he (a b : ℝ) : envelope a b j ^ 2 =
      ∏ i ∈ range j, line a b i * line a b (j-1-i) := by
    rw [prod_mul_distrib,prod_range_reflect,sq,envelope]
  rw [he,he]
  refine prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have hu := mem_range.mp hi
    exact mul_nonneg (h.limits hu).1 (h.limits (by omega : j-1-i < j)).1
  have := mem_range.mp hi
  exact h.pair (by omega)

end
end Typical.Survival
