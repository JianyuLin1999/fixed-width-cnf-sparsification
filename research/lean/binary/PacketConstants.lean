import PacketDirections

/-!
# Rounding the number of disjoint folded windows
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

def spanSize (K : ℕ) := 2+K*degreeCount K
def divisor (K : ℕ) := (K+1)*spanSize K
def cutoff (p K : ℕ) := p / divisor K
def rows (p K : ℕ) := cutoff p K * spanSize K
def factor (K : ℕ) := (2*divisor K)^(K+1)
def halfDirections (K t : ℕ) := 2*factor K*K*(2^(K+1)*(2*t))+1
def colors (K C t : ℕ) := t*(K*C)*(2*C)+1

theorem rounding (hk : 0 < K) (hp : divisor K ≤ p) :
    2 ≤ rows p K ∧ K*rows p K ≤ p-1 ∧
    cutoff p K + K*(cutoff p K * degreeCount K) < rows p K ∧
    cutoff p K < p-1 ∧ p^(K+1) ≤ factor K*(cutoff p K)^(K+1) := by
  have hv : 2 ≤ spanSize K := Nat.le_add_right ..
  have hv' : 0 < divisor K := Nat.mul_pos (by omega) (by omega : 0 < spanSize K)
  have hu : 1 ≤ cutoff p K := Nat.div_pos hp hv'
  have h₁ : 2 ≤ rows p K :=
    hv.trans (Nat.le_mul_of_pos_left _ hu)
  have h₂ : (K+1)*rows p K ≤ p := by
    have he : (K+1)*rows p K = cutoff p K * divisor K := by unfold rows divisor; ring
    rw [he]
    exact Nat.div_mul_le_self p _
  have h₃ : rows p K ≤ p := (Nat.le_mul_of_pos_left _ (by omega : 0 < K+1)).trans h₂
  refine ⟨h₁,?_,?_,?_,?_⟩
  · rw [add_mul,one_mul] at h₂
    omega
  · unfold rows spanSize
    nlinarith only [hu]
  · have h₄ := Nat.mul_le_mul_left (cutoff p K) hv
    change cutoff p K * 2 ≤ rows p K at h₄
    rw [add_mul,one_mul] at h₂
    have := Nat.le_mul_of_pos_left (rows p K) hk
    omega
  · rw [factor,← mul_pow]
    apply Nat.pow_le_pow_left
    have h₄ := Nat.lt_mul_div_succ p hv'
    change p < divisor K*(cutoff p K+1) at h₄
    have h₅ := Nat.mul_le_mul_left (divisor K) hu
    nlinarith only [h₄,h₅]


end
end Flagship.Folded
