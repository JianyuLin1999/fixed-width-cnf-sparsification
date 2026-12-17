import PivotAssemble

/-!
# A logarithmic list of residual sizes on the block lattice
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


theorem log_smaller (h : s ≤ n) : s.log2 ≤ n.log2 := by
  by_cases he : s = 0
  · simp [he]
  by_contra! hc
  have ht := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show n.log2 + 1 ≤ s.log2 from hc)
  exact (Nat.lt_log2_self (n:=n)).not_ge (ht.trans ((Nat.log2_self_le he).trans h))

theorem round_blocks (hb : 2 ≤ b) (hr : 2*b ≤ r) :
    ∃ i ≤ r.log2, ∃ j ≤ 4*b,
      j*2^i ≤ r ∧ r < b*(r - j*2^i) ∧ b*(r - j*2^i) ≤ 2*r := by
  let i := (r/(2*b)).log2
  let w := 2^i
  have hw : 0 < w := by unfold w;positivity
  have hb' : 0 < 2*b := by omega
  have hv : 0 < r/(2*b) := (Nat.le_div_iff_mul_le hb').mpr (by omega)
  have h₁ : w*(2*b) ≤ r := (Nat.le_div_iff_mul_le hb').mp (Nat.log2_self_le hv.ne')
  have h₂ : r < w*2*(2*b) := (Nat.div_lt_iff_lt_mul hb').mp (by
    rw [←pow_succ];exact Nat.lt_log2_self)
  have ha : r/b < r := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    (by nlinarith)
  let t := r - (r/b + 1)
  let j := t / w
  have h₃ : j*w ≤ t := Nat.div_mul_le_self _ _
  have h₄ : t < j*w+w := by
    have := Nat.lt_mul_div_succ t hw
    rwa [mul_add,mul_one,mul_comm w] at this
  have hl : j ≤ 4*b := by
    apply Nat.le_of_mul_le_mul_right _ hw
    have hx : w*2*(2*b) = 4*b*w := by ring
    rw [←hx]
    exact (h₃.trans (Nat.sub_le ..)).trans h₂.le
  refine ⟨i,log_smaller (Nat.div_le_self ..),j,hl,h₃.trans (Nat.sub_le ..),?_,?_⟩
  · refine (Nat.lt_mul_div_succ r (by omega : 0 < b)).trans_le (Nat.mul_le_mul_left _ ?_)
    change r/b+1 ≤ r - j*w
    unfold t at h₃
    omega
  have he : r - j*w ≤ r/b + w := by
    unfold t at h₄
    generalize r/b = z at h₄ ⊢
    omega
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [mul_add]
  nlinarith [Nat.mul_div_le r b]

end
end Flagship.Containers.Routing.Universality.Pivot
