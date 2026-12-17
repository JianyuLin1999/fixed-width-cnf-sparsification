import HeredityRare

/-!
# Logarithmic cost for the entire family at the original intensity
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a s δ b u c z M R : ℝ} {m k n r i h j d : ℕ}


theorem suppression (ht : 0 ≤ t) (hx : Legal H X)
    (hc : 0 < c) (hc' : c ≤ 1/8) (hM : 1 ≤ M)
    (hd : D H W t X - k*Real.log c ≤ M)
    (hR : 32*k*M ≤ R) (hl : 4*R*c*M ≤ 1) :
    D (rare H W X t c k) W t ∅ ≤ (1+4*R*c)*D H W t X := by
  have hm : 0 < M := by linarith
  have hr : 0 ≤ R := le_trans (by positivity) hR
  have hc₀ := Real.log_nonpos hc.le (by linarith)
  have hd' : D H W t X ≤ M := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) hc₀]
  have hn := D_nn ht hx W
  have hv := mul_le_mul_of_nonneg_left hM (show 0 ≤ 4*R*c by positivity)
  have hu := (Sprinkle.remove ht (minimal_rank H W X t c k).base H X).trans
    (total ht hx hc hc' hM hd hR (by linarith : R*c ≤ 1/2))
  have hw : 2*(R*c)*D H W t X ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left hd' (show 0 ≤ 4*R*c by positivity)]
  have hz := Z_pos ht hx W
  have hb := hu.trans ((mul_le_mul_of_nonneg_right hw hz.le).trans_eq (mul_comm _ _))
  rw [←trim_eq]
  refine (log_increment hz (by positivity) hb hu).trans_eq ?_
  unfold D
  ring

theorem cutoff_log (j : ℕ) : -Real.log (cutoff j) ≤ 4*(j:ℝ) := by
  rw [cutoff,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,one_div,Real.log_inv]
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)]

theorem at_scale (ht : 0 ≤ t) (hx : Legal H X) (hz : 32 ≤ z)
    (he : z=(2:ℝ)^j)
    (hd : 32*(k+1:ℝ)*(D H W t X+4*k*j+1) ≤ z) :
    D (rare H W X t (cutoff j) k) W t ∅ ≤ (1+1/(8*z))*D H W t X := by
  have hz' : 0 < z := by linarith
  have hc : cutoff j = 1/z^4 := by
    rw [he,cutoff,one_div,one_div,inv_pow,←pow_mul,Nat.mul_comm]
  have hu : 0 < cutoff j := by rw [hc];positivity
  have hc' : cutoff j ≤ 1/8 := by
    rw [hc]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith)
      (le_self_pow₀ (by linarith : 1 ≤ z) (by decide)))
  have hn := D_nn ht hx W
  let M := D H W t X+4*k*j+1
  have hm : 1 ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  have hd' : 32*(k:ℝ)*M ≤ z := by unfold M at *;linarith
  have hM : M ≤ z := by
    change 32*((k:ℝ)+1)*M ≤ z at hd
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ M by linarith)]
  have hh : 4*z*cutoff j ≤ 1/(8*z) := by
    rw [hc]
    field_simp
    nlinarith
  have hl : 4*z*cutoff j*M ≤ 1 := by
    refine (mul_le_mul hh hM (by linarith) (by positivity)).trans ?_
    field_simp
    linarith
  refine (suppression ht hx hu hc' hm ?_ hd' hl).trans
    (mul_le_mul_of_nonneg_right (by linarith) hn)
  unfold M
  linarith [mul_le_mul_of_nonneg_left (cutoff_log j) (Nat.cast_nonneg (α:=ℝ) k)]

end
end Flagship.Containers.Routing.Sprinkle.Heredity
