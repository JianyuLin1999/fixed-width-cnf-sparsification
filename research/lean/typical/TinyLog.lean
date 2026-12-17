import TinyControl

/-!
# Proportional logarithmic accuracy including the empty deletion set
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
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


theorem tiny_log (he : 0 ≤ e) (he' : e ≤ 1/32) (hx : 0 ≤ x) (hx' : x ≤ e)
    (hl : 1-(1+8*e)*x ≤ y) (hu : y ≤ Real.exp (-((1-8*e)*x))) :
    0 < y ∧ -((1+16*e)*x) ≤ Real.log y ∧ Real.log y ≤ -((1-8*e)*x) := by
  let z := (1+8*e)*x
  have hz : 0 ≤ z := by unfold z; positivity
  have hs : z ≤ 2*x := mul_le_mul_of_nonneg_right (by linarith) hx
  have hw : 0 < 1-z := by linarith
  have hh : 0 < y := hw.trans_le hl
  have ht := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hw)
  rw [Real.log_div one_ne_zero hw.ne',Real.log_one] at ht
  have hp : 1/(1-z) ≤ 1+z+2*z^2 := by
    rw [div_le_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_left (by linarith : z ≤ 1/2) (sq_nonneg z)]
  refine ⟨hh,?_,(Real.log_le_log hh hu).trans_eq (Real.log_exp _)⟩
  apply le_trans _ (Real.log_le_log hw hl)
  have h₀ := pow_le_pow_left₀ hz hs 2
  unfold z at *
  linarith only [ht,hp,h₀,mul_le_mul_of_nonneg_right hx' hx]

theorem Precise.tiny_log (hp : Precise 2 j Z H) (hz : 256 ≤ Z) (hj : 2 ≤ j)
    (hn : 0 < n) (he : (layer j H).Nonempty) (he' : Z⁻¹ ≤ e) (he'' : e ≤ 1/32)
    (hm : available n m*j^2 ≤ e) (ht : available n m*j ≤ 1/2) :
    0 < survivor H j m ∧
      |Real.log (survivor H j m) - Real.log (envelope 1 (available n m) j)| ≤
        24*e*(available n m*j^2) := by
  have hz' : 0 < Z := by linarith
  have hc : 0 ≤ e := le_trans (by positivity) he'
  have hm' : 0 ≤ available n m := by unfold available; positivity
  obtain ⟨h₁,h₂⟩ := mean_small hm' j
  have h₃ := hp.sparse_lower hz hn he m
  rw [←count_identity] at h₃
  obtain ⟨hl,hy⟩ := mean_limits hm' ht
  have h₄ := hp.sparse_upper hz hj hn he m
  have h (y : ℝ) := Typical.Survival.tiny_log (y:=y) hc he'' h₁ (h₂.trans hm)
  obtain ⟨h₀,hr,hs⟩ := h _ (le_trans (by nlinarith) h₃) (h₄.trans (Real.exp_le_exp.mpr (by nlinarith)))
  obtain ⟨_,ha,hb⟩ := h _ (le_trans (by nlinarith) hl) (hy.trans (Real.exp_le_exp.mpr (by nlinarith)))
  exact ⟨h₀,abs_le.mpr (by constructor <;> linarith only [ha,hb,hr,hs,
    mul_le_mul_of_nonneg_left h₂ hc])⟩

end
end Typical.Survival
