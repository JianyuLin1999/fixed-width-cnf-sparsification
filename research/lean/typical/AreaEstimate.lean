import RelativeControl

/-!
# The elementary area law for the birthday product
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


def primitive (x : ℝ) := x+(1-x)*Real.log (1-x)
def area (x : ℝ) := primitive x / x

theorem two_slopes (hx : x < 1) (hy : y < 1) :
    -(y-x)*Real.log (1-x) ≤ primitive y - primitive x ∧
      primitive y - primitive x ≤ -(y-x)*Real.log (1-y) := by
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx' hy')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hx'.ne' hy'.ne',le_sub_iff_add_le,le_div_iff₀ hy'] at h₁
  rw [Real.log_div hy'.ne' hx'.ne',le_sub_iff_add_le,le_div_iff₀ hx'] at h₂
  unfold primitive
  constructor <;> linarith only [h₁,h₂]

theorem strip (hp : 0 ≤ p) (hu : p*j ≤ 1/2) :
    -p*Real.log (envelope 1 p j) ≤ primitive (p*j) ∧
    primitive (p*j) ≤ -p*Real.log (envelope 1 p j) - p*Real.log (1-p*j) := by
  induction j with
  | zero => simp [envelope,primitive]
  | succ j ih =>
    rw [Nat.cast_succ] at *
    have hh : p*j ≤ 1/2 := by linarith
    obtain ⟨h₁,h₂⟩ := ih hh
    obtain ⟨h₃,h₄⟩ := two_slopes (show p*j < 1 by linarith)
      (show p*((j:ℝ)+1) < 1 by linarith)
    have he := (Real.exp_pos _).trans_le (envelope_floor hp hh)
    have hw : 0 < 1-p*j := by linarith
    have hg : envelope 1 p (j+1) = envelope 1 p j*(1-p*j) := by
      rw [envelope,prod_range_succ,line,envelope,mul_comm p]
    rw [hg,Real.log_mul he.ne' hw.ne']
    constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem area_bound (hp : 0 ≤ p) (hu : p*j ≤ 1/2) :
    |Real.log (envelope 1 p j) + j*area (p*j)| ≤ 2*(p*j) := by
  by_cases hz : j = 0
  · subst j; simp [envelope]
  rcases hp.eq_or_lt with h|h
  · subst p; simp [area,envelope,line]
  have hj : (0:ℝ) < j := by positivity
  have he : j*area (p*j) = primitive (p*j)/p := by unfold area; field_simp
  have hx : 0 < 1-p*j := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < 1/(1-p*j) by positivity)
  rw [Real.log_div (by norm_num) hx.ne',Real.log_one] at ht
  have hb : 1/(1-p*j) ≤ 1+2*(p*j) :=
    (div_le_iff₀ hx).mpr (by nlinarith [mul_nonneg (mul_nonneg h.le hj.le) (sub_nonneg.mpr hu)])
  obtain ⟨h₁,h₂⟩ := strip hp hu
  rw [he,abs_le]
  have h₃ := (le_div_iff₀ h).mpr (show -Real.log (envelope 1 p j)*p ≤ primitive (p*j) by
    linarith only [h₁])
  have h₄ := (div_le_iff₀ h).mpr (show primitive (p*j) ≤
    (-Real.log (envelope 1 p j)-Real.log (1-p*j))*p by linarith only [h₂])
  constructor <;> linarith [mul_pos h hj]

end
end Typical.Survival
