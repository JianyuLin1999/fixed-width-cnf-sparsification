import TreeRouting

/-!
# Loss reserved for the choice between branches
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

def slope (t : ℝ) (i : ℕ) := t/2 - 4*Real.log i

structure Scale (b t : ℝ) (r : ℕ) : Prop where
  pos : 1 ≤ b
  time : 0 < t
  depth : 32*Real.log r ≤ t
  slack : 4*b*r ≤ Real.exp (t/8)

theorem start (hb : 1 ≤ b) (hr : 1 ≤ r) (ht : 128 * Real.log (2*b*r) ≤ t) :
    Scale b t r := by
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₂ : (1:ℝ) < 2*b*r := by nlinarith
  have h₃ := Real.log_pos h₂
  have h₄ : 0 < (r:ℝ) := by linarith
  refine ⟨hb,by linarith,?_,?_⟩
  · have h₅ := Real.log_le_log h₄ (show (r:ℝ) ≤ 2*b*r by nlinarith)
    linarith
  have h₅ : 2*b*r ≤ Real.exp (t/16) :=
    (Real.log_le_iff_le_exp (by linarith)).mp (by linarith)
  have h₆ : 2 ≤ 2*b*r := by nlinarith
  have h₈ := mul_self_le_mul_self (show 0 ≤ 2*b*r by linarith) h₅
  rw [←Real.exp_add,show t/16+t/16=t/8 by ring] at h₈
  nlinarith

theorem Scale.reduce (h : Scale b t r) (hi : 0 < i) (hir : i ≤ r) : Scale b t i := by
  have hb := h.pos
  have hl := Real.log_le_log (show 0 < (i:ℝ) by positivity)
    (show (i:ℝ) ≤ r by exact_mod_cast hir)
  exact ⟨h.pos,h.time,by linarith [h.depth,h.time],
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hir) (by linarith)).trans h.slack⟩

theorem Scale.lower (h : Scale b t i) : t/4 ≤ slope t i := by
  unfold slope
  linarith [h.depth,h.time]

theorem slope_upper (hi : 0 < i) (t : ℝ) : slope t i ≤ t/2 :=
  sub_le_self _ (by have hh := Real.log_nonneg (Nat.one_le_cast.mpr hi : 1 ≤ (i:ℝ)); linarith)

theorem slope_mono (hi : 0 < i) (hir : i ≤ r) (t : ℝ) : slope t r ≤ slope t i := by
  unfold slope
  have hh := Real.log_le_log (show 0 < (i:ℝ) by positivity)
    (show (i:ℝ) ≤ r by exact_mod_cast hir)
  linarith

theorem slope_gap (hi : 0 < i) (hir : i < r) (t : ℝ) :
    4*(1/(r:ℝ)) ≤ slope t i - slope t r := by
  have h₁ : 0 < (i:ℝ) := by positivity
  have h₂ : 0 < (r:ℝ) := by exact_mod_cast (hi.trans hir)
  have h₃ : (i:ℝ)+1 ≤ r := by exact_mod_cast hir
  have h₄ := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at h₄
  unfold slope
  have hm : (i:ℝ)/r + 1/r ≤ 1 := by
    rw [←add_div,div_le_iff₀ h₂]
    linarith
  linarith

theorem Scale.small (h : Scale b t r) (hr : 0 < r) :
    b*t*Real.exp (-(t/2)) ≤ 1/(r:ℝ) := by
  have ht := h.time
  have hb := h.pos
  have h₁ : 4*b*r ≤ Real.exp (t/4) := h.slack.trans (Real.exp_le_exp.mpr (by linarith))
  have h₂ : t/4 ≤ Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
  have h₃ := mul_le_mul h₁ h₂ (by linarith) (Real.exp_pos _).le
  rw [←Real.exp_add,show t/4+t/4=t/2 by ring] at h₃
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)),Real.exp_neg]
  field_simp
  nlinarith

end
end Flagship.Containers.Routing.Reused
