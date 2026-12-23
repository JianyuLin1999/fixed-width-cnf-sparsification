import SoftTest

/-!
# Allowing each part its own price and differential rate
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- The price may vary by part, and a single passing time suffices. -/
def Certified (H : Graph V) (W : Finset V) (q δ : ℝ) : Prop :=
  ∃ x a c, q ≤ x ∧ x ≤ 1 ∧ 0 < a ∧ a ≤ 1 ∧ δ ≤ c ∧ Pass H W x a c

theorem at_rate (hq : q ≤ x) (hu : x ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 t))
    (hf : ∀ a ∈ Set.Ioo 0 t, HasDerivAt f (g a) a)
    (hp : ∀ a ∈ Set.Ioo 0 t, Pass H W x a (g a))
    (h : δ*t ≤ f t - f 0) : Certified H W q δ := by
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope f g ht hc hf
  refine ⟨x,a,g a,hq,hu,ha.1,ha.2.le.trans ht',?_,hp a ha⟩
  rwa [he,sub_zero,le_div_iff₀ ht]

theorem Certified.limited (h : Certified H W q δ) (hb : Based H W) (ht : Twin H)
    (hq : 0 < q) (hd : 0 < δ) : Limited H q (odds 1 / δ) := by
  obtain ⟨x,a,c,hx,hu,ha,ha',hc,h⟩ := h
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hw' : odds a ≤ odds 1 := sub_le_sub (Real.exp_le_exp.mpr ha') le_rfl
  have hp := hq.trans_le hx
  intro E he C k hC
  have hh := h E (hb E he).2
  rw [ht.pivot he] at hh
  have h₁ := neighbors hb ht he hp hu hw hC
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hx k)
    (Nat.cast_nonneg (α:=ℝ) C.card)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  refine (mul_le_mul (h₂.trans h₁) hc hd.le (le_trans (by positivity) h₁)).trans ?_
  rw [mul_right_comm,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh hw.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hw.le hu).trans hw')
    (Nat.cast_nonneg _)

end
end Flagship.Containers.Routing.Soft.Families
