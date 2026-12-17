import OrdinaryMass

/-!
# Passing from ordinary templates to all local assignments

The only requirement on assignments outside the ordinary representation
is an upper bound on their total count. They retain no proxy labels.
-/
namespace Robust.Design
open Finset Mixing
open scoped Classical
noncomputable section
variable {X : Type} {r d w g : ℕ} {P : Side X (Core r d g)} {A : ℝ}

def damage (w : ℕ) := Real.exp (-((w:ℝ)^2) - w)

structure Realization (P : Side X (Core r d g)) (w : ℕ) (A : ℝ) : Prop extends P.Base w where
  nonneg : 0 ≤ A
  norm : P.norm = A*normalization r d g w
  dominates : ∀ f : Finset (Core r d g) → ℝ, (∀ a, 0 ≤ f a) →
    (∑ x ∈ P.base, f (P.proxy x)) ≤
      A*(∑ z ∈ plans r d w, ∑ y : Word r g w, f (active z y)) + P.norm*damage w*f ∅

theorem zero_cost (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) :
    damage w * wordCost w D t ∅ = Real.exp (-(w:ℝ)) := by
  rw [damage,wordCost,← Real.exp_add]
  simp [hits]
  ring

theorem budget_error {β : ℝ} (_h : 0 ≤ β) (h' : β ≤ 1) (w : ℕ) :
    Real.exp (5-β/2*w) + Real.exp (-(w:ℝ)) ≤ Real.exp (6-β/2*w) := by
  have ht : Real.exp (-(w:ℝ)) ≤ Real.exp (5-β/2*w) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) w),Nat.cast_nonneg (α:=ℝ) w])
  have he := Real.exp_one_gt_two
  rw [show 6-β/2*w = 1+(5-β/2*w) by ring,Real.exp_add]
  linarith only [ht,mul_le_mul_of_nonneg_right he.le (Real.exp_pos (5-β/2*w)).le]

theorem Realization.transfer (h : Realization P w A) {D : Finset (Core r d g)}
    {t β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (ht : (∑ z ∈ plans r d w, ∑ x : Word r g w, wordCost w D t (active z x)) ≤
      Real.exp (5-β/2*w)*normalization r d g w) :
    ∑ x ∈ P.base, wordCost w D t (P.proxy x) ≤ Real.exp (6-β/2*w)*P.norm := by
  refine (h.dominates (wordCost w D t) (fun _ => (Real.exp_pos _).le)).trans ?_
  rw [mul_assoc P.norm,zero_cost]
  have hh := mul_le_mul_of_nonneg_right (budget_error hβ hβ' w) P.norm_nn
  have ha := mul_le_mul_of_nonneg_left ht h.nonneg
  rw [mul_left_comm,h.norm.symm] at ha
  linarith only [ha,hh]

theorem portion_bounds {S : Type} [Fintype S] (D : Finset S) :
    0 ≤ Side.portion D ∧ Side.portion D ≤ 1 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ D)
  unfold Side.portion size
  exact ⟨by positivity,div_le_one_of_le₀ h (by positivity)⟩

theorem Realization.block (h : Realization P w A) (h₀ : Room r g w)
    (hr : 0 < r) (hd : 18*rank r w ≤ d) :
    P.Block w (6/(w:ℝ)) := by
  have hw := Nat.cast_pos (α:=ℝ) |>.mpr h₀.wp
  refine ⟨h.toBase,?_,?_⟩
  · intro y hy
    have hs : (P.proxy y).card ≤ w := by exact_mod_cast h.cap _ hy
    have ht : (∑ z ∈ plans r d w, ∑ x : Word r g w, wordCost w (P.proxy y) w (active z x)) ≤
        Real.exp (5-(0:ℝ)/2*w)*normalization r d g w := by
      refine (collision h₀ hr hs).trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · apply Real.exp_le_exp.mpr
        norm_num
      unfold normalization size
      positivity
    have hu := h.transfer le_rfl zero_le_one ht
    simpa only [Side.matchWeight,Side.weight,one_mul,← Real.exp_add,wordCost,
      div_mul_cancel₀ _ hw.ne',zero_div,zero_mul,sub_zero] using hu
  intro D
  obtain ⟨h₁,h₂⟩ := portion_bounds D
  have hu := h.transfer h₁ h₂ (ordinary h₀ hr hd D)
  simpa only [Side.damp,Side.weight,one_mul,← Real.exp_add,wordCost,neg_one_mul,
    sub_mul,div_mul_cancel₀ _ hw.ne'] using hu

end
end Robust.Design
