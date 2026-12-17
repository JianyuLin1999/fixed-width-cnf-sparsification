import LetterBudget

/-!
# The two local test bounds on ordinary templates

All partial words are included. The full words provide the normalizing
count. Each of the ordinary bounds loses at most exp(5) per block.
-/
namespace Robust.Design
open Finset Mixing
open scoped Classical
noncomputable section
variable {r d w g : ℕ} {D : Finset (Core r d g)}

def normalization (r d g w : ℕ) := ((plans r d w).card:ℝ)*size (Digit r g)^w

theorem collision (h : Room r g w) (hr : 0 < r) (hd : D.card ≤ w) :
    (∑ z ∈ plans r d w, ∑ x : Word r g w, wordCost w D w (active z x)) ≤
      Real.exp 1 * normalization r d g w := by
  have hs (z) (hz : z ∈ plans r d w) :
      (∑ x : Word r g w, wordCost w D w (active z x)) ≤
        Real.exp 1 * size (Digit r g)^w := by
    rw [words_sum (plan_inj hr hz)]
    apply le_trans _ h.power
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (fun i _ => letter_pos w D w (z i)) (fun i _ => h.collision hd (z i))
  apply (sum_le_sum hs).trans
  rw [sum_const,nsmul_eq_mul,normalization]
  exact le_of_eq (by ring)

theorem slack_size (w : ℕ) : (w:ℝ)*Mixing.slack w ≤ 4 := by
  have hw : (w:ℝ) ≤ (2:ℝ)^w := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [Mixing.slack]
  have h := (div_le_one (by positivity : 0 < (2:ℝ)^w)).mpr hw
  rw [div_eq_mul_one_div] at h
  linarith only [h]

theorem ordinary (h : Room r g w) (hr : 0 < r) (hd : 18*rank r w ≤ d)
    (D : Finset (Core r d g)) :
    (∑ z ∈ plans r d w, ∑ x : Word r g w, wordCost w D (-1) (active z x)) ≤
      Real.exp (5-Side.portion D/2*w)*normalization r d g w := by
  let f := fun b => letterSum w D (-1) b / scale r g w
  have ht := h.scale_pos
  have hf : UnitWeight f := by
    intro b
    refine ⟨div_nonneg (letter_pos _ _ _ _) ht.le,(div_le_one ht).mpr ?_⟩
    exact (h.hit D b).trans (sub_le_self _ (by positivity))
  have hh (z) (hz : z ∈ plans r d w) :
      (∑ x : Word r g w, wordCost w D (-1) (active z x)) =
        scale r g w ^ w * ∏ i, f (z i) := by
    rw [words_sum (plan_inj hr hz)]
    simp only [f,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [sum_congr rfl hh,← mul_sum]
  have h₁ := plan_moment hd h.wp hf (by unfold Side.portion size; positivity)
    (h.mean (tag_pos (dim_pos hd) r) D)
  have h₃ : 0 ≤ ∑ z ∈ plans r d w, ∏ i, f (z i) :=
    sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => (hf _).1))
  have h₄ := h.digit_pos
  apply (mul_le_mul h.power h₁ h₃ (by positivity)).trans
  rw [normalization]
  have h₅ : Real.exp 1 * Real.exp ((w:ℝ)*(Mixing.slack w-Side.portion D/2)) ≤
      Real.exp (5-Side.portion D/2*w) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [slack_size w]
  linarith only [mul_le_mul_of_nonneg_right h₅
    (by positivity : 0 ≤ ((plans r d w).card:ℝ)*size (Digit r g)^w)]

end
end Robust.Design
