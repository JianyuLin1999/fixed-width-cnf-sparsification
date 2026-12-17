import SplitShadows

/-!
# Two sampled incidences cut the cost of protecting an adaptive list
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def growth (h : ℕ) (a : ℝ) := 1+8*h/a
def initial (h : ℕ) (a : ℝ) : ℝ := 8*h^2*2^h/a^2

theorem growth_ge (h : ℕ) (ha : 0 < a) : 1 ≤ growth h a :=
  le_add_of_nonneg_right (by positivity)
theorem growth_pos (h : ℕ) (ha : 0 < a) : 0 < growth h a :=
  zero_lt_one.trans_le (growth_ge h ha)

theorem project_once (ha : Uniform A j) (hj : 1 ≤ j)
    (hf : Ranked (s+1) F) (hs : s+1 ≤ h) (hq : 0 < q) (hx : 0 < x) (hb : 0 < b)
    (hz : q*b = x*j) (hm : mass q F ≤ x*j) :
    ∃ G, Ranked s G ∧ mass q G ≤ (8*h/x)*mass q F ∧
       avg A (fun X => flag (¬protectedBy F G (2*b) X)) ≤ 2*Real.exp (-2*j) := by
  obtain ⟨G,hs',hg,hh⟩ := select_samples (tokens (upperFaces F)) Sigma.fst ha hj hq hb
  refine ⟨G,?_,hg.trans ?_,le_trans ?_ hh⟩
  · intro U hU
    obtain ⟨z,hz',rfl⟩ := mem_image.mp (hs' hU)
    have h := face_rank hf hz'
    exact ⟨h.1,Nat.le_of_succ_le_succ h.2⟩
  · have h := single_payment (hf.mono hs) (faces_sub F) hq.le
    apply le_of_mul_le_mul_left _ (mul_pos hq hb)
    conv_rhs => rw [hz]
    calc
      _ = (8*j)*(q*∑ z ∈ tokens (upperFaces F), q^z.1.card) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*(j:ℝ))).trans_eq
        (by field_simp)
  apply avg_mono
  intro X _
  by_cases h : shaded (tokens (upperFaces F)) Sigma.fst G b X
  · have he := add_atoms hf hq (hm.trans_eq hz.symm) X (G:=G) h
    rw [flag_no (not_not.mpr he)]
    exact flag_nn _
  rw [flag_yes h]
  exact flag_le _

theorem project_twice (ha : Uniform A j) (hj : 1 ≤ j)
    (hf : Ranked h F) (hc : Capped q F) (hq : 0 < q) (hq' : q ≤ 1)
    (hx : 0 < x) (hb : 0 < b) (hz : q*b = x*j) (hm : mass q F ≤ x*j) :
    ∃ G, Ranked (2*h) G ∧ mass q G ≤ initial h x * mass q F * (mass q F + 1) / j ∧
       avg A (fun X => flag (¬protectedBy F G (2*b) X)) ≤ 2*Real.exp (-2*j) := by
  let R := tokens (upperFaces F)
  obtain ⟨G,hs,hg,hh⟩ := select_samples (R ×ˢ R) doubleFace ha hj hq (pow_pos hb 2)
  refine ⟨G,?_,hg.trans ?_,le_trans ?_ hh⟩
  · intro U hU
    obtain ⟨⟨v,w⟩,hw,rfl⟩ := mem_image.mp (hs hU)
    obtain ⟨hv,hw'⟩ := mem_product.mp hw
    have h₁ := face_rank hf hv
    have h₂ := face_rank hf hw'
    exact ⟨h₁.1.trans_le (card_le_card subset_union_left),(card_union_le _ _).trans (by omega)⟩
  · have hpay := double_payment hf (faces_sub F) hc hq hq'
    have hy := mass_nn hq.le F
    have hp : 0 < (j:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hq hb) 2)
    conv_rhs => rw [hz]
    calc
      _ = (8*j)*(q^2*∑ p ∈ R ×ˢ R, q^(doubleFace p).card) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpay (by positivity : 0 ≤ 8*(j:ℝ))
      _ ≤ (8*(j:ℝ))*((h:ℝ)^2*mass q F*(2^h*(mass q F+1))) := by
        gcongr
        linarith only [le_mul_of_one_le_left hy (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=h))]
      _ = _ := by unfold initial; field_simp
  apply avg_mono
  intro X _
  by_cases h : shaded (R ×ˢ R) doubleFace G (b^2) X
  · have he := add_atoms hf hq (hm.trans_eq hz.symm) X (G:=G) (double_shaded hb h)
    rw [flag_no (not_not.mpr he)]
    exact flag_nn _
  rw [flag_yes h]
  exact flag_le _

end
end Typical.Survival
