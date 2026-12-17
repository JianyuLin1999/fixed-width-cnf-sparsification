import BlockLetters

/-!
# Counting inactive letters and a prescribed set of active labels
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g : ℕ}

def weight (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (b : Tag r d) (x : Letter r g) :=
  Real.exp (w*(1-((atom b x).card:ℝ)) + t*hits (atom b x) D)

def letterSum (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (b : Tag r d) :=
  ∑ x, weight w D t b x

def wordCost (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (S : Finset (Core r d g)) :=
  Real.exp (w*((w:ℝ)-S.card) + t*hits S D)

theorem letter_pos (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (b : Tag r d) :
    0 ≤ letterSum w D t b := sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem letter_missing {x : Letter r g} (hx : x ∈ partials r g)
    (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (b : Tag r d) :
    weight w D t b x = Real.exp w := by
  simp [weight,hits,atom_empty b hx]

theorem letter_full (x : Digit r g) (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (b : Tag r d) :
    weight w D t b (lift x) = 1 + if x ∈ rows D b then Real.exp t - 1 else 0 := by
  have he {A : Type} (l : A) (D : Finset A) :
      hits {l} D = if l ∈ D then 1 else 0 := by
    by_cases h : l ∈ D <;> simp [hits,h]
  rw [weight,atom_lift,card_singleton,Nat.cast_one,he]
  by_cases h : (b,x) ∈ D
  · simp [h]
  simp [h]

theorem sum_formula (w : ℕ) (D : Finset (Core r d g)) (t : ℝ) (b : Tag r d) :
    letterSum w D t b = size (Digit r g) + (rows D b).card*(Real.exp t-1) +
      (partials r g).card*Real.exp w := by
  have h : ∑ x ∈ partials r g, weight w D t b x = (partials r g).card*Real.exp w := by
    rw [sum_congr rfl (fun x hx => letter_missing hx w D t b),sum_const,nsmul_eq_mul]
  rw [letterSum,← sum_add_sum_compl (complete r g)]
  change _ + (∑ x ∈ partials r g, weight w D t b x) = _
  rw [h,complete,sum_image lift_inj.injOn]
  simp_rw [letter_full]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,card_univ,size]

theorem word_formula {z : Plan r d w} (hz : Function.Injective z)
    (D : Finset (Core r d g)) (t : ℝ) (x : Word r g w) :
    wordCost w D t (active z x) = ∏ i, weight w D t (z i) (x i) := by
  simp only [wordCost,active_size hz,active_hits hz,weight,← Real.exp_sum,sum_add_distrib,
    ← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem words_sum {z : Plan r d w} (hz : Function.Injective z)
    (D : Finset (Core r d g)) (t : ℝ) :
    ∑ x : Word r g w, wordCost w D t (active z x) = ∏ i, letterSum w D t (z i) := by
  simp_rw [word_formula hz]
  exact (Fintype.prod_sum (fun i => weight w D t (z i))).symm

end
end Robust.Design
