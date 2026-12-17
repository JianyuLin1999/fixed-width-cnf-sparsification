import TaggedBlocks

/-!
# Exponentially tilted local estimates multiply over blocks
-/
namespace Robust.Side
open Finset
open scoped Classical
noncomputable section
variable {X I L : Type} [Fintype I] {P : Side X L} {q m w ε : ℝ}

def damp (P : Side X L) (q m : ℝ) (D : Finset L) (x : X) :=
  P.weight q m x * Real.exp (-hits (P.proxy x) D)

theorem weight_prod (P : Side X L) (he : q*(size I*w) = w)
    (x : I → X) : (P.product I).weight q (size I*w) x = ∏ i, P.weight 1 w (x i) := by
  simp only [weight,product,tagged_card,he,one_mul]
  rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,size]

theorem match_prod (P : Side X L) (he : q*(size I*w) = w)
    (x y : I → X) :
    (P.product I).matchWeight q (size I*w) x y = ∏ i, P.matchWeight 1 w (x i) (y i) := by
  simp only [matchWeight,weight_prod P he,he,one_mul,prod_mul_distrib]
  rw [← Real.exp_sum,← mul_sum]
  simp only [product,tagged_hits,tagged_rows]

theorem damp_prod (P : Side X L) (he : q*(size I*w) = w)
    (D : Finset (I × L)) (x : I → X) :
    (P.product I).damp q (size I*w) D x = ∏ i, P.damp 1 w (rows D i) (x i) := by
  simp only [damp,weight_prod P he,prod_mul_distrib]
  rw [← Real.exp_sum,sum_neg_distrib]
  simp only [product,tagged_hits]

def portion (D : Finset L) [Fintype L] := (D.card:ℝ) / size L

structure Block [Fintype L] (P : Side X L) (w ε : ℝ) : Prop extends P.Base w where
  moment : ∀ y ∈ P.base,
    ∑ x ∈ P.base, P.matchWeight 1 w x y ≤ Real.exp (ε*w)*P.norm
  density : ∀ D : Finset L,
    ∑ x ∈ P.base, P.damp 1 w D x ≤ Real.exp ((ε-portion D/2)*w)*P.norm

theorem inverse (ht : 0 < size I) (w : ℝ) : (size I)⁻¹ * (size I*w) = w := by
  rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]

variable [Fintype L]

theorem Block.regular (h : P.Block w ε) (hw : 0 ≤ w) (I : Type) [Fintype I] [Nonempty I] :
    (P.product I).Regular (size I)⁻¹ (size I*w) (Real.exp (ε*(size I*w))) := by
  have hi := size_pos I
  apply regular_of_overlap (h.toBase.product I) (by positivity) (by positivity)
  intro y hy
  simp_rw [match_prod P (inverse hi _)]
  rw [sum_prod P (fun i x => P.matchWeight 1 w x (y i))]
  apply (prod_le_prod (s:=univ)
    (fun i _ => sum_nonneg (fun x _ => (P.match_pos 1 w x (y i)).le))
    (fun i _ => h.moment (y i) (base_prod.mp hy i))).trans
  rw [prod_const,card_univ,mul_pow,← Real.exp_nat_mul,norm_prod,size]
  exact le_of_eq (by ring_nf)

omit [Fintype L] in
theorem damp_pos (P : Side X L) (q m : ℝ) (D : Finset L) (x : X) :
    0 < P.damp q m D x := mul_pos (P.weight_pos _ _ _) (Real.exp_pos _)

theorem Block.damp_all (h : P.Block w ε) (D : Finset (I × L)) (hi : 0 < size I) :
    (∑ x ∈ (P.product I).base, (P.product I).damp (size I)⁻¹ (size I*w) D x) ≤
      Real.exp ((ε*size I - (D.card:ℝ)/size L/2)*w) * (P.product I).norm := by
  simp_rw [damp_prod P (inverse hi _)]
  rw [sum_prod P (fun i x => P.damp 1 w (rows D i) x)]
  refine (prod_le_prod (s:=univ)
    (fun i _ => sum_nonneg (fun x _ => (P.damp_pos 1 w (rows D i) x).le))
    (fun i _ => h.density (rows D i))).trans ?_
  simp only [prod_mul_distrib,prod_const,card_univ,norm_prod,← Real.exp_sum,← sum_mul,
    sum_sub_distrib,portion,← sum_div,rows_card,sum_const,nsmul_eq_mul,size]
  exact le_of_eq (by ring_nf)

end
end Robust.Side
