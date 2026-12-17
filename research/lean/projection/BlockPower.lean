import ProductEnergy

/-!
# Dense-hit estimates for the product before coupling the two sides
-/
namespace Robust.Side
open Finset
open scoped Classical
noncomputable section
variable {X I L : Type} [Fintype I] [Fintype L] {P : Side X L} {q m w ε ρ η : ℝ}

omit [Fintype L] in
theorem few_damped (P : Side X L) (q m η : ℝ) (D : Finset L) :
    (∑ x ∈ P.base with hits (P.proxy x) D ≤ η, P.weight q m x) ≤
      Real.exp η * ∑ x ∈ P.base, P.damp q m D x := by
  rw [mul_sum]
  refine le_trans (b:=∑ x ∈ P.base with hits (P.proxy x) D ≤ η,
    Real.exp η*P.damp q m D x) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (P.damp_pos _ _ _ _).le))
  refine sum_le_sum fun x hx => ?_
  rw [damp,mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right (P.weight_pos _ _ _).le (Real.one_le_exp (by
    linarith only [(mem_filter.mp hx).2]))

theorem Block.covers [Nonempty I] [Nonempty L] (h : P.Block w ε) (hw : 0 ≤ w)
    (hε : ε ≤ ρ/8) :
    (P.product I).Covers (size I)⁻¹ (size I*w)
      (Real.exp (-(ρ/4)*(size I*w))) ρ (ρ/8*(size I*w)) := by
  intro D hd
  have hi := size_pos I
  have hl := size_pos L
  have ht : ρ*size I ≤ (D.card:ℝ)/size L := by
    apply (le_div_iff₀ hl).mpr
    rw [mul_assoc,← size_prod]
    exact (lt_of_not_ge hd).le
  refine (few_damped _ _ _ _ D).trans
    ((mul_le_mul_of_nonneg_left (h.damp_all D hi) (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nn _)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht hw,
    mul_le_mul_of_nonneg_right hε (mul_nonneg hi.le hw)]

end
end Robust.Side

namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X Y L R I : Type} [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]
  [Fintype R] [Nonempty R] {P : Side X L} {Q : Side Y R} {w ε : ℝ} {u : Test}

theorem local_of_blocks (hp : P.Block w ε) (hq : Q.Block w ε) (hw : 0 ≤ w)
    (hε : ε ≤ u.ρ/8) (hη : u.η = u.ρ/8*(size I*w))
    (hl : 128*Real.exp (ε*(size I*w))^7*Real.exp (-(u.ρ/4)*(size I*w)) ≤ u.β^2) :
    Local (P.product I) (Q.product I) (size I)⁻¹ (size I*w) (Real.exp (ε*(size I*w)))
      (Real.exp (-(u.ρ/4)*(size I*w))) u :=
  ⟨Real.exp_pos _,(Real.exp_pos _).le,hl,hp.regular hw I,hq.regular hw I,by
    rw [hη]; exact hp.covers hw hε,by rw [hη]; exact hq.covers hw hε⟩

end
end Robust
