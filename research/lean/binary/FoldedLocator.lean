import FoldedInterpolate
import FoldedOrbit

/-!
# Frobenius converts the interpolant to one univariate polynomial
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {E : Type*} [Field E] [Algebra (ZMod p) E] [CharP E p] {β : E}

def locator (β : E) (Q : Table p K u) : E[X] :=
    ∑ e, C (value β (Q e)) * X ^ exponent p e

omit [CharP E p] in
theorem locator_coeff (Q : Table p K u) (hu : u ≤ p) (e : Digits K u) :
    (locator β Q).coeff (exponent p e) = value β (Q e) := by
  rw [locator,finsetSum_coeff,sum_eq_single_of_mem e (mem_univ _)]
  · simp
  intro i _ hi
  rw [coeff_C_mul_X_pow,if_neg (fun h => hi (exponent_injective
    (Fact.out : p.Prime).pos hu h.symm))]

omit [CharP E p] in
theorem locator_degree (Q : Table p K u) (hu : u ≤ p) :
    (locator β Q).natDegree ≤ p^K-1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := exponent_lt hu i
  omega

theorem locator_inj (ha : IsPrimitiveRoot γ (p-1)) (hg : β^(p-1) = algebraMap (ZMod p) E γ)
    (hu : u < p-1) : Injective (locator β (p:=p) (K:=K) (u:=u)) := by
  intro Q R he
  funext e
  apply orbit_injective ha hg hu
  rw [←locator_coeff Q (by omega),←locator_coeff R (by omega),he]

theorem fold_to_root (hg : β^(p-1) = algebraMap (ZMod p) E γ)
    (Q : Table p K u) (f : Vec p d) :
    (pull γ Q f).eval₂ (algebraMap (ZMod p) E) β = (locator β Q).eval (value β f) := by
  let ι := algebraMap (ZMod p) E
  let g := eval₂RingHom ι β
  change g (pull γ Q f) = _
  rw [pull,map_sum,locator,eval_finsetSum]
  apply sum_congr rfl
  intro e _
  rw [map_mul,map_prod,eval_mul,eval_C,eval_pow,eval_X,←rewrite_product]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [map_pow,orbit_formula hg f]
  congr 1
  change eval₂ ι β _ = _
  rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
  rfl

end
end Flagship.Folded
