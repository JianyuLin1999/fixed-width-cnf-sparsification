import BlockSigned

/-!
# The sharp scalar for width k and a uniform truth assignment
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

variable {L M K : Graph (Lit V)} {P' Q' R' : Finset (Lit V)}
variable {c' g' f' : Finset (Lit V) → ℝ}

def scalar (k : ℕ) := activity (1/2) k

def countSat (L : Graph (Lit V)) (W : Finset V) :=
  (W.powerset.filter fun Y => Satisfies L (assign Y)).card

omit [DecidableEq V] in
theorem fair_bias (V : Type*) : bias (V:=V) (fun _ => 1/2) = (fun _ => 1/2) := by
  funext l
  cases l.2 <;> norm_num [bias]

theorem half_weight (hs : Y ⊆ W) : weight (fun _ => 1/2) W Y = 1/2^W.card := by
  have he : Y.card + (W \ Y).card = W.card := by
    rw [card_sdiff_of_subset hs]
    have := card_le_card hs
    omega
  simp only [weight,prod_const,show 1-(1/2:ℝ) = 1/2 by norm_num]
  rw [←pow_add,he,div_pow,one_pow]

theorem proportion (L : Graph (Lit V)) (W : Finset V) :
    probSat L W (fun _ => 1/2) = (countSat L W : ℝ)/2^W.card := by
  rw [probSat,mean]
  refine Eq.trans (sum_congr rfl (g:=fun Y => if Satisfies L (assign Y) then
    (1:ℝ)/2^W.card else 0) fun Y hY => ?_) ?_
  · simp only [half_weight (mem_powerset.mp hY),mul_ite,mul_one,mul_zero]
  rw [←sum_filter,sum_const,nsmul_eq_mul,countSat]
  ring

/-- The sum runs over all consistent prime implicants using variables in W. -/
theorem fair (hL : ∀ E ∈ L, coherent E) (hr : ∀ E ∈ L, E.card ≤ k) (W : Finset V) :
    (∑ R ∈ primes L W, scalar k ^ R.card) ≤ (countSat L W : ℝ)/2^W.card := by
  have hp : Valid (V:=V) (fun _ => 1/2) := fun _ => by norm_num
  have hh := uniform (show (1/2:ℝ) ≤ 1 by norm_num) hr
  rw [←fair_bias] at hh
  simpa only [product,prod_const,scalar,proportion] using
    implicants hp (fun _ => activity_nn (by norm_num) (by norm_num) k) hh hL W

end
end Flagship.Containers.Routing.Transversal
