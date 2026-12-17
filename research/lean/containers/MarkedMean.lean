import MarkedSwitch

/-!
# Entropy bound for the first moment under the blocking tilt
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def thinLinks (H : Graph V) (W : Finset V) (q x d : ℝ) : Prop :=
  ∀ Y, Legal H Y → q * (blocked H W Y).card ≤ x+d*Y.card

theorem empty_weight (hq : 0 ≤ q) (hb : Based H W) (hp : 0 ≤ p) :
    1 ≤ ∑ X ∈ inputs H W, tilt H W p q X := by
  have he : ∅ ∈ inputs H W := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hb.empty_ok⟩
  have hz : 1 ≤ tilt H W p q ∅ := by
    simp only [tilt,card_empty,pow_zero,one_mul]
    exact Real.one_le_exp_iff.mpr (by positivity)
  exact hz.trans (single_le_sum (f := tilt H W p q) (fun _ _ => tilt_nn hp) he)

theorem tilt_mgf (hp : 0 ≤ p) (H : Graph V) (W : Finset V) (q : ℝ) :
    (∑ X ∈ inputs H W, tilt H W p q X *
      Real.exp (X.card - q * (blocked H W X).card - 3*p*W.card)) ≤ 1 := by
  have he : 0 < Real.exp (3*p*W.card) := Real.exp_pos _
  apply le_of_mul_le_mul_right _ he
  rw [sum_mul, one_mul]
  have ub := released_cost (by positivity : 0 ≤ 3*p) le_rfl W
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset (Legal H) W.powerset)
    (f := fun X => (3*p)^X.card) (fun _ _ _ => by positivity)).trans ub)
  refine sum_le_sum fun X _ => ?_
  rw [tilt,mul_assoc, mul_assoc, ←Real.exp_add, ←Real.exp_add,
    show q * ((blocked H W X).card:ℝ) + (X.card - q * (blocked H W X).card - 3*p*W.card +
      3*p*W.card) = X.card * (1:ℝ) by ring,Real.exp_nat_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [Real.exp_one_lt_three]

theorem tilt_first (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : Based H W) :
    (∑ X ∈ inputs H W, tilt H W p q X * X.card) ≤
    ∑ X ∈ inputs H W, tilt H W p q X * (q * (blocked H W X).card + 3*p*W.card) := by
  apply sub_nonpos.mp
  apply nonpos_of_add_le_left (b := ∑ X ∈ inputs H W, tilt H W p q X)
  refine le_trans ?_ ((tilt_mgf hp H W q).trans (empty_weight hq hb hp))
  rw [←sum_sub_distrib,←sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have hi := tilt_nn (H := H) (W := W) (a := q) (Y := X) hp
  have ha := Real.add_one_le_exp
    ((X.card:ℝ) - q * (blocked H W X).card - 3*p*W.card)
  nlinarith [mul_le_mul_of_nonneg_left ha hi]

end
end Flagship.Containers.Routing
