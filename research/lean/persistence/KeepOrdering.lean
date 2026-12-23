import KeepLayerLaw

/-!
# Stochastic ordering of cardinality layers for independent Bernoulli trials
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

variable {L : Finset V → Prop}

def yes (L : Finset V → Prop) (R : Finset V) : ℝ := if L R then 1 else 0

omit [DecidableEq V] in
theorem yes_mass (L : Finset V → Prop) (q : V → ℝ) (W : Finset V) (j : ℕ) :
    faceMass L q W j = ∑ R ∈ W.powersetCard j, product q R * yes L R := by
  simp [faceMass,faces,sum_filter,yes,mul_ite]

theorem ordered (hl : closedUnder L) (hq : ∀ v, 0 ≤ q v) (W : Finset V) (j : ℕ) :
    faceMass L q W (j+1) * elementary q W j ≤
      elementary q W (j+1) * faceMass L q W j := by
  have ha := ticket_mean W j q (yes L) (fun _ => 1)
  have hb := ticket_mean W j q (fun _ => 1) (yes L)
  simp only [mul_one,one_mul] at ha hb
  rw [yes_mass,yes_mass,elementary,elementary,←ha,←hb,swap_total]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (Rounding.product_nn hq _) (Rounding.product_nn hq _)) (by positivity))
  by_cases h : L (insert a.2 a.1.2)
  · simp [yes,h,hl h (subset_insert ..)]
  rw [yes,if_neg h,yes]
  split <;> norm_num

omit [DecidableEq V] in
theorem elementary_pos (hq : ∀ v, 0 < q v) (hj : j ≤ W.card) : 0 < elementary q W j :=
  sum_pos (fun _ _ => prod_pos fun v _ => hq v) (powersetCard_nonempty.mpr hj)

theorem ordered_between (hl : closedUnder L) (hq : ∀ v, 0 < q v) (hm : m ≤ j)
    (hj : j ≤ W.card) :
    faceMass L q W j * elementary q W m ≤ elementary q W j * faceMass L q W m := by
  induction j, hm using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ j _ ih =>
    have hh : j ≤ W.card := by omega
    have h₀ := mul_le_mul_of_nonneg_right (ordered hl (fun v => (hq v).le) W j)
      (elementary_pos hq (show m ≤ W.card by omega)).le
    have h₁ := mul_le_mul_of_nonneg_left (ih hh) (elementary_pos hq hj).le
    apply le_of_mul_le_mul_left _ (elementary_pos hq hh)
    linarith only [h₀,h₁]

end
end Flagship.Containers.Routing.Persistence
