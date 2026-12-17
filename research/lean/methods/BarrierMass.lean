import BarrierRemain

/-!
# The numerator at the empty prefix and a bound for the mean loss
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def total (H : Graph V) (W : Finset V) (a t p : ℝ) :=
  op W (odds a) (score H W t p)

def left (H : Graph V) (W : Finset V) (a t p M q : ℝ) (s : ℕ) :=
  op W (odds a) (fun X => score H W t p X * charge H W X t p M q s)

def right (H : Graph V) (W : Finset V) (a t p : ℝ) :=
  op W (odds a) (fun X => score H W t p X * debt H W t p X)

theorem main_mass (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1)
    (hq : 0 < q) (hc : 2*q*W.card ≤ M) (ha : 0 ≤ a) :
    base W p t * ((W.card.choose k:ℝ)*q^k) ≤ left (family W D k s) (W ∪ D) a t p M q s := by
  apply le_trans (mul_le_mul (floor g hD) (left_cost g hD hq hc)
    (by positivity) ((base_pos _ _ _).le.trans (floor g hD)))
  rw [left,op]
  apply le_trans _ (single_le_sum (f:=fun X => odds a^X.card *
      (score (family W D k s) (W ∪ D) t p X *
        charge (family W D k s) (W ∪ D) X t p M q s)) ?_ (mem_powerset.mpr (empty_subset _)))
  · simp
  intro X _
  apply mul_nonneg (pow_nonneg (odds_nonneg ha) _)
  apply mul_nonneg (val_nn g.positive.le (by linarith [g.hp]) _ _ _)
  rw [charge]
  split
  · rw [bill_sum];exact sum_nonneg fun _ _ => by positivity
  · exact le_rfl

theorem lower_Z (ht : 0 ≤ t) (hl : Legal H X) (W : Finset V) :
    Real.exp (-(W.card*t)) ≤ Sprinkle.Z H W t X := by
  rw [Real.exp_neg,Real.exp_nat_mul,←one_div,Sprinkle.Z,law,op]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (single_le_sum (f:=fun Y => odds t ^ Y.card * okay H (X ∪ Y))
    ?_ (mem_powerset.mpr (empty_subset W)))
  · simp [okay,hl]
  intro Y _
  unfold okay
  split
  · exact mul_nonneg (pow_nonneg (odds_nonneg ht) _) zero_le_one
  · simp

theorem bounded_debt (hp : 0 < p) (ht : p/4 ≤ t) (hu : t ≤ p) (H : Graph V)
    (W X : Finset V) : debt H W t p X ≤ W.card * p := by
  by_cases hl : Legal H X
  · have hh := Real.log_le_log (Real.exp_pos _) (lower_Z (by linarith : 0 ≤ t) hl W)
    rw [Real.log_exp] at hh
    apply (loss_lower (by linarith) ht hl W).trans
    rw [Sprinkle.D]
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) W.card)]
  · rw [debt,lossAt,val_zero hl,Real.log_zero,neg_zero];positivity

theorem debt_mass (ha : 0 ≤ a) (hp : 0 < p) (ht : p/4 ≤ t) (hu : t ≤ p)
    (H : Graph V) (W : Finset V) :
    right H W a t p ≤ total H W a t p * (W.card * p) := by
  rw [right,op,total,op,sum_mul]
  apply sum_le_sum
  intro X _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (bounded_debt hp ht hu H W X)
    (weight_nn ha (by linarith) hp _ _ _)

end
end Flagship.Containers.Routing.RatioBound.Barrier
