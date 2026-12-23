import SoftDensity

/-!
# The derivative counts losses on single insertions
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def flux (f : Finset V → ℝ) (W X : Finset V) :=
  ∑ v ∈ W, (wt f X - wt f (insert v X))

def speed (W : Finset V) (f : Finset V → ℝ) (a : ℝ) :=
  law W a (flux f W) / law W a (wt f)

theorem flux_eq (W : Finset V) (ha : 0 < a) (f : Finset V → ℝ) :
    law W a (flux f W) =
      W.card * law W a (wt f) -
        law W a (fun X => wt f X * countOn W X) / chance a := by
  unfold flux
  rw [tally, mul_div_cancel_left₀ _ (chance_pos ha).ne',
    law_sum W (fun v X => wt f X - wt f (insert v X))]
  simp only [split_mean,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem rate (W : Finset V) (ha : 0 < a) (f : Finset V → ℝ) :
    HasDerivAt (cost W f) (speed W f a) a := by
  have hp := positive W ha.le f
  have hx := ((op_rate ha W (wt f)).div ((Real.hasDerivAt_exp a).fun_pow W.card)
    (by positivity)).log hp.ne'
  unfold cost speed
  rw [flux_eq W ha]
  convert hx.neg using 1 <;> try rfl
  have he : (W.card:ℝ) * Real.exp a ^ (W.card-1) * Real.exp a =
      W.card * Real.exp a ^ W.card := by
    rcases Nat.eq_zero_or_pos W.card with h|h
    · simp [h]
    rw [mul_assoc,←pow_succ,Nat.sub_add_cancel h]
  rw [he]
  have hc := chance_pos ha
  unfold law at hp ⊢
  simp only [Pi.div_apply]
  have hz := (div_pos_iff_of_pos_right (pow_pos (Real.exp_pos a) W.card)).mp hp
  field_simp
  ring

end
end Flagship.Containers.Routing.Soft
