import MatSection

/-!
# The logarithmic derivative of the product avoidance probability
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem count_mean (W : Finset V) (a : ℝ) :
    law W a (countOn W) = chance a * W.card := by
  have h := law_sdiff_card W ∅ a
  simp only [sdiff_empty] at h
  refine (law_congr ?_ a).trans h
  intro X hx
  rw [countOn,inter_eq_right.mpr hx]

private theorem term_rate (ha : 0 < a) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => odds t ^ n * x)
      (odds a ^ n * (x * n) / chance a) a := by
  have hd := (((Real.hasDerivAt_exp a).sub_const 1).fun_pow n).mul_const x
  have hh : odds a = Real.exp a * chance a := by
    rw [odds,chance,Real.exp_neg]
    field_simp
  have hz := chance_pos ha
  convert hd using 1 <;> try rfl
  change odds a ^ n * (x * n) / chance a =
    ↑n * odds a ^ (n - 1) * Real.exp a * x
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ,Nat.succ_sub_one]
    field_simp
    rw [hh]
    ring

theorem op_rate (ha : 0 < a) (W : Finset V) (f : Finset V → ℝ) :
    HasDerivAt (fun t => op W (odds t) f)
      (op W (odds a) (fun X => f X * countOn W X) / chance a) a := by
  unfold op
  rw [sum_div]
  apply HasDerivAt.fun_sum (A:=fun X t => odds t ^ X.card * f X)
  intro X hx
  dsimp only
  rw [countOn,inter_eq_right.mpr (mem_powerset.mp hx)]
  exact term_rate ha _ _

def instant (H : Graph V) (W : Finset V) (a : ℝ) :=
  saving W a (Legal H) (countOn W) / (chance a * accept W a (Legal H))

omit [DecidableEq V] in
theorem mass_normal (H : Graph V) (W : Finset V) (a : ℝ) :
    downMass (odds a) (Legal H) W = op W (odds a) (okay H) := by
  simpa only [law,div_left_inj' (pow_ne_zero W.card (Real.exp_pos a).ne')] using
    (law_okay W H a).symm

theorem loss_rate (he : ∀ E ∈ H, E.Nonempty) (ha : 0 < a) (W : Finset V) :
    HasDerivAt (fun t => loss (odds t) H W) (instant H W a) a := by
  have hx : 0 < op W (odds a) (okay H) :=
    (div_pos_iff_of_pos_right (pow_pos (Real.exp_pos a) W.card)).mp
      (log_okay he ha.le W).1
  have h := ((hasDerivAt_id' a).mul_const (W.card:ℝ)).fun_sub
    ((op_rate ha W (okay H)).log hx.ne')
  simp only [loss,odds_one,Real.log_exp,mass_normal]
  convert h using 1 <;> try rfl
  rw [instant,saving,count_mean]
  simp only [accept,show testFn (Legal H) = okay H from rfl,law]
  have hh := chance_pos ha
  field_simp


end
end Flagship.Containers.Routing
