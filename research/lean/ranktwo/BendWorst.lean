import BendTangent
import EdgeExact

/-!
# Two-sided control at every real threshold for both price conventions
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

theorem sampled (hr : ranked H W 2) (hq : 0 < q) (hp : 0 < p/q) (hp' : p ≤ 1)
    (hc : ∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) :
    coin W p (okay H) ≤ exp (-((p/q-rebate (p/q))*T + correction (p/q)*gap T)) := by
  have hn : 0 ≤ p := by linarith only [(lt_div_iff₀ hq).mp hp]
  refine (ordinary hq hn hp' H W).trans (product hr (fun _ => hq) hp ?_)
  apply lower (fun _ => hq)
  simpa only [Fragments.price,prod_const]

theorem bracket (ht : 0 < t) (hT : 0 ≤ T) (strict : Bool) :
    exp (-((t-rebate t)*T + width t*(Int.fract T*(1-Int.fract T)))) ≤ worst 2 T t strict ∧
      worst 2 T t strict ≤ exp (-((t-rebate t)*T + correction t*gap T)) := by
  have he : (⌊T⌋₊:ℝ) + Int.fract T = T := by
    rw [←Int.cast_natCast,Int.natCast_floor_eq_floor hT,Int.floor_add_fract]
  have hx := Int.fract_nonneg T
  have hu := Int.fract_lt_one T
  have hl := (boxes ht.le hx hu.le ⌊T⌋₊).trans (interval ht hx hu _ strict).1
  obtain ⟨y,hy,_⟩ := box_construction ht zero_lt_one hx hu 1 ⌊T⌋₊ strict
  rw [he] at hl hy
  refine ⟨hl,csSup_le ⟨y,hy⟩ ?_⟩
  rintro _ ⟨U,G,p,q,hq,_,hp',rfl,hr,hc,_,rfl⟩
  exact sampled hr hq ht hp' hc

theorem strict_bound (ht : 0 < t) (hT : 0 ≤ T) (h : ¬ ∃ n : ℤ, T = (n : ℝ))
    (strict : Bool) : worst 2 T t strict < exp (-((t-rebate t)*T)) :=
  (bracket ht hT strict).2.trans_lt (exp_lt_exp.mpr
    (neg_lt_neg (lt_add_of_pos_right _ (mul_pos (correction_pos ht) (gap_pos h)))))

def lossGap (T t : ℝ) (strict : Bool) :=
  -log (worst 2 T t strict) - (t-rebate t)*T

theorem two_sided (ht : 0 < t) (hT : 0 ≤ T) (strict : Bool) :
    correction t*gap T ≤ lossGap T t strict ∧
      lossGap T t strict ≤ width t * (Int.fract T * (1-Int.fract T)) := by
  obtain ⟨hl,hu⟩ := bracket ht hT strict
  have ha := log_le_log (exp_pos _) hl
  have hb := log_le_log ((exp_pos _).trans_le hl) hu
  rw [log_exp] at ha hb
  unfold lossGap
  constructor <;> linarith only [ha,hb]

/-- At fixed positive time the deficit is of order distance to the nearest
integer, uniformly in the price and under either convention. -/
theorem order (ht : 0 < t) (hT : 0 ≤ T) (strict : Bool) :
    0 < correction t ∧ correction t*gap T ≤ lossGap T t strict ∧
      lossGap T t strict ≤ min (t/2) (t^3) * gap T := by
  obtain ⟨hl,hu⟩ := two_sided ht hT strict
  have hx := Int.fract_nonneg T
  have he := sub_nonneg.mpr (Int.fract_lt_one T).le
  have hy : Int.fract T * (1-Int.fract T) ≤ gap T := by
    rw [gap,abs_sub_round_eq_min]
    exact le_min (mul_le_of_le_one_right hx (by linarith))
      (mul_le_of_le_one_left he (Int.fract_lt_one T).le)
  exact ⟨correction_pos ht,hl,hu.trans ((mul_le_mul_of_nonneg_left hy (width_nn ht.le)).trans
    (mul_le_mul_of_nonneg_right (width_le ht.le) (gap_nn T)))⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
