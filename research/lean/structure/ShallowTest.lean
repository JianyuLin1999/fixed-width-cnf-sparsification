import ShallowExtreme

/-!
# The comparison function for a bound valid on every pivotal intersection
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


/-- A sufficient check for the differential method. -/
def Pass (H : Graph V) (W : Finset V) (q a c : ℝ) : Prop :=
  ∀ Z ⊆ W, c*kernel H q (odds a) (core H Z) ≤ q*(core H Z).card

def ceiling (b t : ℝ) := (1+b)*t - b*Real.log (t+b)

theorem ceiling_rate (hb : 0 < b) (ht : 0 ≤ t) :
    HasDerivAt (ceiling b) (1+b-b/(t+b)) t := by
  have hp := add_pos_of_nonneg_of_pos ht hb
  have h := ((hasDerivAt_id' t).const_mul (1+b)).sub
    ((((hasDerivAt_id' t).add_const b).log hp.ne').const_mul b)
  refine h.congr_deriv ?_
  simp [div_eq_mul_inv]

theorem odds_upper (a : ℝ) : (1-a)*odds a ≤ a := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos a).ne'] at he
  unfold odds
  linarith

theorem optimize (hb : 0 < b) (ha : 0 < a)
    (hh : c*(1+b/odds a) ≤ 1) : c ≤ 1+b-b/(a+b) := by
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hc : c ≤ odds a/(odds a+b) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp at hh
    linarith
  have h : b*(1-a)/(a+b) ≤ b/(odds a+b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left (odds_upper a) hb.le
    linarith [mul_pos ha (sq_pos_of_pos hb)]
  have h₁ : b/(a+b) - b ≤ b*(1-a)/(a+b) := by
    field_simp
    nlinarith
  have h₂ : odds a/(odds a+b) + b/(odds a+b) = 1 := by
    rw [←add_div,div_self (by positivity)]
  linarith

end
end Flagship.Containers.Routing.Traces
