import SplitRecount
import SplitFiniteFactor

/-!
# A potential depending jointly on residual budget and varying weight
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- The varying weight counts all points that change membership on J. -/
def spreadPrice (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J : Finset I) :=
  left W w f T J - (2*left W w f T J - mass w (living W f J))/12

theorem Family.spread_drop (h : Family W w f T) (hp : RowAt f J P) :
    spreadPrice W w f T P ≤ spreadPrice W w f T J -
      (11/12)*extra W w f J P - mass w (bloc W f J P)/12 := by
  unfold spreadPrice
  linarith [h.lost hp,left_drop (T:=T) hp (le_refl (extra W w f J P))]

theorem Family.spread_step (h : Family W w f T) (hp : RowAt f J P)
    (hx : x ≤ extra W w f J P) :
    spreadPrice W w f T P ≤ spreadPrice W w f T J - (11/12)*x := by
  have hm : 0 ≤ mass w (bloc W f J P) := sum_nonneg fun v _ => h.pos v
  linarith [h.spread_drop hp]

theorem Family.spread_trace (h : Family W w f T) (hq : RowAt f J Q)
    (hx : x ≤ extra W w f J Q)
    (prior : ∀ R ⊂ J, (R.card:ℝ) ≤ (2:ℝ)^(spreadPrice W w f T R))
    (hr : RowAt f Q P) :
    (P.card:ℝ) ≤ (2:ℝ)^(spreadPrice W w f T J - (11/12)*(x+1)) := by
  refine (prior P (ssubset_trans hr.sub hq.sub)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith [h.spread_step (T:=T) hq hx,h.spread_step hr (h.gain hr)]

theorem Family.spread_count (h : Family W w f T) (p : Match f J P Q)
    (prior : ∀ R ⊂ J, (R.card:ℝ) ≤ (2:ℝ)^(spreadPrice W w f T R)) :
    (Q.card:ℝ) ≤ mass w (bloc W f J Q)*Q.card +
      (extra W w f J P - mass w (bloc W f J Q))*
      (2:ℝ)^(spreadPrice W w f T J - (11/12)*2) := by
  refine h.recount p (by positivity) fun R hr => ?_
  simpa only [one_add_one_eq_two] using
    h.spread_trace p.second (h.gain p.second) prior hr

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
