import BendSlack
import BendRound
import EdgeWeighted

/-!
# A hereditary comparison that charges only the distance to the nearest unit
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def Tolerant (H : Graph V) (W : Finset V) (w : V → ℝ) (t ε : ℝ) :=
  ∀ S ⊆ W, exp (-(t*∑ i ∈ S, w i)) * survive (outside H S) (W \ S) w t ≤
    exp (-(rebate t*∑ i ∈ S, w i) + ε*penalty (∑ i ∈ S, w i)) * survive H W w t

def target (t ε T : ℝ) := (t-rebate t)*T + ε*gap T

theorem inherit_bound (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (he : 0 ≤ ε) (hc : Costly H w T) (h : Dloss H W w t < target t ε T)
    (ih : ∀ (U : Finset V), #U < #W → ∀ (G : Graph V), ranked G U 2 →
      ∀ x, Costly G w x → target t ε x ≤ Dloss G U w t) :
    Tolerant H W w t ε := by
  intro S hs
  rcases eq_empty_or_nonempty S with rfl|hn
  · simp [outside,penalty]
  have hlt : #(W \ S) < #W := by
    have hs' := hn.card_pos
    have hw' := card_le_card hs
    rw [card_sdiff_of_subset hs]
    omega
  have ha := (Profile.safe (outside_rank hr S).base ht.le (fun v _ => hw v)).1
  have hp := (Profile.safe hr.base ht.le (fun v _ => hw v)).1
  have hl := ih _ hlt _ (outside_rank hr S) _ (outside_budget hw hc S)
  have hd := gap_step T (show 0 ≤ ∑ i ∈ S, w i from sum_nonneg fun i _ => (hw i).le)
  unfold Dloss target at hl h
  rw [←log_le_log_iff (mul_pos (exp_pos _) ha) (mul_pos (exp_pos _) hp),
    log_mul (exp_pos _).ne' ha.ne',log_mul (exp_pos _).ne' hp.ne',log_exp,log_exp]
  linarith only [hl,h,mul_le_mul_of_nonneg_left hd he]

theorem Tolerant.relax (h : Tolerant H W w t ε) (hb : Based H W)
    (hw : ∀ v, 0 < w v) (ht : 0 < t) (he : 0 ≤ ε) :
    Exposed H W w t (rebate t-ε) := by
  intro S hs
  refine (h S hs).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
    (Profile.safe hb ht.le (fun v _ => hw v)).1.le)
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_left (min_le_left (∑ i ∈ S, w i) |1-∑ i ∈ S, w i|) he]

theorem Tolerant.cap (h : Tolerant H W w t ε) (hb : Based H W)
    (hw : ∀ v, 0 < w v) (ht : Regime K t) (he : Small K ε) (hv : v ∈ W) :
    (rebate t-ε)*deg H W w v ≤ log (t/(rebate t-ε)) := by
  have hp := he.pos ht
  have hh := h.relax hb hw ht.time he.nn
  have h₁ := pin_floor hb hw ht.time hp.le (by linarith [rebate_le ht.time.le,he.nn]) hh hv
  have h₂ := pin_ceil hw ht.time.le hh v
  have h₃ := le_of_mul_le_mul_right (h₁.trans h₂)
    (Profile.safe hb ht.time.le (fun i _ => hw i)).1
  have h₄ := log_le_log (div_pos hp ht.time) h₃
  rw [log_exp,log_div hp.ne' ht.time.ne'] at h₄
  rw [log_div ht.time.ne' hp.ne']
  linarith

theorem Tolerant.forced (h : Tolerant H W w t ε) (hb : Based H W)
    (hw : ∀ v, 0 < w v) (ht : Regime K t) (he : Small K ε) : Loopless H :=
  no_loops hb hw ht.time (he.pos ht) (by linarith [rebate_le ht.time.le,he.nn])
    (h.relax hb hw ht.time he.nn)

theorem Tolerant.bound (h : Tolerant H W w t ε) (hb : Based H W)
    (hw : ∀ v, 0 < w v) (ht : Regime K t) (he : Small K ε) :
    ∀ v ∈ W, deg H W w v ≤ 2*K :=
  fun _ hv => he.degree ht (h.cap hb hw ht he hv)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
