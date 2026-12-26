import DelayFlow
import DelayPrefix
import DelayWeighted

/-!
# A shifted high-confidence bound with a fixed-time factor
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem pointwise (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (hs : Erasure.scale r ≤ s) (X : Finset V) :
    gen W w (score W H w s) X ≤ (-T)*score W H w s X := by
  by_cases hl : Legal H X
  · have he := weighted_drift hw (live_rank hr X) (live_price hc hl) hs
    rw [force_live hl,union_empty] at he
    rw [live_drift hl,neg_mul]
    exact neg_le_neg he
  rw [gen,failed hl,mul_zero]
  apply sum_nonpos
  intro i _
  rw [failed (show ¬Legal H (insert i X) from fun h => hl (h.mono (subset_insert _ _)))]
  simp

theorem expect (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (hs : Erasure.scale r ≤ s) (ht : 0 ≤ t) :
    mean W w t (score W H w s) ≤ exp (-(t*T))*survive H W w s ^ 96 := by
  rw [←score_zero]
  exact flow_bound hw ht (fun X _ => pointwise hw hr hc hs X)

theorem power_shift (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (hs : Erasure.scale r ≤ s) (ht : 0 ≤ t) :
    survive H W w (t+96*s) ≤ exp (-(t*T))*survive H W w s ^ 96 := by
  apply le_trans _ (expect hw hr hc hs ht)
  rw [survive,compose]
  apply Profile.monotone ht (fun v _ => hw v)
  intro X _
  simpa only [Nat.cast_ofNat,score] using later_le hw ((Erasure.scale_pos r).le.trans hs)
    H W X 96

end
end Flagship.Containers.Routing.Delay
