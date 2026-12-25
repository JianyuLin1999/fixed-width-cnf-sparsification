import EdgeFull
import PairSaturation

/-!
# The price loss from deficient degrees and adjacent blocked points
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def slack (H : Graph V) (W : Finset V) (w : V → ℝ) (C : Finset V) :=
  ∑ i ∈ C, w i * (3*(1-deg H W w i) + deg H C w i)

theorem slack_nn (hw : ∀ v, 0 < w v) (hd : ∀ v, deg H W w v ≤ 1) (C : Finset V) :
    0 ≤ slack H W w C := by
  refine sum_nonneg fun i _ => mul_nonneg (hw _).le ?_
  linarith only [hd i,degree_nn hw H C i]

theorem slack_bound (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v)
    (ht : 0 < t) (hd : ∀ i, deg H W w i ≤ 1) (hs : C ⊆ W) :
    2*Fragments.price w H + slack H W w C/2 ≤ charge H W w t 0 C := by
  have hm : (∑ i ∈ C, w i*demand t 0 (deg H (W \ C) w i) (deg H W w i)) +
      (2*crossCost H C (W \ C) w w + crossCost H C C w w) + slack H W w C/2 ≤
      2*(∑ i ∈ C, w i) := by
    simp only [slack,crossCost,Finset.mul_sum,Finset.sum_div,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have he := degree_split hs H w i
    have hu : deg H (W \ C) w i ≤ 1 := by linarith [hd i,degree_nn hw H C i]
    have hl := lipschitz ht (degree_nn hw H (W \ C) i) hu
    unfold demand
    linarith only [mul_le_mul_of_nonneg_left hl (hw i).le,congrArg (w i * ·) he]
  rw [charge,←mixed_charge hs,←cross_total hr ho,cross_split hs]
  linarith only [hm]

theorem tight.each (he : tight H W w t (Fragments.price w H)) (hr : ranked H W 2)
    (ho : Loopless H) (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w (Fragments.price w H))
    (hx : X ⊆ W) (hl : Legal H X) (hi : i ∈ blocked H W X) :
    deg H W w i = 1 ∧ deg H (blocked H W X) w i = 0 := by
  have hd := sparse_of_full hr ho hw hc
  have h (S : Finset V) (hs : S ⊆ W) : 2*Fragments.price w H ≤ charge H W w t 0 S :=
    le_trans (le_add_of_nonneg_right (div_nonneg (slack_nn hw hd S) zero_le_two))
      (slack_bound hr ho hw ht hd hs)
  have heq := he.point hr hw ht hc (θ:=0) ⟨le_rfl,zero_le_one⟩ h hx hl
  have hs := slack_bound hr ho hw ht hd (block_sub H W X)
  have ha : w i * (3*(1-deg H W w i) + deg H (blocked H W X) w i) ≤ slack H W w (blocked H W X) :=
    single_le_sum (f:=fun v => w v * (3*(1-deg H W w v) + deg H (blocked H W X) w v))
      (fun v _ => mul_nonneg (hw v).le (by linarith only [hd v,degree_nn hw H (blocked H W X) v])) hi
  have hh : 3*(1-deg H W w i) + deg H (blocked H W X) w i ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (hw i)
    linarith only [ha,hs,heq]
  constructor <;> linarith only [hh,hd i,degree_nn hw H (blocked H W X) i]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
