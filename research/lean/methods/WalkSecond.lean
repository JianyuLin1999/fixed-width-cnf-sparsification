import WalkPacking
import WalkDeletion
import WalkCurve
import HalfStep

/-!
# A second thinning gives a positive uniform price at every rank
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}
variable [Fintype V]

open Real

def off (m : ℕ) (a : ℝ) := ((1+exp (-a))/2)^m
def allLive (m r : ℕ) (a : ℝ) := (1-off m a)^r

theorem thinning (hr : ranked H (univ : Finset V) r) (hm : 0 < m)
    (ha : 0 < a) (hy : 1 ≤ y) (hq : 0 ≤ q)
    (h : 1 - allLive m r a ≤ exp (-(a/y*q))) :
    τ q H ≤ mean m H y := by
  have hy' : 0 < y := zero_lt_one.trans_le hy
  obtain ⟨u,hu,hp⟩ := intensity (show 0 < 1/2 * chance a from
      mul_pos (by norm_num) (chance_pos ha))
    (by linarith only [top a] : 1/2 * chance a < 1)
  have hm' : chance (m*u) = 1 - off m a := by
    unfold chance at hp ⊢
    rw [←mul_neg,exp_nat_mul,show exp (-u) = (1 + exp (-a))/2 by linarith only [hp]]
    rfl
  have hl : (a/y)*τ q H ≤ loss (odds (m*u)) H univ :=
    damage hr (by positivity) hq (by positivity) (by rw [hm']; exact h)
  have hj : ranked (blow H m) univ r := fun _ he => by
    simpa only [univ_product_univ] using within he hr
  have ht := thin_loss (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) ha.le hu.le
    (by rw [chance_log];exact hp) hj.base
  have hb : loss (odds u) (blow H m) univ = loss (odds (m*u)) H univ := by
    simpa only [univ_product_univ,odds,show 1+(exp u-1)=exp u by ring,exp_nat_mul] using
      blow_loss hm H univ (odds u)
  rw [hb] at ht
  have hh := hl.trans ht
  rw [div_mul_eq_mul_div,mul_div_assoc] at hh
  unfold mean
  simp_rw [equal_edits hj hy]
  rw [law_scale,mul_comm y]
  exact (div_le_iff₀ hy').mp (le_of_mul_le_mul_left hh ha)

theorem salvage (hm : 0 < m) (hr : 0 < r) (ha : 0 < a)
    (hx : 0 < x) (hu : x ≤ 1) (h : 1 - allLive m r a ≤ exp (-(a*x))) :
    x ≤ threshold m r := by
  refine le_csSup ⟨relaxed m r 1,fun z hz => upper hm hr (by norm_num) z (test hr hz)⟩
    (Or.inr ⟨hx,?_⟩)
  intro U _ _ J hj q hq
  have hp := zero_lt_one.trans_le hq
  exact thinning hj hm ha ((one_le_div hx).mpr (hu.trans hq)) hp.le
    (by rw [show a/(q/x)*q = a*x by field_simp];exact h)

end
end Flagship.Containers.Routing.Half.Walk
