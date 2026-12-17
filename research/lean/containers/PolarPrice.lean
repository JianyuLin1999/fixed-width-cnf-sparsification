import PolarAverage
import GatePrice

/-!
# Integral price comparison under the legal deletion criterion
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem exposed_interval (hh : Exposed H) (hb : Based H W) (ha : 0 < a) (ht : a < t) :
    ∃ J, Points W H J ∧ (t-a)*pressure W a J ≤
      2 * (loss (odds t) H W - loss (odds a) H W) := by
  have hf (u) (hu : a ≤ u) := loss_rate (fun E he => (hb E he).1) (ha.trans_le hu) W
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => loss (odds x) H W) (instant H W) ht
    (fun x hx => (hf _ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hf x hx.1.le)
  obtain ⟨J,hj,hp⟩ := exposed_derivative hh hb (ha.trans hu.1)
  refine ⟨J,hj,?_⟩
  rw [he,←mul_div_assoc] at hp
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr ht)).mp ((pressure_up ha.le hu.1.le W J).trans hp)

theorem exposed_price (h : Exposed H) (hr : ranked H W r) (hk : 0 < k) (hR : r ≤ 2^k)
    (hq : 0 < q) (ha : 4096*k*q ≤ a) (ht : a < t) :
    ∃ G, Covers G H ∧
      (t-a) * chance k * bill q G ≤ 2*q * (loss (odds t) H W - loss (odds a) H W) := by
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨J,hj,hu⟩ := exposed_interval h hb (lt_of_lt_of_le (by positivity) ha) ht
  obtain ⟨G,hg,hc⟩ := pressure_price hk hr hR hq ha hj
  refine ⟨G,hg,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.le)).trans ?_
  rw [mul_left_comm,mul_comm 2 q,mul_assoc q]
  exact mul_le_mul_of_nonneg_left hu hq.le

theorem exposed_comparison (h : Exposed H) (hr : ranked H W r) (hr' : 2 ≤ r)
    (hq : 0 < q) (hp : 98304 * Real.log r * q ≤ p) :
    ∃ G, Covers G H ∧ p * bill q G ≤ 4 * q * loss (odds p) H W := by
  obtain ⟨k,hk,hu,hl⟩ := dyadic_rank hr'
  have hk₀ : 0 < k := by omega
  have hh : 4096*k*q ≤ p/4 := by linarith [mul_le_mul_of_nonneg_right hl hq.le]
  have hp₀ : 0 < p/4 := lt_of_lt_of_le (by positivity) hh
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨G,hg,hc⟩ := exposed_price h hr hk₀ hu hq hh (show p/4 < p by linarith)
  have hk₁ : 2/3 ≤ chance k := by
    have h₁ : (4:ℝ) ≤ k := by exact_mod_cast hk
    rw [chance,Real.exp_neg,le_sub_comm,←one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp k]
  have hw : 0 ≤ bill q G := by
    rw [bill_sum]
    exact sum_nonneg fun i _ => by positivity
  have hl' := mul_nonneg hq.le (loss_positive_base hb hp₀.le)
  refine ⟨G,hg,?_⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₁
    (show 0 ≤ p-p/4 by linarith)) hw]

end Shadow

end
end Flagship.Containers.Routing
