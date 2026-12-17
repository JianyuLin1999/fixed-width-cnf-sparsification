import HitDeficit

/-!
# A subtraction before Markov's inequality
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

theorem corrected_average (hn : 0 < n) (hk : k ≤ n)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (Δ : ℕ) :
    (coin (pairs n) q fun G => mark (¬almostEvery G (Δ+1) k)) + 15 * missing n Δ q ≤
      16 * factorFailure (n-k) (Δ+1) q + 16 * ((k:ℝ)/n) := by
  have h := coin_mono hq hq' (W:=pairs n) (fun G _ => subtract_obstruction hn G Δ k)
  rw [coin_factor,coin_plus,coin_factor,coin_plus,coin_factor,
    coin_sum (layer n k) (pairs n) q (fun U G => mark (¬available G (Δ+1) U)),
    coin_fixed] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (layer_pos hk) : (0:ℝ) < (layer n k).card)
  have hl := sum_le_sum (s:=layer n k) fun U hu =>
    from_factor hq hq' (mem_powersetCard.mp hu).2 (Δ+1)
  rw [sum_const,nsmul_eq_mul] at hl
  unfold missing
  linarith

theorem corrected_supply (hn : 0 < n) (hk : k ≤ n) (ht : k+t*(Δ+1)=n) (hs : a*n ≤ k)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : packError n (Δ+1) k p ≤ 1/4)
    (hq : 0 ≤ q) (hu : q + Universality.scale n * p ≤ u) (hu' : u ≤ 1)
    (b : ℕ) :
    stockFailure n (Δ+1) b a u + 15 * missing n Δ q ≤
      16 * factorFailure (n-k) (Δ+1) q + 16 * ((k:ℝ)/n) + slack n := by
  let r := (Universality.scale n:ℝ) * p
  have hr : 0 ≤ r := by unfold r; positivity
  change q + r ≤ u at hu
  have hq' : q ≤ 1 := by linarith
  have hr' : r ≤ 1 := by linarith
  have hl : q+r-q*r ≤ u := (sub_le_self _ (mul_nonneg hq hr)).trans hu
  have hx : 0 ≤ q+r-q*r := by linarith [mul_le_mul_of_nonneg_right hq' hr]
  have hm : Antitone (fun G : Host n => mark (¬stocked G (Δ+1) b a)) :=
    fun _ _ h => mark_order (mt (stocked_mono h))
  apply le_trans _ (add_le_add (corrected_average hn hk hq hq' Δ) le_rfl)
  rw [add_right_comm _ (15 * _)]
  apply add_le_add_left
  refine (coin_decreasing hx hl hu' hm (pairs n)).trans ?_
  rw [←coin_union]
  conv_rhs => rhs; rw [←coin_fixed (pairs n) q (slack n)]
  rw [←coin_plus]
  refine coin_mono hq hq' fun G _ => ?_
  by_cases h : almostEvery G (Δ+1) k
  · rw [mark_false (not_not.mpr h),zero_add]
    have hd := Nat.succ_pos Δ
    refine le_trans ?_ (lift_smaller h hd hk hp hp' hb (le_refl r) hr')
    exact coin_mono hr hr' (fun _ _ => mark_order (mt (fun ha => smaller_stocked ha ht hs hd b)))
  rw [mark_true h]
  refine le_trans (b:=coin (pairs n) r (fun _ => 1))
    (coin_mono hr hr' fun _ _ => mark_upper _) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (slack_pos _).le

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
