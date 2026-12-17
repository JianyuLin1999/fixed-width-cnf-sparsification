import LiftReserve

/-!
# From one fixed-size test to all sizes in a smaller window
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


theorem regular_mass (hk : k ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : ∀ U ∈ layer n k, coin (pairs n) p (fun G => mark (¬available G d U)) ≤ x) :
    (coin (pairs n) p fun G => mark (¬almostEvery G d k)) ≤ 16*x := by
  have h₀ (G : Host n) (_ : G ⊆ pairs n) :
      (layer n k).card * mark (¬almostEvery G d k) ≤
        16 * ∑ U ∈ layer n k, mark (¬available G d U) := by
    by_cases h : almostEvery G d k
    · rw [mark_false (not_not.mpr h),mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mark_nonneg _)
    rw [mark_true h,mul_one]
    exact le_of_not_ge h
  have h := coin_mono hp hp' h₀
  rw [coin_factor,coin_factor,
    coin_sum (layer n k) (pairs n) p (fun U G => mark (¬available G d U))] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (layer_pos hk) : (0:ℝ) < (layer n k).card)
  refine h.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum ht).trans_eq
    (by rw [sum_const,nsmul_eq_mul])) (by norm_num)

theorem upgrade_stock (hk : k ≤ n) (hd : 0 < d) (ht : k+t*d=n) (hs : a*n ≤ k)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : packError n d k p ≤ 1/4)
    (hq : 0 ≤ q) (hu : q + Universality.scale n * p ≤ u) (hu' : u ≤ 1)
    (hf : ∀ U ∈ layer n k, coin (pairs n) q (fun G => mark (¬available G d U)) ≤ x)
    (b : ℕ) : stockFailure n d b a u ≤ 16*x + slack n := by
  let r := (Universality.scale n:ℝ) * p
  have hr : 0 ≤ r := by unfold r; positivity
  change q + r ≤ u at hu
  have hq' : q ≤ 1 := by linarith
  have hr' : r ≤ 1 := by linarith
  have hl : q+r-q*r ≤ u := (sub_le_self _ (mul_nonneg hq hr)).trans hu
  have hx : 0 ≤ q+r-q*r := by linarith [mul_le_mul_of_nonneg_right hq' hr]
  have hm : Antitone (fun G : Host n => mark (¬stocked G d b a)) :=
    fun _ _ h => mark_order (mt (stocked_mono h))
  refine (coin_decreasing hx hl hu' hm (pairs n)).trans ?_
  rw [←coin_union]
  refine le_trans ?_ (add_le_add_left (regular_mass hk hq hq' hf) (slack n))
  conv_rhs => rhs; rw [←coin_fixed (pairs n) q (slack n)]
  rw [←coin_plus]
  refine coin_mono hq hq' fun G _ => ?_
  by_cases h : almostEvery G d k
  · rw [mark_false (not_not.mpr h),zero_add]
    refine le_trans ?_ (lift_smaller h hd hk hp hp' hb (le_refl r) hr')
    exact coin_mono hr hr' (fun _ _ => mark_order (mt (fun ha => smaller_stocked ha ht hs hd b)))
  rw [mark_true h]
  refine le_trans (b:=coin (pairs n) r (fun _ => 1))
    (coin_mono hr hr' fun _ _ => mark_upper _) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (slack_pos _).le


end
end Flagship.Containers.Routing.Universality.Pivot
