import PivotAll
import DegreeUniversal

/-!
# One full-host matching input suffices for the upper bound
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


def stockFailure (n d b : ℕ) (a p : ℝ) :=
  coin (pairs n) p (fun G => mark (¬stocked G d b a))

theorem degree_bad (n Δ : ℕ) (p : ℝ) :
    degreeSuccess n Δ p = 1 - coin (pairs n) p (bad Δ) := by
  rw [degree_error]
  have he : bad (n:=n) Δ = (fun G => mark (¬Universal G Δ (((Δ:ℝ)+1)/2))) := by
    funext G
    have h : Universal G Δ (((Δ:ℝ)+1)/2) ↔ AllDegree G Δ :=
      ⟨fun hu H hm hd => hu H hm hd (degree_one hm hd),fun hu H hm hd _ => hu H hm hd⟩
    simp [bad,h]
  rw [he]
  rfl

theorem slack_pos (n : ℕ) : 0 < slack n :=
  mul_pos (by positivity) (room_pos _)

theorem transfer_bound (hn : 0 < n) (hp : Plan n (Δ+1) Δ D b (rho (Δ+1)) α η a)
    (hq : 0 ≤ q) (hs : q + rate n (α+η) ≤ p) (hu : p ≤ 1) :
    coin (pairs n) p (bad Δ) ≤ stockFailure n (Δ+1) b a q + slack n := by
  let r := rate n (α+η)
  have hr : 0 < r := rate_pos hn _
  have ht := hp.prob
  have hq' : q ≤ 1 := le_trans (le_add_of_nonneg_right hr.le) (hs.trans hu)
  have hl : q+r-q*r ≤ p := (sub_le_self _ (mul_nonneg hq hr.le)).trans hs
  have hx : 0 ≤ q+r-q*r := by linarith [mul_le_mul_of_nonneg_right hq' hr.le]
  refine (coin_decreasing hx hl hu (bad_anti ..) (pairs n)).trans ?_
  rw [←coin_union]
  unfold stockFailure
  conv_rhs => rhs;rw [←coin_fixed (pairs n) q (slack n)]
  rw [←coin_plus]
  refine coin_mono hq hq' fun G _ => ?_
  by_cases h : stocked G (Δ+1) b a
  · rw [mark,if_neg (not_not.mpr h),zero_add]
    exact conditional_failure hn hp h
  rw [mark,if_pos h]
  refine le_trans (b:=coin (pairs n) r (fun _ => 1))
    (coin_mono hr.le ht fun _ _ => mark_upper _) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (slack_pos _).le

end
end Flagship.Containers.Routing.Universality.Pivot
