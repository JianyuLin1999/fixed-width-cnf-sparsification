import HitSuffixLimit

/-!
# A deterministic covered graph and one independent reserve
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

open OrderLaw
variable {R Q : Finset (Host n)}

def Boost (n Δ k : ℕ) (q : ℝ) : Prop :=
  ∀ G : Host n, almostEvery G (Δ+1) k →
    (coin (pairs n) q fun Q => bad Δ (G ∪ Q)) ≤ 2 * slack n

theorem boost (hn : 0 < n)
    (hp : Plan n (Δ+1) Δ D b (rho (Δ+1)) (exponent (Δ+1)) (margin (Δ+1)) (rate n a))
    (ht : k+t*(Δ+1)=n) (hs : rate n a * n ≤ k)
    (hw : 0 ≤ sprinkleRate n (Δ+1) a) (hw' : sprinkleRate n (Δ+1) a ≤ 1)
    (hb : packError n (Δ+1) k (sprinkleRate n (Δ+1) a) ≤ 1/4)
    (hv : budgetRate n Δ a ≤ q) (hu : q ≤ 1) : Boost n Δ k q := by
  intro G hg
  let w := (Universality.scale n:ℝ) * sprinkleRate n (Δ+1) a
  let u := rate n (exponent (Δ+1)+margin (Δ+1))
  have hw₀ : 0 ≤ w := by unfold w;positivity
  have hu₀ : 0 < u := rate_pos hn _
  have hw₁ : w ≤ 1 := (le_add_of_nonneg_right hu₀.le).trans (hv.trans hu)
  have hu₁ : u ≤ 1 := hp.prob
  have hl : w+u-w*u ≤ q := (sub_le_self _ (mul_nonneg hw₀ hu₀.le)).trans hv
  have hx : 0 ≤ w+u-w*u := by linarith [mul_le_mul_of_nonneg_right hw₁ hu₀.le]
  have hm : Antitone (fun Q => bad Δ (G ∪ Q)) :=
    fun _ _ h => bad_anti _ _ (union_subset_union (Subset.refl G) h)
  refine (coin_decreasing hx hl hu hm (pairs n)).trans ?_
  have hd : 0 < Δ+1 := Nat.succ_pos Δ
  have h := lift_smaller hg hd (by omega) hw hw' hb (le_refl w) hw₁
  rw [←coin_union,two_mul]
  refine le_trans ?_ (add_le_add_left h _)
  conv_rhs => rhs; rw [←coin_fixed (pairs n) w (slack n)]
  rw [←coin_plus]
  refine coin_mono hw₀ hw₁ fun H _ => ?_
  by_cases ha : allSmaller (G ∪ H) (Δ+1) k
  · rw [mark_false (not_not.mpr ha),zero_add]
    simp_rw [←union_assoc]
    exact conditional_failure hn hp (smaller_stocked ha ht hs hd b)
  rw [mark_true ha]
  refine le_trans (b:=coin (pairs n) u (fun _ => 1))
    (coin_mono hu₀.le hu₁ fun _ _ => mark_upper _) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (slack_pos _).le

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
