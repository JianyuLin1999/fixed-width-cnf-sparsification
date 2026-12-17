import HitOmitLaw

/-!
# Two independent cuts and edges between early uncovered vertices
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

open Twins

theorem two_cuts (p q : ℝ) (f : Finset (Host n) → ℝ) :
    (mixed (pairs n) p q fun B F R => f (early B (early F R))) = mean (pairs n) f := by
  unfold mixed
  exact (coin_match p fun B _ => coin_early _ q (fun R => f (early B R))).trans (coin_early ..)

def conflict (Δ : ℕ) (B F : Host n) : ℝ :=
  ∑ E ∈ pairs n, shield complete (touches Δ E) B * mark ({E} ⊆ F)

theorem conflict_nn (Δ : ℕ) (B F : Host n) : 0 ≤ conflict Δ B F :=
  sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)

theorem conflict_one (he : E ∈ pairs n) (hh : E ⊆ unhit Δ B) (hf : E ∈ F) :
    1 ≤ conflict Δ B F := by
  refine le_trans ?_ (single_le_sum (f:=fun E => shield complete (touches Δ E) B * mark ({E} ⊆ F))
    (fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)) he)
  rw [shield_set]
  simp [mark,hh,hf]

theorem conflict_self (B : Host n) (Δ : ℕ) : conflict Δ B B = lonelyEdges Δ B := by
  unfold conflict lonelyEdges
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem conflict_mean (p q : ℝ) (n Δ : ℕ) :
    (mixed (pairs n) p q fun B F _ => conflict Δ B F) =
      q * binPrice (pairs n) p (isolatedCount Δ) 2 := by
  unfold mixed conflict
  simp only [mean_const]
  rw [choose_mean,mul_sum]
  have h (B : Host n) :
      (coin (pairs n) q fun F =>
        ∑ E ∈ pairs n, shield complete (touches Δ E) B * mark ({E} ⊆ F)) =
      ∑ E ∈ pairs n, q * shield complete (touches Δ E) B := by
    rw [coin_sum _ _ q (fun E F => shield complete (touches Δ E) B * mark ({E} ⊆ F))]
    refine sum_congr rfl fun E he => ?_
    rw [coin_factor,coin_subset (singleton_subset_iff.mpr he),card_singleton,pow_one,mul_comm]
  simp_rw [h]
  rw [coin_sum _ _ _ (fun E B => q * shield complete (touches Δ E) B)]
  simp only [coin_factor]
  rfl

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
