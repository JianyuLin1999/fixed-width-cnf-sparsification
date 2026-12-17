import HitStop

/-!
# A finite probability comparison with a fixed pair of cuts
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

def noneLeft (n Δ : ℕ) (p : ℝ) :=
  coin (pairs n) p fun G => mark (isolatedCount Δ G ≤ 0)

theorem none_more (hp : 0 ≤ p) (hu : p ≤ u) (hv : u ≤ 1) (n Δ : ℕ) :
    noneLeft n Δ p ≤ noneLeft n Δ u := by
  have hm : missing n Δ u ≤ missing n Δ p := by
    refine coin_decreasing hp hu hv ?_ _
    exact fun _ _ h => mark_order (mt fun hs => le_trans (count_anti h Δ) hs)
  rw [missing_eq,missing_eq] at hm
  unfold noneLeft; linarith only [hm]

theorem late_comparison (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1)
    (hg : Boost n Δ k q) :
    lateRate n Δ ≤ noneLeft n Δ (p+q-p*q) +
      (mismatches n Δ p q + (deficitRate n Δ k p + 2*slack n)) := by
  have h := mixed_order (W:=pairs n) hp hu hq hv
    (c:=fun B A R => mark (late Δ (early (B ∪ A) R)))
    (h':=fun B A R => mark (isolatedCount Δ (B ∪ A) ≤ 0) +
      (mark (mismatch Δ B A R) + mark (behind Δ B (early B R) A)))
    (fun B _ A _ R _ => late_cases Δ B A R)
  rw [mixed_path _ _ _ (fun R => mark (late Δ R)),mixed_add,mixed_add,
      mixed_cut _ _ _ (fun X => mark (isolatedCount Δ X ≤ 0))] at h
  exact h.trans (add_le_add_right (add_le_add_right (behind_bound hp hu hq hv hg) _) _)

theorem compare (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : p+q ≤ u) (hv : u ≤ 1)
    (ha : 0 ≤ a) (ht : q ≤ a*p) (hg : Boost n Δ k q) :
    lateRate n Δ ≤ noneLeft n Δ u +
      (a * (((Δ+1).choose 2:ℝ) * avgZ n Δ p) + avgZ n Δ p - avgZ n Δ u) +
      (deficitRate n Δ k p + 2*slack n) := by
  have hp' : p ≤ 1 := by linarith
  have hq' : q ≤ 1 := by linarith
  obtain ⟨hl,h₁,h₂,h₃⟩ := OrderLaw.combine hp hp' hq hq'
  have H := late_comparison hp hp' hq hq' hg
  have ht' := track_bound hp hp' hq hq' ha ht n Δ
  have hx := none_more hl (h₂.trans hu) hv n Δ
  have hy := avgZ_anti hl (h₂.trans hu) hv n Δ
  have hz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (avgZ_anti hp h₁ h₃ n Δ) (Nat.cast_nonneg ((Δ+1).choose 2) (α:=ℝ))) ha
  linarith only [H,ht',hx,hy,hz]

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
