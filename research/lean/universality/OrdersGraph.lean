import OrdersFactor

/-!
# Universality on a uniform edge ordering including equality of first times
-/
namespace Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
open Finset Function Filter OrderLaw
open scoped Classical Topology
noncomputable section
variable {V : Type*} [DecidableEq V] {W A : Finset V} {P : Finset (Finset V)}
variable {n m k i j h Δ : ℕ} {p q ρ ε : ℝ}

theorem joint (e : Listing (pairs n)) :
    Hit.Last.full Δ h (chain e) ↔
      ∀ k ≤ h, (∀ i ≤ (pairs n).card,
        UniversalOn (prefixOf e i) (n-k) Δ ↔ isolatedCount Δ (prefixOf e i) ≤
          k + (if (n-k)%(Δ+1) = 0 then 0 else 1)) ∧
        first e (fun G => UniversalOn G (n-k) Δ) =
        first e (fun G => isolatedCount Δ G ≤ k + (if (n-k)%(Δ+1) = 0 then 0 else 1)) := by
  constructor
  · intro hx k hk
    have hb : ∀ i ≤ (pairs n).card, UniversalOn (prefixOf e i) (n-k) Δ ↔
        isolatedCount Δ (prefixOf e i) ≤ cutoff n k Δ :=
      fun i hi => hx k hk _ ((belongs_chain e).mpr ⟨i,hi,rfl⟩)
    exact ⟨hb,first_eq e hb⟩
  · intro hx k hk G hG
    obtain ⟨i,hi,rfl⟩ := (belongs_chain e).mp hG
    exact (hx k hk).1 i hi

theorem process (hΔ : 2 ≤ Δ) (hi : FactorInput Δ) (h : ℕ) :
    Tendsto (fun n => (∑ e : Listing (pairs n), mark (
      ∀ k ≤ h, (∀ i ≤ (pairs n).card,
        UniversalOn (prefixOf e i) (n-k) Δ ↔ isolatedCount Δ (prefixOf e i) ≤
          k + (if (n-k)%(Δ+1) = 0 then 0 else 1)) ∧
        first e (fun G => UniversalOn G (n-k) Δ) =
        first e (fun G => isolatedCount Δ G ≤ k + (if (n-k)%(Δ+1) = 0 then 0 else 1)))) /
        (pairs n).card.factorial) atTop (𝓝 1) := by
  simpa only [average,joint] using Hit.Last.every_prefix hΔ (ordinary hi) h

theorem probability (hΔ : 2 ≤ Δ) (hi : FactorInput Δ) (h : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ k ≤ h,
      |coin (pairs n) p (fun G => mark (UniversalOn G (n-k) Δ)) -
        poissonLE (Real.exp (Real.log (n:ℝ) - exposure n Δ p))
          (k + (if (n-k)%(Δ+1) = 0 then 0 else 1))| < ε :=
  Hit.Last.all_rates hΔ (ordinary hi) h he

end
end Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
