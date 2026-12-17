import LastGrid

/-!
# Uniform Poisson approximation across the whole interval of edge probabilities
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}


theorem coverage_all (hΔ : 2 ≤ Δ) (s : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      |chanceLE n Δ s p - cdf s (scaled n Δ p)| < ε := by
  have hz : 0 < ε/4 := by positivity
  let I := range (⌈1/(ε/4)⌉₊+1)
  have hg : ∀ᶠ n : ℕ in atTop, ∀ j ∈ I, aligned n Δ s (ε/4) (j*(ε/4)) :=
    (I.eventually_all).mpr fun _ _ => align hΔ hz _ _
  filter_upwards [hg] with n hn
  exact fun _ hp hu => lt_of_le_of_lt (grid_bound hz hp hu hn) (by linarith)

/-- Uniform in the sampling rate, including sequences leaving the critical window.
The omitted set is allowed to depend on the target. -/
theorem all_rates (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ k ≤ h,
      |(coin (pairs n) p (fun G => mark (UniversalOn G (n-k) Δ))) -
        poissonLE (Real.exp (Real.log n - exposure n Δ p)) (Pivot.cutoff n k Δ)| < ε := by
  have hz := half_pos he
  have hh : ∀ᶠ n : ℕ in atTop, ∀ s ∈ range (h+2), ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      |chanceLE n Δ s p - cdf s (scaled n Δ p)| < ε/2 :=
    ((range (h+2)).eventually_all).mpr fun s _ => coverage_all hΔ s hz
  filter_upwards [hh,(error_limit hΔ hi h).eventually_lt_const hz] with n hn h₁
  intro p hp hu k hk
  have hc : Pivot.cutoff n k Δ ∈ range (h+2) := by
    rw [mem_range,Pivot.cutoff,extra]
    split <;> omega
  have h₂ := hn (Pivot.cutoff n k Δ) hc p hp hu
  rw [cdf,scaled,neg_sub] at h₂
  have h₃ := (uniform hp hu hk n Δ).trans_lt h₁
  refine lt_of_le_of_lt (abs_sub_le _ (chanceLE n Δ (Pivot.cutoff n k Δ) p) _) ?_
  exact (add_lt_add h₃ h₂).trans_eq (add_halves _)


end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
