import LastUniform

/-!
# A common error for all edge probabilities and the residue-dependent Poisson law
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

def error (n Δ h : ℕ) := mean (pairs n) fun R => mark (¬ full Δ h R)

theorem error_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) :
    Tendsto (fun n => error n Δ h) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (every_prefix hΔ hi h)
  rw [sub_self] at ht
  refine ht.congr fun n => ?_
  rw [sub_eq_iff_eq_add,error,←mean_add,←mean_const (pairs n) 1]
  congr 1
  funext R
  by_cases hf : full Δ h R <;> simp [mark,hf]

theorem uniform (hp : 0 ≤ p) (hu : p ≤ 1) (hk : k ≤ h) (n Δ : ℕ) :
    |(coin (pairs n) p fun G => mark (UniversalOn G (n-k) Δ)) -
      (coin (pairs n) p fun G => mark (isolatedCount Δ G ≤ Pivot.cutoff n k Δ))| ≤ error n Δ h := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add,error,←trial_base,←trial_base,←trial_ordering p,←trial_add]
    refine trial_order hp hu fun G _ R _ hg => split_le ?_
    exact fun hf => or_iff_not_imp_left.mpr fun ht => (not_not.mp ht k hk G hg).mp hf
  rw [sub_le_iff_le_add,error,←trial_base,←trial_base,←trial_ordering p,←trial_add]
  refine trial_order hp hu fun G _ R _ hg => split_le ?_
  exact fun hf => or_iff_not_imp_left.mpr fun ht => (not_not.mp ht k hk G hg).mpr hf

theorem poisson (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (k : ℕ) (x : ℝ) :
    Tendsto (fun n => universalChance n k Δ x - windowLaw n k Δ x) atTop (𝓝 0) := by
  have he := error_limit hΔ hi k
  have hh : Tendsto (fun n => universalChance n k Δ x - coverChance n k Δ x) atTop (𝓝 0) := by
    have ha := he.neg
    rw [neg_zero] at ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha he ?_ ?_
    · filter_upwards [window_bounds hΔ x] with n hp
      exact (abs_le.mp (uniform hp.1 hp.2.2.1 (le_refl k) n Δ)).1
    filter_upwards [window_bounds hΔ x] with n hp
    exact (abs_le.mp (uniform hp.1 hp.2.2.1 (le_refl k) n Δ)).2
  have ht := hh.add (cutoff_poisson hΔ x k)
  simpa only [add_zero,sub_add_sub_cancel] using ht

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
