import LastLaw

/-!
# The continuous distribution function controlling coverage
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


def chanceLE (n Δ s : ℕ) (p : ℝ) :=
  coin (pairs n) p (fun G => mark (isolatedCount Δ G ≤ s))

def cdf (s : ℕ) (x : ℝ) := poissonLE (Real.exp (-x)) s

def scaled (n Δ : ℕ) (p : ℝ) := exposure n Δ p - Real.log n

theorem chance_bounds (hp : 0 ≤ p) (hu : p ≤ 1) (n Δ s : ℕ) :
    0 ≤ chanceLE n Δ s p ∧ chanceLE n Δ s p ≤ 1 := by
  constructor
  · rw [← coin_fixed (pairs n) p 0]
    exact coin_mono hp hu fun _ _ => mark_nonneg _
  · rw [← coin_fixed (pairs n) p 1]
    exact coin_mono hp hu fun _ _ => mark_one _

theorem chance_inc (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (n Δ s : ℕ) :
    chanceLE n Δ s p ≤ chanceLE n Δ s q := by
  let f (G : Host n) := mark (¬isolatedCount Δ G ≤ s)
  have hf : Antitone f := fun _ _ hg => mark_order fun hx hy => hx ((count_anti hg Δ).trans hy)
  have he (x : ℝ) : chanceLE n Δ s x + coin (pairs n) x f = 1 := by
    rw [chanceLE,← coin_plus]
    have hh : (fun G : Host n => mark (isolatedCount Δ G ≤ s) + f G) = fun _ => (1:ℝ) := by
      funext G
      by_cases h : isolatedCount Δ G ≤ s <;> simp [f,mark,h]
    rw [hh,coin_fixed]
  linarith [he p,he q,coin_decreasing hp hpq hq hf (pairs n)]

theorem scaled_inc (hp : 0 ≤ p) (hpq : p ≤ q) (n Δ : ℕ) :
    scaled n Δ p ≤ scaled n Δ q := by
  unfold scaled exposure
  gcongr

theorem scaled_window (hΔ : 2 ≤ Δ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ window n Δ x ∧ window n Δ x ≤ 1 ∧ scaled n Δ (window n Δ x) = x := by
  filter_upwards [window_bounds hΔ x] with n hp
  exact ⟨hp.1,hp.2.2.1,by rw [scaled,hp.2.2.2]; ring⟩

theorem cdf_lim (hΔ : 2 ≤ Δ) (s : ℕ) (x : ℝ) :
    Tendsto (fun n => chanceLE n Δ s (window n Δ x)) atTop (𝓝 (cdf s x)) :=
  window_poisson hΔ x s

theorem cdf_bounds (s : ℕ) (x : ℝ) : 0 ≤ cdf s x ∧ cdf s x ≤ 1 := by
  have hh := cdf_lim (le_refl 2) s x
  constructor
  · apply ge_of_tendsto hh
    filter_upwards [scaled_window (le_refl 2) x] with n hp
    exact (chance_bounds hp.1 hp.2.1 n _ _).1
  · apply le_of_tendsto hh
    filter_upwards [scaled_window (le_refl 2) x] with n hp
    exact (chance_bounds hp.1 hp.2.1 n _ _).2

theorem cdf_inc (s : ℕ) : Monotone (cdf s) := by
  intro x y h
  rcases h.eq_or_lt with hn|hn
  · exact hn ▸ le_refl _
  apply le_of_tendsto_of_tendsto (cdf_lim (le_refl 2) s x) (cdf_lim (le_refl 2) s y)
  filter_upwards [scaled_window (le_refl 2) x,scaled_window (le_refl 2) y] with n hx hy
  apply chance_inc hx.1 _ hy.2.1
  by_contra! hh
  have hu := scaled_inc hy.1 hh.le n 2
  rw [hx.2.2,hy.2.2] at hu
  exact hn.not_ge hu


end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
