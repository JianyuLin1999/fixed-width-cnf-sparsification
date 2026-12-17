import HitReserve

/-!
# A quantitative transfer for one fixed window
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

def totalFailure (n Δ : ℕ) (p : ℝ) := coin (pairs n) p (bad Δ)

/-- Finite comparison. The two small independent reserves are budgeted separately.
The correction cancels all but one copy of the uncovered-vertex probability. -/
theorem transfer (hn : 0 < n)
    (hp : Plan n (Δ+1) Δ D b (rho (Δ+1)) (exponent (Δ+1)) (margin (Δ+1)) (rate n a))
    (ht : k+t*(Δ+1)=n) (hs : rate n a * n ≤ k)
    (hw : 0 ≤ sprinkleRate n (Δ+1) a) (hw' : sprinkleRate n (Δ+1) a ≤ 1)
    (hb : packError n (Δ+1) k (sprinkleRate n (Δ+1) a) ≤ 1/4)
    (hq : 0 ≤ q) (hu : q + budgetRate n Δ a ≤ p) (hu' : p ≤ 1) :
    totalFailure n Δ p + 15 * missing n Δ q ≤
      16 * factorFailure (n-k) (Δ+1) q + 16 * ((k:ℝ)/n) + 2*slack n := by
  let u := q + Universality.scale n * sprinkleRate n (Δ+1) a
  have hu₀ : 0 ≤ u := by unfold u;positivity
  have hs₁ : u + rate n (exponent (Δ+1)+margin (Δ+1)) ≤ p := by
    unfold u;rw [add_assoc];exact hu
  have hu₁ : u ≤ 1 :=
    (le_add_of_nonneg_right (rate_pos hn _).le).trans (hs₁.trans hu')
  have h := transfer_bound hn hp hu₀ hs₁ hu'
  have h' := corrected_supply hn (by omega : k ≤ n) ht hs hw hw' hb hq (le_refl u) hu₁ b
  unfold totalFailure
  linarith

theorem fixed (hΔ : 2 ≤ Δ) (hxy : x < y) :
    let a := breakPoint (Δ+1)
    ∀ᶠ n : ℕ in atTop,
      totalFailure n Δ (window n Δ y) + 15 * missing n Δ (window n Δ x) ≤
        16 * factorFailure (n-oneSize n (Δ+1) a) (Δ+1) (window n Δ x) +
          16 * ((oneSize n (Δ+1) a:ℝ)/n) + 2*slack n := by
  intro a
  have hd : 0 < Δ+1 := by omega
  obtain ⟨ha,ha'⟩ := breakPoint_range (show 3 ≤ Δ+1 by omega)
  obtain ⟨D,b,hb⟩ := sublinear_plan hΔ (preparation _)
  filter_upwards [hb,chunk_bounds hd ha',chunk_residue ha hd ha',
    sprinkle_bounds hΔ ha,plenty hΔ ha ha',window_bounds hΔ x,window_bounds hΔ y,
    reserve_space hΔ ha hxy,eventually_gt_atTop (0:ℕ)]
      with n h hs ht hp hw hx hy hu hn
  obtain ⟨t,he⟩ := ht.2
  exact transfer hn h he (by rw [mul_comm]; exact hs.1)
    hp.1 hp.2.1 hw hx.1 hu hy.2.2.1

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
