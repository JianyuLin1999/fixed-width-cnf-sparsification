import HitSuffix

/-!
# A cut graph and the uniform process through it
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

def trial (n : ℕ) (p : ℝ) (f : Host n → Finset (Host n) → ℝ) :=
  coin (pairs n) p (fun B => mean (pairs n) (fun R => f B (early B R)))

variable {α₀ : Type*} {c d' : Host n → Finset (Host n) → ℝ}

theorem trial_order (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : ∀ B ⊆ pairs n, ∀ R, Run (pairs n) R → B ∈ R → c B R ≤ d' B R) :
    trial n p c ≤ trial n p d' := by
  refine coin_mono hp hu fun B hb => mean_order (fun R hr => ?_)
  exact h B hb _ (hr.first_block hb) (hr.includes hb)

theorem trial_add (p : ℝ) (c d : Host n → Finset (Host n) → ℝ) :
    trial n p (fun B R => c B R + d B R) = trial n p c + trial n p d := by
  unfold trial
  simp_rw [mean_add,coin_plus]

theorem trial_mul (p a : ℝ) (c : Host n → Finset (Host n) → ℝ) :
    trial n p (fun B R => a * c B R) = a * trial n p c := by
  unfold trial
  simp_rw [mean_mul,coin_factor]

theorem trial_sum (p : ℝ) (L : Finset α₀) (c : α₀ → Host n → Finset (Host n) → ℝ) :
    trial n p (fun B R => ∑ i ∈ L, c i B R) = ∑ i ∈ L, trial n p (c i) := by
  unfold trial
  simp_rw [mean_sum _ _ (fun i R => c i _ (early _ R))]
  exact coin_sum L _ p (fun i B => mean (pairs n) (fun R => c i B (early B R)))

theorem trial_base (p : ℝ) (c : Host n → ℝ) :
    trial n p (fun B _ => c B) = coin (pairs n) p c := by
  simp only [trial,mean_const]

theorem trial_ordering (p : ℝ) (c : Finset (Host n) → ℝ) :
    trial n p (fun _ R => c R) = mean (pairs n) c :=
  coin_early _ _ _

def avgZ (n Δ : ℕ) (p : ℝ) := coin (pairs n) p fun B => (isolatedCount Δ B:ℝ)
def deficitRate (n Δ k : ℕ) (p : ℝ) :=
  trial n p fun B R => mark (deficit Δ k B R)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
