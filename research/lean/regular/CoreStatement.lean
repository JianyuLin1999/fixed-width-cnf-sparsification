import CoreBinary

/-!
# One regular family controls global, mean and local losses at once
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem selection (hp : 0 < p) (hu : p ≤ 1) (hh : Based H W) :
    ∃ K t, Refines W K H ∧ Interior K W p t ∧
      D K W t ∅ ≤ 4 * D H W p ∅ ∧
      p * (∑ v ∈ W, blockedProb K W t v) ≤ 2 * D H W p ∅ ∧
      (∀ A, Refines W A K →
        stay K A W t * Real.exp ((p/8)*((blocked A W ∅ \ blocked K W ∅).card:ℝ)) ≤
          stay K A W (p/8)^2) ∧
      ∀ X ⊆ W, Legal K X →
        p * (newBlocks K W X).card ≤ 8 * X.card * Real.log 8 ∧
        (1/64:ℝ)^X.card * Real.exp ((p/8)*(newBlocks K W X).card) ≤ admission K W t X := by
  obtain ⟨K,t,he,hi,h₀,h₁⟩ := choose_time hp hh
  refine ⟨K,t,he,hi,h₀,?_,fun _ h => hi.gain hp.le h,fun _ hx hl =>
    ⟨hi.local_bound hp hu hx hl,hi.admit_full hp hu hx hl⟩⟩
  rwa [hi.sum hp]

/-- A check on the reduction, not an improvement over the best binary theorem. -/
theorem pair_check (hq : 0 < q) (he : 8*q ≤ p) (hu : p ≤ 1)
    (hr : ranked H W 2) (hw : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) :=
  density (binary V (by linarith) he) hq (by linarith) hu hr hw

end
end Flagship.Containers.Routing.Regular
