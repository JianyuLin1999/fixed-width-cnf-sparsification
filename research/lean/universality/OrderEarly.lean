import OrderSplit

/-!
# A Bernoulli prefix followed by a fresh uniform order
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

theorem coin_early (W : Finset V) (p : ℝ) (f : Finset (Finset V) → ℝ) :
    coin W p (fun B => mean W (fun P => f (early B P))) = mean W f := by
  refine unique_mean W (fun g => coin W p (fun B => mean W (fun P => g (early B P))))
    ?_ ?_ ?_ ?_ f
  · exact fun _ _ eq => coin_match p fun _ hb => mean_eq fun _ hp => eq _ (hp.first_block hb)
  · dsimp
    simp_rw [mean_const,coin_fixed]
  · intro g h
    dsimp
    have eq (B : Finset V) :
        mean W (fun P => ∑ Q ∈ paths W, g Q * h Q (early B P)) =
          ∑ Q ∈ paths W, g Q * mean W (fun P => h Q (early B P)) := by
      rw [mean_sum W (paths W) (fun Q P => g Q * h Q (early B P))]
      exact sum_congr rfl fun i _ => mean_mul W _ _
    simp_rw [eq]
    rw [coin_sum _ W p (fun Q B => g Q * mean W (fun P => h Q (early B P)))]
    exact sum_congr rfl fun i _ => coin_factor _ _ _ _
  intro σ h g
  dsimp
  have eq (B : Finset V) :
      mean W (fun P => g (send σ (early B P))) =
        mean W (fun P => g (early (B.image σ) P)) := by
    simp_rw [early_move]
    exact mean_perm h (fun P => g (early (B.image σ) P))
  simp_rw [eq]
  simpa only [h.image_eq] using
    (coin_push σ.injective W p (fun B => mean W (fun P => g (early B P)))).symm

theorem Run.includes (hp : Run W P) (hb : B ⊆ W) : B ∈ early B P :=
  (early_split _).mpr (Or.inl (hp.restrict hb).last)

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
