import OrderMean

/-!
# Uniqueness of an invariant linear functional on paths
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

theorem indicator_move (σ : Equiv.Perm V) (P Q : Finset (Finset V)) :
    mark (send σ P = send σ Q) = mark (P = Q) := by
  have hs : Injective (send σ) := fun _ _ he =>
    (unsend σ _).symm.trans ((congrArg (send σ.symm) he).trans (unsend σ _))
  simp only [hs.eq_iff]

theorem unique_mean (W : Finset V)
    (L : (Finset (Finset V) → ℝ) → ℝ)
    (eq : ∀ f g, (∀ P, Run W P → f P = g P) → L f = L g)
    (one : L (fun _ => 1) = 1)
    (lin : ∀ (f : Finset (Finset V) → ℝ) (g : Finset (Finset V) → Finset (Finset V) → ℝ), L (fun P => ∑ Q ∈ paths W, f Q * g Q P) =
      ∑ Q ∈ paths W, f Q * L (g Q))
    (inv : ∀ σ : Equiv.Perm V, Local W σ → ∀ f, L (fun P => f (send σ P)) = L f)
    (f : Finset (Finset V) → ℝ) :
    L f = mean W f := by
  obtain ⟨Q,hQ⟩ := present W
  let c := L (fun P => mark (P = Q))
  have ha (R) (hr : R ∈ paths W) : L (fun P => mark (P = R)) = c := by
    obtain ⟨σ,hσ,e⟩ := (belongs.mp hr).transitive (belongs.mp hQ)
    unfold c
    rw [←inv σ hσ (fun P => mark (P = Q))]
    exact eq _ _ fun P _ => by rw [←e,indicator_move]
  have hs (g : Finset (Finset V) → ℝ) : L g = (∑ R ∈ paths W, g R) * c := by
    rw [sum_mul]
    refine (eq g (fun P => ∑ R ∈ paths W, g R * mark (P = R)) ?_).trans ?_
    · intro P hp
      simp [mark,belongs.mpr hp]
    rw [lin g (fun R P => mark (P = R))]
    exact sum_congr rfl fun R hr => by rw [ha R hr]
  have hc := hs (fun _ => 1)
  rw [one,sum_const,nsmul_eq_mul,mul_one] at hc
  rw [hs f,mean,eq_div_iff (pos_count W).ne',mul_assoc,mul_comm c,←hc,mul_one]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
