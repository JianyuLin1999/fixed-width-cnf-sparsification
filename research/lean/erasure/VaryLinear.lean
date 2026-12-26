import VarySelection

/-!
# Fixing the projected density in the variational problem
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def liftLog (g : Finset V → ℝ) (X : Finset V) :=
  2 * avg X eighth (fun Y => log (g Y))

variable [DecidableEq V]

def drift (W : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  liftLog (proj W p eighth f)

theorem log_projection (hf : Density W p f) (g : Finset V → ℝ) :
    ex W p f (liftLog g) =
      2*ex W (p*eighth) (proj W p eighth f) (fun X => log (g X)) := by
  rw [proj_ex hf e_lt,← ex_scale]
  rfl

theorem drift_exact (hf : Density W p f) :
    ex W p f (drift W p f) = 2 * ent W (p*eighth) (proj W p eighth f) :=
  log_projection hf _

theorem Chosen.carries (ht : Chosen W P p K f) (hs : G ⊆ K) (hu : Trial W P p G g) :
    Supports W (proj W p eighth f) (proj W p eighth g) :=
  fun _ hx hm => ht.full (hs (hu.inside.proj hu.ideal hu.prob e_lt _ hx hm))

theorem Chosen.linear (ht : Chosen W P p K f) (hs : G ⊆ K) (hu : Trial W P p G g) :
    ent W p f - ex W p f (drift W p f) + 2*log (mass W (P/16) K) ≤
      ent W p g - ex W p g (drift W p f) + 2*log (mass W (P/16) G) := by
  have hh := ht.least hs hu
  have hm := gibbs (hu.prob.proj e_pos e_lt) (ht.prob.proj e_pos e_lt) (ht.carries hs hu)
  unfold action at hh
  rw [drift_exact ht.prob,drift,log_projection hu.prob]
  linarith

end
end Flagship.Containers.Routing.Erasure
