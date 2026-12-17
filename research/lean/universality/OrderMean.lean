import OrderCuts

/-!
# Uniform sampling of maximal chains in the Boolean lattice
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

def paths (W : Finset V) : Finset (Finset (Finset V)) :=
  W.powerset.powerset.filter (Run W)

theorem belongs : P ∈ paths W ↔ Run W P := by
  rw [paths,mem_filter]
  exact and_iff_right_of_imp fun h => mem_powerset.mpr fun _ hs =>
    mem_powerset.mpr (h.within hs)

theorem present (W : Finset V) : (paths W).Nonempty := by
  induction W using Finset.induction_on with
  | empty => exact ⟨_,belongs.mpr .empty⟩
  | @insert v W hv ih =>
    obtain ⟨P,hp⟩ := ih
    exact ⟨_,belongs.mpr ((belongs.mp hp).grow hv)⟩

theorem pos_count (W : Finset V) : (0:ℝ) < (paths W).card :=
  Nat.cast_pos.mpr (card_pos.mpr (present W))

def mean (W : Finset V) (f : Finset (Finset V) → ℝ) :=
  (∑ P ∈ paths W, f P) / (paths W).card

theorem mean_const (W : Finset V) (c : ℝ) : mean W (fun _ => c) = c := by
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (pos_count W).ne']

theorem mean_order {g : Finset (Finset V) → ℝ} (h : ∀ P, Run W P → f P ≤ g P) :
    mean W f ≤ mean W g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (belongs.mp hi)) (pos_count W).le

theorem mean_eq {g : Finset (Finset V) → ℝ} (h : ∀ P, Run W P → f P = g P) :
    mean W f = mean W g := by
  rw [mean,mean,sum_congr rfl (fun i hi => h i (belongs.mp hi))]

theorem mean_add (W : Finset V) (f g : Finset (Finset V) → ℝ) :
    mean W (fun P => f P + g P) = mean W f + mean W g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_mul (W : Finset V) (c : ℝ) (f : Finset (Finset V) → ℝ) :
    mean W (fun P => c * f P) = c * mean W f := by
  rw [mean,mean,←mul_sum,mul_div_assoc]

theorem mean_sum {ι : Type*} (W : Finset V) (D : Finset ι)
    (g : ι → Finset (Finset V) → ℝ) :
    mean W (fun P => ∑ i ∈ D, g i P) = ∑ i ∈ D, mean W (g i) := by
  unfold mean;rw [sum_comm,sum_div]

theorem mean_perm {σ : Equiv.Perm V} (h : Local W σ) (f : Finset (Finset V) → ℝ) :
    mean W (fun P => f (send σ P)) = mean W f := by
  have hx (P : Finset (Finset V)) (hs : P ∈ paths W) : send σ P ∈ paths W := by
    have h' := (belongs.mp hs).rename σ σ.injective
    rw [h.image_eq] at h'
    exact belongs.mpr h'
  rw [mean,mean]
  congr 1
  refine sum_bij' (fun P _ => send σ P) (fun P _ => send σ.symm P) hx ?_
    (fun P _ => unsend σ P) (fun P _ => unsend σ.symm P) (fun _ _ => rfl)
  intro P hs
  have h' := (belongs.mp hs).rename σ.symm σ.symm.injective
  rw [h.inverse.image_eq] at h'
  exact belongs.mpr h'

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
