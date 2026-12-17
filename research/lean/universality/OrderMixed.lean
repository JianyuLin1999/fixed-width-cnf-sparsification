import OrderTransport

/-!
# A cut, an independent reserve and a uniform ordering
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

def mixed (W : Finset V) (p q : ℝ)
    (g : Finset V → Finset V → Finset (Finset V) → ℝ) :=
  coin W p fun B => coin W q fun F => mean W fun P => g B F P

variable {c h' : Finset V → Finset V → Finset (Finset V) → ℝ}

theorem mixed_order (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (le : ∀ B ⊆ W, ∀ F ⊆ W, ∀ P, Run W P → c B F P ≤ h' B F P) :
    mixed W p q c ≤ mixed W p q h' :=
  coin_mono hp hp' fun B hb => coin_mono hq hq' fun F hf => mean_order (le B hb F hf)

theorem mixed_add (W : Finset V) (p q : ℝ) (c h' : Finset V → Finset V → Finset (Finset V) → ℝ) :
    mixed W p q (fun B F P => c B F P + h' B F P) = mixed W p q c + mixed W p q h' := by
  unfold mixed
  simp_rw [mean_add,coin_plus]

theorem mixed_union (W : Finset V) (p q : ℝ) (g : Finset V → Finset (Finset V) → ℝ) :
    mixed W p q (fun B F P => g (B ∪ F) P) =
      coin W (p+q-p*q) (fun A => mean W fun P => g A P) := by
  exact coin_union W p q (fun A => mean W (g A))

theorem mixed_base (W : Finset V) (p q : ℝ) (g : Finset V → ℝ) :
    mixed W p q (fun B _ _ => g B) = coin W p g := by
  simp only [mixed,mean_const,coin_fixed]

theorem mixed_cut (W : Finset V) (p q : ℝ) (g : Finset V → ℝ) :
    mixed W p q (fun B F _ => g (B ∪ F)) = coin W (p+q-p*q) g := by
  simp only [mixed,mean_const,coin_union]

theorem mixed_path (W : Finset V) (p q : ℝ) (f : Finset (Finset V) → ℝ) :
    mixed W p q (fun B F P => f (early (B ∪ F) P)) = mean W f :=
  (mixed_union W p q fun X P => f (early X P)).trans (coin_early _ _ _)

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
