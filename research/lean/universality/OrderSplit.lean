import OrderInvariant

/-!
# Projective consistency for the random ordering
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

theorem part_move {σ : Equiv.Perm V} (h : Local A σ) (P : Finset (Finset V)) :
    send σ (part A P) = part A (send σ P) := by
  simp only [send,part,image_image,comp_def,image_inter _ _ σ.injective,h.image_eq]

theorem early_move (σ : Equiv.Perm V) (B : Finset V) (P : Finset (Finset V)) :
    send σ (early B P) = early (B.image σ) (send σ P) := by
  simp only [send,part,early,image_image,comp_def,image_inter _ _ σ.injective,image_union]

theorem mean_part (ha : A ⊆ W) (f : Finset (Finset V) → ℝ) :
    mean W (fun P => f (part A P)) = mean A f := by
  refine unique_mean A (fun g => mean W (fun P => g (part A P)))
    (fun _ _ eq => mean_eq (fun P hp => eq _ (hp.restrict ha))) (mean_const W 1) ?_ ?_ f
  · intro g h
    dsimp
    rw [mean_sum W (paths A) (fun Q P => g Q * h Q (part A P))]
    exact sum_congr rfl fun i _ => mean_mul W _ _
  intro σ h g
  dsimp
  simp_rw [part_move h]
  exact mean_perm (h.extends ha) (fun P => g (part A P))

omit [DecidableEq V] in
theorem coin_match {g h : Finset V → ℝ} (p : ℝ) (he : ∀ X ⊆ W, g X = h X) :
    coin W p g = coin W p h := by
  exact sum_congr rfl fun X hx => congrArg (_ * ·) (he X (mem_powerset.mp hx))

omit [DecidableEq U] in
theorem mean_coin (A : Finset U) (p : ℝ) (W : Finset V)
    (g : Finset (Finset V) → Finset U → ℝ) :
    mean W (fun P => coin A p (g P)) = coin A p (fun B => mean W (fun P => g P B)) := by
  simp only [mean,coin,sum_div,mul_sum,mul_div_assoc]
  rw [sum_comm]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
