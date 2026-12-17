import PivotSupply

/-!
# Forcing a subset under a Bernoulli law
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}


theorem coin_force (he : E ⊆ W) (p : ℝ) (g : Finset V → ℝ) :
    coin W p (fun X => mark (E ⊆ X) * g X) =
      p^E.card * coin W p (fun X => g (E ∪ X)) := by
  induction E using Finset.induction_on generalizing W g with
  | empty => simp
  | @insert v E hv ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp he
    have hs : E ⊆ W.erase v :=
      fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx),h₂ hx⟩
    have hn : coin (W.erase v) p (fun X => mark (insert v E ⊆ X) * g X) = 0 := by
      unfold coin
      refine sum_eq_zero (fun X hX => ?_)
      have h : ¬insert v E ⊆ X := fun h =>
        notMem_erase v W (mem_powerset.mp hX (insert_subset_iff.mp h).1)
      simp [h]
    rw [←insert_erase h₁,coin_insert (notMem_erase v W),coin_insert (notMem_erase v W),hn]
    simp only [insert_subset_insert_iff hv,card_insert_of_notMem hv,pow_succ,insert_union,
      union_insert,insert_idem]
    rw [ih hs (fun X => g (insert v X))]
    ring

theorem pin_anti (hp : 0 ≤ p) (hp' : p ≤ 1) (he : E ⊆ W) (hg : Antitone g) :
    coin W p (fun X => mark (E ⊆ X) * g X) ≤ p^E.card * coin W p g := by
  rw [coin_force he]
  exact mul_le_mul_of_nonneg_left (coin_mono hp hp' (fun _ _ => hg subset_union_right))
    (by positivity)

end
end Flagship.Containers.Routing.Universality.Pivot
