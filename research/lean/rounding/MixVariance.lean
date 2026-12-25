import MixAverage

/-!
# A bounded differences estimate on words
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]

omit [Nonempty α] [Fintype α] in
theorem dist_cons (x y : α) (z w : Fin m → α) :
    hammingDist (Fin.cons x z : Fin (m+1) → α) (Fin.cons y w) =
      (if x = y then 0 else 1) + hammingDist z w := by
  unfold hammingDist
  simp only [card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,ne_eq,ite_not]

theorem cube_variance (f : (Fin m → α) → ℝ)
    (h : ∀ x y, f x ≤ f y + hammingDist x y) :
    Dual.avg (fun x => f x^2) ≤ Dual.avg f ^ 2 + m := by
  induction m with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin 0 → α))
    rw [show f = fun _ => f x from funext fun y => congrArg _ (Subsingleton.elim y x)]
    simp [average_const]
  | succ m ih =>
    let g (x : α) (z : Fin m → α) := f (Fin.cons x z)
    have hc : ∀ x, Dual.avg (fun z => (g x z)^2) ≤ Dual.avg (g x)^2 + m := fun x =>
      ih (g x) (fun z w => by simpa [g,dist_cons] using h (Fin.cons x z) (Fin.cons x w))
    have ho := oscillation (fun x => Dual.avg (g x)) (by
      intro x y
      rw [←average_shift]
      refine Dual.avg_mono fun z => ?_
      have hm := h (Fin.cons x z) (Fin.cons y z)
      rw [dist_cons,hammingDist_self] at hm
      unfold g
      split_ifs at hm <;> push_cast at hm <;> linarith)
    rw [Dual.avg_succ,Dual.avg_succ f]
    refine (Dual.avg_mono hc).trans ?_
    rw [average_shift]
    push_cast
    unfold g at *
    linarith

end
end Flagship.Containers.Routing.Rounding.Mixture
