import UniversalTail

/-!
# Two independent Bernoulli rounds and monotonicity
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

omit [DecidableEq V] in
theorem coin_mono (hp : 0 ≤ p) (hu : p ≤ 1) (hf : ∀ X ⊆ W, f X ≤ g₀ X) :
    coin W p f ≤ coin W p g₀ := by
  unfold coin
  have h := sub_nonneg.mpr hu
  exact sum_le_sum fun X hx => mul_le_mul_of_nonneg_left (hf X (mem_powerset.mp hx))
    (by positivity)

theorem coin_fixed (W : Finset V) (p x : ℝ) :
    coin W p (fun _ => x) = x := by
  induction W using Finset.induction_on with
  | empty => simp [coin]
  | @insert v W hv ih => rw [coin_insert hv,ih];ring

omit [DecidableEq V] in
theorem coin_plus (W : Finset V) (p : ℝ) (f g : Finset V → ℝ) :
    coin W p (fun X => f X + g X) = coin W p f + coin W p g := by
  simp [coin,mul_add,sum_add_distrib]

omit [DecidableEq V] in
theorem coin_linear (W : Finset V) (p x y : ℝ) (f g : Finset V → ℝ) :
    coin W p (fun X => x*f X + y*g X) = x*coin W p f + y*coin W p g := by
  unfold coin
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem coin_twice (W : Finset V) (p : ℝ) (f : Finset V → ℝ) :
    coin W p (fun X => coin W p (fun Y => f (X ∪ Y))) =
      coin W (2*p-p^2) f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin]
  | @insert v W hv ih =>
    simp only [coin_insert hv,union_insert,insert_union,insert_idem]
    rw [coin_linear W p _ _ (fun X => coin W p (fun Y => f (X ∪ Y)))
      (fun X => coin W p (fun Y => f (insert v (X ∪ Y)))),
      coin_linear W p _ _ (fun X => coin W p (fun Y => f (insert v (X ∪ Y))))
      (fun X => coin W p (fun Y => f (insert v (X ∪ Y)))),
      ih,ih (fun X => f (insert v X))]
    ring

theorem coin_decreasing (hp : 0 ≤ p) (hq : p ≤ q) (hu : q ≤ 1)
    (hf : Antitone f) (W : Finset V) : coin W q f ≤ coin W p f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin]
  | @insert v W hv ih =>
    let g := fun X : Finset V => f (insert v X)
    have hg : Antitone g := fun _ _ h => hf (insert_subset_insert v h)
    have hh : coin W p g ≤ coin W p f :=
      coin_mono hp (hq.trans hu) (fun X _ => hf (subset_insert v X))
    rw [coin_insert hv,coin_insert hv]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (ih hg) (hp.trans hq))).trans ?_
    dsimp only [g] at *
    linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh)]

end Sprinkle

end
end Flagship.Containers.Routing
