import BarrierPenalty

/-!
# Finite Bernoulli identities for a cover lower bound
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

omit [DecidableEq V] in
theorem distributed {ι : Type*} (L : Finset ι) (W : Finset V) (p : ℝ) (f : ι → Finset V → ℝ) :
    coin W p (fun Y => ∑ i ∈ L, f i Y) = ∑ i ∈ L, coin W p (f i) := by
  simp only [coin,mul_sum]
  rw [sum_comm]

theorem flat (W : Finset V) (p x : ℝ) : coin W p (fun _ => x) = x := by
  induction W using Finset.induction_on with
  | empty => simp [coin]
  | @insert v W hv ih => rw [coin_insert hv,ih];ring

theorem present (hs : S ⊆ W) (p : ℝ) :
    coin W p (fun Y => if S ⊆ Y then 1 else 0) = p^S.card := by
  induction S using Finset.induction_on generalizing W with
  | empty => simp [flat]
  | @insert v S hv ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have he : S ⊆ W.erase v :=
      fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx),hs hx⟩
    have hz : coin (W.erase v) p (fun Y => if insert v S ⊆ Y then 1 else 0) = 0 := by
      unfold coin
      refine sum_eq_zero fun Y hy => ?_
      dsimp only
      rw [if_neg (fun hh : insert v S ⊆ Y =>
        notMem_erase v W (mem_powerset.mp hy (insert_subset_iff.mp hh).1)),mul_zero]
    rw [←insert_erase hw,coin_insert (notMem_erase v W),hz]
    simp only [insert_subset_insert_iff hv,card_insert_of_notMem hv,pow_succ,ih he]
    ring

omit [DecidableEq V] in
theorem compare (hp : 0 ≤ p) (hu : p ≤ 1) {f g : Finset V → ℝ}
    (h : ∀ X ⊆ W, f X ≤ g X) : coin W p f ≤ coin W p g :=
  sum_le_sum fun X hx => mul_le_mul_of_nonneg_left (h X (mem_powerset.mp hx))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _))

end
end Flagship.Containers.Routing.RatioBound.Barrier
