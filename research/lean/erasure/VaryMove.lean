import VaryPin

/-!
# The cost of changing both the red parameter and the forced set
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

theorem shrunk_lower (ha : 0 ≤ a) :
    a / 2^(23:ℕ) ≤ shrunk a * ((1:ℝ)/16)^4 := by
  have hh : 1/128 ≤ retain eighth := retain_lower
  unfold shrunk
  nlinarith only [mul_le_mul_of_nonneg_right hh ha]

variable [DecidableEq V]

theorem Chosen.drop (ht : Chosen W P p K f) (ha : 0 < a) (ha' : a < p)
    (hr : R ⊆ W) (hh : Decreases W h) :
    ex W a (red W p a f) (pinned R h) ≤ a^R.card * ex W a (red W p a f) h := by
  rw [red_pin (ha'.trans ht.prob.small) hr]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos ha _).le
  apply avg_le ha.le (ha'.trans ht.prob.small).le
  intro X hx
  have hn : red W p a (fun X => f (R ∪ X)) X ≤ red W p a f X :=
    avg_le (rem_pos ha' ht.prob.small).le (rem_lt ha' ht.prob.small).le
      (fun _ hy => ht.union_le hr (union_subset hx hy))
  exact mul_le_mul hn (hh.2 X (R ∪ X) subset_union_right (union_subset hr hx))
    (hh.1 _ (union_subset hr hx)) ((ht.prob.red ha ha').nn X hx)

theorem Chosen.pin_transport (ht : Chosen W P p K f) (ha : 0 < a) (ha' : a < p)
    (hr : R ⊆ W) (hs : S ∈ K) (hh : Decreases W h)
    (he : ∀ X, h (S ∪ X) = h X) :
    (a/2^(23:ℕ))^S.card * ex W a (red W p a f) (pinned R h) ≤
      a^R.card * ex W (shrunk a) (red W p (shrunk a) f) (pinned S h) := by
  have hs' := ht.ideal.ground hs
  have hb := (shrunk_lt ha).trans (ha'.trans ht.prob.small)
  have hn : 0 ≤ ex W a (red W p a f) (pinned R h) := by
    apply (ht.prob.red ha ha').lower
    intro X hx _
    unfold pinned; split <;> [exact hh.1 _ hx; exact le_rfl]
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (shrunk_lower ha.le) S.card) hn
  rw [mul_pow,←pow_mul] at hu
  rw [red_pin hb hs',show (fun X => h (S ∪ X)) = h from funext he]
  refine hu.trans ?_
  have hv := ht.drop ha ha' hr hh
  have hl := ht.move ha ha' hs hh
  have hp := pow_pos (shrunk_pos ha) S.card
  calc
    _ ≤ (shrunk a)^S.card * ((1/16:ℝ)^(4*S.card)) *
        (a^R.card * ex W a (red W p a f) h) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = a^R.card * ((shrunk a)^S.card * ((1/16:ℝ)^(4*S.card) *
        ex W a (red W p a f) h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp.le) (pow_pos ha _).le

end
end Flagship.Containers.Routing.Erasure
