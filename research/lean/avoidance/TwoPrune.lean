import TwoLaw

/-!
# Prune an entire downset using a probability difference
-/
namespace Flagship.Containers.Routing.DualTime
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- The event lost through the next exclusion has a favorable likelihood ratio. -/
theorem compare (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : X ⊆ W)
    (hc : chance (a+b) ≤ Real.exp z * chance a)
    (hn : x + z*X.card ≤ b*(blocked K W X).card) :
    law W (a+b) (okay K) - law W (a+b) (okay (insert X K)) ≤
    Real.exp (-x) * (law W a (okay K) - law W a (okay (insert X K))) := by
  rw [deletion hx,deletion hx]
  have hu := Z_nonneg ha K W X
  have hv := Z_nonneg (add_nonneg ha hb) K W X
  have hp := chance_nn ha
  calc
    _ ≤ (Real.exp z * chance a)^X.card * (Real.exp ((blocked K W X).card * -b)
        * Sprinkle.Z K W a X) :=
      mul_le_mul (pow_le_pow_left₀ (chance_nn (by positivity)) hc _) (pressure ha hb _ _ _)
        hv (by positivity)
    _ = Real.exp (X.card * z + (blocked K W X).card * -b) *
        (chance a^X.card * Sprinkle.Z K W a X) := by
      rw [Real.exp_add,Real.exp_nat_mul z,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

def diff (H : Graph V) (W : Finset V) (a b x : ℝ) : ℝ :=
  law W (a+b) (okay H) - Real.exp (-x)*law W a (okay H)

theorem prune (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : chance (a+b) ≤ Real.exp z * chance a)
    (hd : 0 < diff H W a b x) :
    ∃ K, H ⊆ K ∧ Legal K ∅ ∧ diff H W a b x ≤ diff K W a b x ∧
      ∀ X ⊆ W, Legal K X → b*(blocked K W X).card ≤ x+z*X.card := by
  induction e : (inputs H W).card using Nat.strong_induction_on generalizing H with
  | h n ih =>
    have he : Legal H ∅ := by
      by_contra h
      rw [diff,←start,←start,Z_zero h,Z_zero h] at hd
      linarith
    by_cases h : ∀ X ⊆ W, Legal H X → b*(blocked H W X).card ≤ x+z*X.card
    · exact ⟨H,Subset.rfl,he,le_rfl,h⟩
    push Not at h
    obtain ⟨X,hx,hl,hn⟩ := h
    have hu : diff H W a b x ≤ diff (insert X H) W a b x := by
      unfold diff
      linarith [compare ha hb hx hc hn.le]
    have hh := card_lt_card (reject_smaller hx hl)
    rw [e] at hh
    obtain ⟨K,hK,hlK,hg,hs⟩ := ih _ hh (hd.trans_le hu) rfl
    exact ⟨K,(subset_insert ..).trans hK,hlK,hu.trans hg,hs⟩

end
end Flagship.Containers.Routing.DualTime
