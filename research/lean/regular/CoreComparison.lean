import CoreScore

/-!
# Comparison of conditional probabilities for all further downsets
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

/-- Conditional probability of remaining legal under a stricter collection. -/
def stay (K A : Graph V) (W : Finset V) (t : ℝ) :=
  Sprinkle.Z A W t ∅ / Sprinkle.Z K W t ∅

theorem Refines.blocks (h : Refines W A K) :
    blocked K W ∅ ⊆ blocked A W ∅ := by
  intro v hv
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h₀,fun hl => h₁ (h _ (insert_subset h₀ (empty_subset _)) hl)⟩

theorem Refines.stay_max (h : Refines W A K) (hp : 0 ≤ p) (hk : Legal K ∅) :
    stay K A W p ≤ 1 := by
  rw [stay,div_le_one (Z_pos hp hk W),start,start]
  apply law_mono hp
  intro Y hy
  by_cases h' : Legal A Y
  · simp [okay,h',h _ hy h']
  · simp only [okay,if_neg h']; split <;> norm_num

theorem stay_min (hp : 0 ≤ p) (K A : Graph V) (W : Finset V) :
    0 ≤ stay K A W p := div_nonneg (Z_nonneg hp _ _ _) (Z_nonneg hp _ _ _)

theorem stay_exp (hp : 0 ≤ p) (hk : Legal K ∅) (ha : Legal A ∅) (W : Finset V) :
    Real.exp (D K W p ∅ - D A W p ∅) = stay K A W p := by
  rw [D,D,neg_sub_neg,Real.exp_sub,Real.exp_log (Z_pos hp ha W),Real.exp_log (Z_pos hp hk W)]
  rfl

theorem Optimal.gain (hk : Optimal K W p) (hp : 0 ≤ p) (h : Refines W A K) :
    stay K A W p * Real.exp ((p/4)*((blocked A W ∅ \ blocked K W ∅).card:ℝ)) ≤
    stay K A W (p/4) ^ 2 := by
  by_cases ha : Legal A ∅
  · have hi := hk.prefer A ha h
    rw [←stay_exp hp hk.legal ha,←stay_exp (by positivity) hk.legal ha,
      card_sdiff_of_subset h.blocks,Nat.cast_sub (card_le_card h.blocks),
      sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    unfold fee at hi
    linarith
  · rw [stay,Z_zero ha,zero_div,zero_mul]
    exact sq_nonneg _

theorem Optimal.monotone (hk : Optimal K W p) (hp : 0 ≤ p) (h : Refines W A K) :
    stay K A W p ≤ stay K A W (p/4) := by
  have hu : 0 ≤ p/4 := by positivity
  exact (le_mul_of_one_le_right (stay_min hp _ _ _)
    (Real.one_le_exp_iff.mpr (by positivity))).trans
    ((hk.gain hp h).trans (pow_le_of_le_one (stay_min hu _ _ _)
      (h.stay_max hu hk.legal) (by decide)))

end
end Flagship.Containers.Routing.Regular
