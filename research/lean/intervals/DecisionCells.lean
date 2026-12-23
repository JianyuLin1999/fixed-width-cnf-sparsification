import DecisionWorst

/-!
# Exact cells and a bound charged to the complement of the container
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

/-- A positive initial excess is paid as well as the fingerprint. -/
def excess (t β : ℝ) (H : Graph V) (W : Finset V) :=
  max 0 (loss t H W - β * Real.log (1+t) * W.card)

theorem priced {T C A : Finset V} (h : T ⊆ C)
    (hpay : charge t β T C ≤ localBudget t β H ∅ W A) :
    (β * Real.log (1+t) - Real.log (1-β)) * T.card + excess t β H A ≤
      base t β * ((W.card:ℝ) - C.card) := by
  have eq : ((C \ T).card:ℝ) = C.card - (T.card:ℝ) := by
    rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  have hw : sectionMass t H ∅ A = downMass t (Legal H) A := by
    simp [sectionMass]
  unfold charge localBudget budget at hpay
  rw [eq, card_empty, Nat.cast_zero, mul_zero, zero_add,hw,← sub_le_iff_le_add,le_min_iff] at hpay
  unfold yes base at hpay
  unfold excess loss base
  rw [add_max, max_le_iff]
  constructor <;> linarith only [hpay.1,hpay.2]

/-- The leaf condition is on the residual hypergraph after forcing T. -/
theorem intervals (ht : 0 < t) (hb : β < 1) (H : Graph V) (W : Finset V) :
    ∃ f g : Finset V → Finset V, ∀ I, I ⊆ W → Legal H I →
      f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧
      (∀ J, Legal H J → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
      (∀ A ⊆ W, (β * Real.log (1+t) - Real.log (1-β)) * (f I).card + excess t β H A ≤
        base t β * ((W.card:ℝ) - (g (f I)).card)) ∧
      ∀ B ⊆ g (f I) \ f I, loss t (residual H (f I) B) B ≤
        β * Real.log (1+t) * B.card := by
  obtain ⟨D,hD,hm⟩ := minimum H ∅ W t β
  obtain ⟨f,g,h⟩ := build (H:=H) ht hb (disjoint_empty_left W) D hD
  refine ⟨f,g,fun I hw hi => ?_⟩
  obtain ⟨_,ha,hc,hd,he,hf,hg⟩ := h I hi (empty_subset _) (by simpa using hw)
  refine ⟨ha,hc,by simpa using hd,he,
    fun A hA => priced (ha.trans hc) (hf.trans (hm A hA)),?_⟩
  intro B hB
  have hp := hg B hB
  unfold loss
  rw [residual_mass]
  unfold base at hp
  linarith only [hp]

end Decision
end
end Flagship.Containers.Routing
