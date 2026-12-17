import ExchangeResults

/-!
# A simultaneous approximation to the minimum deletion number
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

/-- Counts in every subset, including all illegal sets. -/
def Static (H : Graph V) (W : Finset V) (J : V → Graph V) (b : ℝ) : Prop :=
  Points W H J ∧ ∀ X ⊆ W, ((seen W J X).card : ℝ) ≤ b * edits H X

def notified (X : Finset V) (J : V → Graph V) (Y : Finset V) :=
  X.filter fun v => ¬ Legal (J v) (insert v Y)

theorem notified_count (X Y : Finset V) (J : V → Graph V) :
    alerts X J Y = ((notified X J Y).card : ℝ) := by
  rw [notified, ←sum_boole]
  exact sum_congr rfl fun v _ => by
    by_cases hv : Legal (J v) (insert v Y) <;> simp [fired,okay,hv]

theorem notified_bound (h : Static H W J b) (hb : 0 ≤ b)
    (hx : X ⊆ W) (hy : Y ⊆ X) (hl : Legal H I) :
    alerts X J Y ≤ (X \ I).card + b * (Y \ I).card := by
  let Z := Y ∪ (I ∩ X)
  have hz : Z ⊆ W := (union_subset hy inter_subset_right).trans hx
  have hsub : notified X J Y ⊆ (X \ I) ∪ seen W J Z := by
    intro v hv
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    by_cases hi : v ∈ I
    · have h₁ : insert v Y ⊆ Z := insert_subset
        (mem_union_right _ (mem_inter.mpr ⟨hi,hv⟩)) subset_union_left
      exact mem_union_right _ (mem_filter.mpr ⟨hx hv,fun hL => hh (hL.mono h₁)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hi⟩)
  have he : Z \ I = Y \ I := by ext; simp only [Z,mem_sdiff,mem_union,mem_inter]; tauto
  have ha : edits H Z ≤ ((Y \ I).card : ℝ) := by
    rw [←he]
    exact Nat.cast_le.mpr (clean_le hl Z)
  rw [notified_count]
  calc
    _ ≤ ((X \ I).card:ℝ) + ((seen W J Z).card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := add_le_add le_rfl ((h.2 Z hz).trans (mul_le_mul_of_nonneg_left ha hb))



end
end Flagship.Containers.Routing
