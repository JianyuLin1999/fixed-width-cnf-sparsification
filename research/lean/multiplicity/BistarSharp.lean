import BistarParity

/-!
# For products of positive cliques, only the two whole parity classes need testing
-/
namespace Flagship.Binary.Stars.Balance
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {b t L : ℕ} {w w' : Pattern t b} {o : Option (Fin b)} {a : Fin b}
variable {S T : Finset (Assignment (t*b))} {r : ℝ}
local notation "rd" => Multiplicity.read
local notation "atp" => Multiplicity.pos

theorem upper_side (he : Expands S L) (r : ℝ) :
    (part S r).card ≤ 2*L*(part S (-r)).card := by
  refine (he (part S r) (filter_subset _ _)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro A ha
  obtain ⟨hs,B,hb,h⟩ := neighbour.mp ha
  exact mem_filter.mpr ⟨hs,(opposite h).trans (congrArg Neg.neg (mem_filter.mp hb).2)⟩

theorem lower_side (ht : T ⊆ models (blocks t b))
    (hm : mass t b r ≤ 2*L*mass t b (-r)) :
    (part T r).card ≤ 2*L*(part (neigh (models (blocks t b)) T) (-r)).card := by
  let U := models (blocks t b)
  have hu : neigh U T ⊆ U := filter_subset _ _
  have h : Across (indicator T) (indicator (neigh U T)) := by
    intro w w' hn
    by_cases hh : rd w ∈ T
    · have h' : rd w' ∈ neigh U T := neighbour.mpr ⟨model.mpr (legal w'),_,hh,hn⟩
      simp [indicator,h',hh]
    simp only [indicator,if_neg hh]
    split <;> norm_num
  have h₁ := normalized t b r _ _ h
  rw [side_eq ht,side_eq hu] at h₁
  by_cases hy : 0 < mass t b (-r)
  · have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
    have h₃ : ((part T r).card:ℝ) ≤
        2*L*((part (neigh U T) (-r)).card:ℝ) := by
      apply le_of_mul_le_mul_left _ hy
      exact h₂.trans_eq (by ring)
    exact_mod_cast h₃
  have hz : mass t b (-r) = 0 := le_antisymm (le_of_not_gt hy) (mass_nonneg ..)
  rw [hz,mul_zero,mass_eq] at hm
  have h₀ : (part T r).card ≤ (part U r).card :=
    card_le_card (filter_subset_filter _ ht)
  have h₄ : (part U r).card ≤ 0 := by exact_mod_cast hm
  exact h₀.trans (h₄.trans (Nat.zero_le _))

theorem whole :
    Expands (models (blocks t b)) L ↔
      mass t b 1 ≤ 2*L*mass t b (-1) ∧ mass t b (-1) ≤ 2*L*mass t b 1 := by
  constructor
  · intro h
    have hu := upper_side h (-1)
    rw [neg_neg] at hu
    rw [mass_eq,mass_eq]
    exact ⟨by exact_mod_cast upper_side h 1, by exact_mod_cast hu⟩
  rintro ⟨h₁,h₂⟩ T ht
  have hh := lower_side (r:=-1) ht (by rw [neg_neg]; exact h₂)
  rw [neg_neg] at hh
  rw [add_parts T,add_parts (neigh _ _),mul_add,add_comm (2*L*_)]
  exact Nat.add_le_add (lower_side ht h₁) hh

theorem product_test :
    (L:ℝ) ∈ prices t b 1 ↔
      ((b:ℝ)+1)^t + |1-(b:ℝ)|^t ≤ 2*L*(((b:ℝ)+1)^t - |1-(b:ℝ)|^t) := by
  rw [price_iff,criterion,whole,←abs_pow,←sub,←add]
  by_cases he : mass t b (-1) ≤ mass t b 1
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    constructor
    · rintro ⟨h₁,_⟩
      linarith
    intro h
    have h₁ : mass t b 1 ≤ 2*L*mass t b (-1) := by linarith
    exact ⟨h₁,he.trans (h₁.trans (mul_le_mul_of_nonneg_left he (by positivity)))⟩
  have hh := le_of_not_ge he
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  constructor
  · rintro ⟨_,h₂⟩
    linarith
  intro h
  have h₂ : mass t b (-1) ≤ 2*L*mass t b 1 := by linarith
  exact ⟨hh.trans (h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity))),h₂⟩

theorem partition_test :
    1 ∈ prices t b 1 ↔ 3*|1-(b:ℝ)|^t ≤ ((b:ℝ)+1)^t := by
  have h := product_test (L:=1) (t:=t) (b:=b)
  rw [Nat.cast_one] at h
  rw [h]
  constructor <;> intro <;> linarith

end
end Flagship.Binary.Stars.Balance
