import TranscriptCost

/-!
# The two possible charges at a step of the transcript
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section

abbrev Record (L R : Type) := Finset L ⊕ Finset R

variable {L R : Type} [Fintype R] {G : Matrix L R} {θ z : ℝ}
  {U A : Finset L} {V Z : Finset R} {a : L} {q : ℕ} {s : Record L R}

def Pays (G : Matrix L R) (θ z : ℝ) (U : Finset L) (V : Finset R) (q : ℕ)
    (A : Finset L) (Z : Finset R) : Record L R → Prop
  | .inl D => θ*z*hits A D ≤ θ*z*(hits A U+q) + loss G A U Z
  | .inr D => hits Z D ≤ hits Z V + θ*(size R - V.card)

def takeRow (G : Matrix L R) (θ : ℝ) (A : Finset L) (Z V : Finset R) (a : L) :=
  a ∈ A ∧ hits Z (rows G a \ V) ≤ θ*(rows G a \ V).card

theorem skip (ha : a ∉ U) (hz : z ≤ (rows G a \ V).card) (hθ : 0 ≤ θ)
    (hs : ¬takeRow G θ A Z V a) (ht : Pays G θ z (insert a U) V q A Z s) :
    Pays G θ z U V q A Z s := by
  cases s with
  | inr => exact ht
  | inl D =>
    simp only [Pays,hits_add A U ha] at *
    by_cases h : a ∈ A
    · rw [if_pos h] at ht
      have hc := loss_pay G Z V ha h hz hθ (lt_of_not_ge fun he => hs ⟨h,he⟩)
      linarith only [ht,hc]
    rw [if_neg h,add_zero] at ht
    exact ht.trans (add_le_add_right (loss_decreases G A U Z a) _)

theorem take (ha : a ∉ U) (hs : takeRow G θ A Z V a)
    (ht : Pays G θ z (insert a U) (V ∪ (rows G a \ V)) q A Z s) :
    Pays G θ z U V (q+1) A Z s := by
  cases s with
  | inl D =>
    simp only [Pays,hits_add A U ha,if_pos hs.1,Nat.cast_add,Nat.cast_one] at *
    linarith only [ht,loss_decreases G A U Z a]
  | inr D =>
    rw [Pays,card_union_of_disjoint disjoint_sdiff_self_right,Nat.cast_add] at ht
    rw [Pays]
    linarith only [ht,hits_union Z V (rows G a \ V),hs.2]

theorem room_for_take (h : size R < V.card + ((q:ℝ)+1)*z)
    (hz : z ≤ (rows G a \ V).card) :
    0 < q ∧ size R < ((V ∪ (rows G a \ V)).card:ℝ) + ((q-1:ℕ)+1:ℝ)*z := by
  have hv : ((V ∪ (rows G a \ V)).card:ℝ) ≤ size R := Nat.cast_le.mpr (card_le_univ _)
  rw [card_union_of_disjoint disjoint_sdiff_self_right,Nat.cast_add] at *
  have hq : 0 < q := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.cast_zero] at h
    linarith only [h,hv,hz]
  rw [Nat.cast_sub hq,Nat.cast_one]
  exact ⟨hq,by linarith only [h,hz]⟩

end
end Robust
