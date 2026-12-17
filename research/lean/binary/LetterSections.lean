import SparseDesign

/-!
# Restoring all small marginals by maximizing the relative density
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


def Frozen (I : Finset (Fin m)) (W : Finset (Fin m → Fin M)) : Prop :=
  ∀ w ∈ W, ∀ v ∈ W, ∀ i ∉ I, w i = v i

def Flat (I : Finset (Fin m)) (W : Finset (Fin m → Fin M)) (q : ℝ) : Prop :=
  ∀ J ⊆ I, ∀ Z ⊆ W, (∀ w ∈ Z, ∀ v ∈ Z, ∀ i ∈ J, w i = v i) →
    (Z.card:ℝ) ≤ W.card * q^J.card

def score (L : Finset (Fin m)) (B : ℝ) (I : Finset (Fin m))
    (W : Finset (Fin m → Fin M)) : ℝ :=
  (W.card:ℝ) * B^(L ∩ I).card / (M:ℝ)^I.card

theorem Frozen.le (h : Frozen I W) : W.card ≤ M^I.card := by
  let f : (Fin m → Fin M) → (I → Fin M) := fun w i => w i
  have hh : Set.InjOn f (W : Set _) := by
    intro w hw v hv he
    funext i
    by_cases hi : i ∈ I
    · exact congrFun he ⟨i,hi⟩
    · exact h _ hw _ hv i hi
  simpa using (card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) hh)

theorem score_le (hp : 0 < M) (hb : 1 ≤ B) (hj : J ⊆ I)
    (hs : score L B (I \ J) Z ≤ score L B I W) :
    (Z.card:ℝ) ≤ W.card * (B / M)^J.card := by
  have hbp := zero_lt_one.trans_le hb
  rw [score,score,← inter_sdiff_assoc,← card_sdiff_add_card_eq_card hj,
    ← card_sdiff_add_card_inter (L ∩ I) J,pow_add,pow_add] at hs
  have hh : (Z.card:ℝ) ≤ W.card * (B^((L ∩ I) ∩ J).card / (M:ℝ)^J.card) := by
    field_simp at hs ⊢
    linarith only [hs]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb
    (card_le_card inter_subset_right)) (by positivity)

end
end Flagship.Binary
