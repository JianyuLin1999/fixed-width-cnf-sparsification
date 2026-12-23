import LiftSections
import BinaryRetention

/-!
# Rare zero supports and implications to free original coordinates
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

def zeros (Y : Alphabet h M) (W : Finset (Fin m → Fin M)) (i : Fin m) (v : Fin h) :=
  W.filter fun w => v ∈ Y (w i)

def cold (Y : Alphabet h M) (W : Finset (Fin m → Fin M)) (i : Fin m) :=
  univ.filter fun v => ((zeros Y W i v).card:ℝ) ≤ W.card/(2*h:ℝ)

theorem hot (hv : v ∉ cold Y W i) :
    (W.card:ℝ)/(2*h:ℝ) < (zeros Y W i v).card :=
  lt_of_not_ge fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem occurs_zero (hv : v ∉ cold Y W i) : (zeros Y W i v).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) (hot hv)))

def impliesZero (Y : Alphabet h M) (I : Finset (Fin m)) (W : Finset (Fin m → Fin M))
    (i : Fin m) :=
  univ.filter fun v => ∃ p : Fin m × Fin h, p.1 ∈ I ∧ p ≠ (i,v) ∧
    ∀ w ∈ W, v ∈ Y (w i) → knows Y w p

theorem few_implications (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hy : Regular Y N a ρ) (hs : Slack h M N a T q) (hp : 0 < ρ*h) :
    ((impliesZero Y I W i).card:ℝ) < (2*T+1)*(ρ*h) := by
  have hex : ∀ v : Fin h, ∃ p : Fin m × Fin h, v ∈ impliesZero Y I W i →
      p.1 ∈ I ∧ p ≠ (i,v) ∧ ∀ w ∈ W, v ∈ Y (w i) → knows Y w p := by
    intro v
    by_cases hv : v ∈ impliesZero Y I W i
    · obtain ⟨p,hp⟩ := (mem_filter.mp hv).2
      exact ⟨p,fun _ => hp⟩
    exact ⟨(i,v),fun h => (hv h).elim⟩
  choose f h using hex
  have hq : Queries Y I W i (impliesZero Y I W i) f :=
    ⟨fun v hv => (h v hv).1,fun v hv => (h v hv).2.1,fun v hv => (h v hv).2.2⟩
  exact hq.scarce hf hw hi hy hs hp

/-- A set of at least ρh vertices captures nearly every word in the section. -/
theorem capture (hf : Flat I W q) (hi : i ∈ I)
    (hy : Regular Y N a ρ) (hq : 0 ≤ q) {E : Finset (Fin h)}
    (hE : ρ*h ≤ E.card) :
    W.card*(1-q*(4*h:ℝ)) ≤ ((E.biUnion (zeros Y W i)).card:ℝ) := by
  let A := unitsAt W i (avoids Y E)
  let S := E.biUnion (zeros Y W i)
  have hl : W ⊆ A ∪ S := by
    intro w hw
    by_cases ha : Disjoint E (Y (w i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
    obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hw,h⟩⟩)
  have ha : (A.card:ℝ) ≤ W.card*q*(4*h:ℝ) :=
    (hf.count hi _).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hy.avoid_bound hE) (by positivity))
  have hh : (W.card:ℝ) ≤ A.card+(S.card:ℝ) := by
    exact_mod_cast (card_le_card hl).trans (card_union_le _ _)
  change W.card*(1-q*(4*h:ℝ)) ≤ (S.card:ℝ)
  linarith only [ha,hh]

theorem few_cold (hf : Flat I W q) (hw : W.Nonempty) (hi : i ∈ I)
    (hy : Regular Y N a ρ) (hq : 0 ≤ q) (hh : 0 < h) (hs : q*(4*h:ℝ) < 1/2) :
    ((cold Y W i).card:ℝ) < ρ*h := by
  by_contra! hl
  let E := cold Y W i
  have hu : ((E.biUnion (zeros Y W i)).card:ℝ) ≤ W.card/2 := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => (W.card:ℝ)/(2*h:ℝ))
      (fun _ h => (mem_filter.mp h).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have h₁ : E.card ≤ h := (card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have hl' := (capture hf hi hy hq hl).trans hu
  have hp : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  linarith only [hl',mul_lt_mul_of_pos_left hs hp]

end
end Flagship.Binary.Lift
