import BlockLayers

/-!
# An opposite lower curve for the same sound piece
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {B : ℝ} {Y : Alphabet h M} {V : CNF (m*h)}

theorem many_high (hh : 0 < h) (ha : 0 < α) (hu : α < 1)
    (hl : ((deficient Y V (α^2)).card:ℝ) < x*m) :
    (1-α)*(1-x)*(m*h:ℕ) < ((high (V ∩ input m Y) ((1-α)*h)).card:ℝ) := by
  let L := deficient Y V (α^2)
  let Q := univ \ L
  have hq : (Q.card:ℝ) + (L.card:ℝ) = m := by
    have hs := card_sdiff_add_card_eq_card (subset_univ L)
    rw [card_univ,Fintype.card_fin] at hs
    exact_mod_cast hs
  have hc : (1-x)*m < Q.card := by
    change (L.card:ℝ) < x*m at hl
    linarith only [hq,hl]
  rw [← layer_total,Nat.cast_mul,Nat.cast_sum]
  calc
    _ = (1-x)*m * ((1-α)*h) := by ring
    _ < Q.card * ((1-α)*h) := mul_lt_mul_of_pos_right hc
      (mul_pos (sub_pos.mpr hu) (by positivity))
    _ = ∑ _i ∈ Q, ((1-α)*h) := by simp
    _ ≤ ∑ i ∈ Q, ((layer Y V α i).card:ℝ) :=
      sum_le_sum (fun i hi => layer_count hh ha i (mem_sdiff.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

/-- A single member must incur both the clause count and the tail of
positive occurrences. Only original input clauses are charged. -/
def Dominates (F G : CNF n) (ε x α : ℝ) :=
  n*((1-α)*x*(1-x)*scale ε/2) < ((G ∩ F).card:ℝ) ∧
  (1-α)*(1-x)*n < ((high (G ∩ F) ((1-α)*x*scale ε)).card:ℝ)

theorem Dominates.mono {G' : CNF n} (hd : Dominates F G ε x α) (hs : G ∩ F ⊆ G' ∩ F) :
    Dominates F G' ε x α :=
  ⟨hd.1.trans_le (Nat.cast_le.mpr (card_le_card hs)),hd.2.trans_le
    (Nat.cast_le.mpr (card_le_card (high_more hs le_rfl)))⟩

theorem strong_piece (hh : 0 < h) (ha : 0 < α) (hu : α < 1) (hx : x ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) (ht : δ ≤ α) (hs : (1-α)*x*scale ε ≤ (1-δ)*h)
    (hl : ((deficient Y V (δ^2)).card:ℝ) < x*m) :
    Dominates (input m Y) V ε x α := by
  have hd2 : δ^2 < 1 := by nlinarith
  have he := many_high hh hd hd' hl
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (retained_size hl hh hd2)
    have hb := hs.trans (mul_le_mul_of_nonneg_right (show 1-δ ≤ 1-δ^2 by nlinarith)
      (Nat.cast_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hx)]
  apply lt_of_le_of_lt _ (he.trans_le (Nat.cast_le.mpr (card_le_card (high_more Subset.rfl hs))))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [ht]) (sub_nonneg.mpr hx)) (Nat.cast_nonneg _)

end
end Flagship.Binary.Paper
