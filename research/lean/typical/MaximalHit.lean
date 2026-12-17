import ZeroCutoff

/-!
# Finding the best next forbidden clique by averaging
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}


def throughCount (A : Finset (Point n)) (Y : Point n) :=
  (A.filter (Y ⊆ ·)).card

theorem incidence (hA : A ⊆ layer j H) (i : ℕ) :
    (∑ E ∈ layer i H, (throughCount A E:ℝ)) = A.card*(j.choose i:ℝ) := by
  have he (X) (hx : X ∈ A) : (layer i H).filter (· ⊆ X) = X.powersetCard i := by
    obtain ⟨hm,_⟩ := mem_filter.mp (hA hx)
    ext E
    rw [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,(mem_filter.mp h.1).2⟩,fun h =>
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono h.1).trans
        (mem_filter.mp hm).2⟩,h.2⟩,h.1⟩⟩
  rw [←Nat.cast_sum,←Nat.cast_mul]
  apply congrArg Nat.cast
  unfold throughCount
  simp only [card_filter]
  rw [sum_comm,←smul_eq_mul,←sum_const]
  refine sum_congr rfl fun X hX => ?_
  rw [←card_filter,he X hX,card_powersetCard,uniform_layer H j _ (hA hX)]

theorem max_hit (hA : A ⊆ layer j H) (hne : A.Nonempty) (hi : i ≤ j)
    (hc : c*(layer i H).card ≤ j.choose i) :
    ∃ E ∈ layer i H, c*A.card ≤ (throughCount A E:ℝ) := by
  have hs := incidence hA i
  have h : (layer i H).Nonempty := by
    by_contra ht
    rw [not_nonempty_iff_eq_empty.mp ht,sum_empty] at hs
    have hx := card_pos.mpr hne
    have he := Nat.choose_pos hi
    exact (by positivity : 0 < (A.card:ℝ)*j.choose i).ne hs
  have hw := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) A.card)
  apply exists_le_of_sum_le (f:=fun _ => c*A.card) (g:=fun E => (throughCount A E:ℝ)) h
  rw [hs,sum_const,nsmul_eq_mul]
  linarith only [hw]

theorem ban_one (hA : A ⊆ layer j H) (hne : A.Nonempty) (hi : i ≤ j)
    (hc : c*(layer i H).card ≤ j.choose i) :
    ∃ E ∈ layer i H, ((avoids A {E}).card:ℝ) ≤ Real.exp (-c)*A.card := by
  obtain ⟨E,hE,hh⟩ := max_hit hA hne hi hc
  refine ⟨E,hE,?_⟩
  have he : avoids A {E} = A.filter (fun X => ¬ E ⊆ X) := by
    ext X
    simp only [avoids,mem_filter,Free,mem_singleton,forall_eq]
  rw [he]
  have hw : (throughCount A E:ℝ) + ((A.filter (fun X => ¬ E ⊆ X)).card:ℝ) = A.card := by
    exact_mod_cast (card_filter_add_card_filter_not (E ⊆ ·) (s:=A))
  linarith only [hh,hw,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-c))
    (Nat.cast_nonneg (α:=ℝ) A.card)]

end
end Typical.Survival
