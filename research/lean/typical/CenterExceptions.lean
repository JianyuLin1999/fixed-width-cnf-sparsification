import CenteredMark

/-!
# A small set of vertices controls each adaptive marked row
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}


def exceptionalSize (t : ℕ) (e : ℝ) := 20*(t:ℝ)*2^t/e^2

theorem size_pos (t : ℕ) (e : ℝ) : 0 ≤ exceptionalSize t e := by
  unfold exceptionalSize
  positivity

theorem exception_estimate (he : 0 < e) (he' : e ≤ 1) (hi : i ≤ t) :
    (↑(2*exceptions i (Links.ratio i) e:ℕ):ℝ) ≤ exceptionalSize t e := by
  have hs : e^2 ≤ (2:ℝ)^t := (pow_le_one₀ he.le he').trans (one_le_pow₀ (by norm_num))
  have hu : 8/(e^2*Links.ratio i) = 8*2^i/e^2 := by rw [Links.ratio]; field_simp
  have hc : (↑⌈8/(e^2*Links.ratio i)⌉₊:ℝ) ≤ 10*2^t/e^2 := by
    rw [hu]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    rw [div_add_one (by positivity),div_le_div_iff_of_pos_right (by positivity)]
    have hh : (2:ℝ)^i ≤ 2^t := pow_le_pow_right₀ (by norm_num) hi
    linarith only [hs,hh,sq_nonneg e]
  rw [exceptions,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,exceptionalSize]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul hc (Nat.cast_le.mpr hi) (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def excessive (H : Graph n 2) (F : Finset (Point n)) (t i : ℕ) (e : ℝ) (X Y : Point n) :=
  3*e*2^t*(Links.ratio i*n) < |center H F X Y|

theorem center_exceptions (hn : 0 < n) (hc : Common (t+t) x H)
    (hx : 0 ≤ x) (he : 0 < e) (he' : e ≤ 1) (hx' : x ≤ e) (hes : 16*x ≤ e^2)
    (hi : i ≤ t) (F : Finset (Point n)) (Y : Point n) :
    ∃ B : Point n, (B.card:ℝ) ≤ exceptionalSize t e ∧ ∀ X : Point n,
      X.card = i → Y ⊆ X → excessive H F t i e X Y → ∃ v ∈ B, v ∈ X ∧ v ∉ Y := by
  by_cases hy : Y.card < i
  · obtain ⟨B,hB,hg⟩ := hc.sample hx (hx'.trans he') (Nat.sub_pos_of_lt hy)
      (by omega) hn he hes hx' (row F Y ∩ nexts H Y)
    refine ⟨B,(Nat.cast_le.mpr hB).trans (exception_estimate he he' (by omega)),?_⟩
    intro X hX hs hb
    have hh : ¬Disjoint (X \ Y) B := by
      intro hd
      have hg' := hg (X \ Y) (mem_sets.mpr (by rw [card_sdiff_of_subset hs,hX])) hd
      rw [inter_assoc,← nexts_union,union_sdiff_of_subset hs] at hg'
      exact hb.not_ge (center_typical hn hc hx' he.le hi hX hs hg')
    obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp hh
    exact ⟨v,hm,mem_sdiff.mp hv⟩
  refine ⟨∅,by rw [card_empty,Nat.cast_zero];exact size_pos _ _,?_⟩
  intro X hX hs hb
  exfalso
  have heq : Y = X := eq_of_subset_of_card_le hs (by omega)
  subst Y
  apply hb.not_ge
  apply center_typical hn hc hx' he.le hi hX Subset.rfl
  rw [hX,Nat.sub_self,show Links.ratio 0 = 1 by norm_num [Links.ratio],one_mul,sub_self,abs_zero]
  positivity

end
end Typical.Survival
