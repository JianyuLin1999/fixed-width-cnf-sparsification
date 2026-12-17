import PairedInputs

/-!
# Every dense subset of either alphabet at once
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X Y L R : Type} [Fintype L] [Fintype R] {P : Side X L} {Q : Side Y R}
  {q m a b β η ρ : ℝ} {H : Matrix L R}

omit [Fintype L] [Fintype R] in
theorem low_left (P : Side X L) (Q : Side Y R) (H : Matrix L R) (U : Finset L) (η : ℝ) :
    (((pairs P Q H).filter fun p => hits (P.label p.1) U ≤ η).card:ℝ) =
      ∑ x ∈ P.base with hits (P.label x) U ≤ η, number Q.base (joinLabels P Q x) H := by
  rw [← row_count]
  unfold pairs number survivors
  congr 2
  ext p
  rw [mem_filter,mem_filter,mem_filter,mem_product,mem_product,mem_filter]
  simp only [incid,leftLabels,rightLabels,joinLabels]
  tauto

omit [Fintype L] [Fintype R] in
theorem low_right (P : Side X L) (Q : Side Y R) (H : Matrix L R) (U : Finset R) (η : ℝ) :
    (((pairs P Q H).filter fun p => hits (Q.label p.2) U ≤ η).card:ℝ) =
      ∑ y ∈ Q.base with hits (Q.label y) U ≤ η, number P.base (fun x => joinLabels P Q x y) H := by
  rw [← column_count _ _ (joinLabels P Q)]
  unfold pairs number survivors
  congr 2
  ext p
  rw [mem_filter,mem_filter,mem_filter,mem_product,mem_product,mem_filter]
  simp only [incid,leftLabels,rightLabels,joinLabels]
  tauto

theorem low_control (hp : P.Base m) (hq : Q.Base m)
    (hc : P.Covers q m b ρ η) (hd : Q.Covers q m b ρ η) (hb : 0 ≤ b)
    (H : Matrix L R) (s : Record L R) (hs : Fat ρ s) :
    (((pairs P Q H).filter fun p => low η (leftLabels P p) (rightLabels Q p) s).card:ℝ)^2 ≤
      b * both P Q q m H := by
  cases s with
  | inl U =>
    rw [show ((pairs P Q H).filter fun p => low η (leftLabels P p) (rightLabels Q p) (.inl U)) =
      ((pairs P Q H).filter fun p => hits (P.label p.1) U ≤ η) from filter_congr fun _ _ => Iff.rfl,
      low_left,both]
    exact (few_control (Q:=Q) hp hc hb (joinLabels P Q) H hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (energy_nn Q P (fun y x => joinLabels P Q x y) q m H)) hb)
  | inr U =>
    rw [show ((pairs P Q H).filter fun p => low η (leftLabels P p) (rightLabels Q p) (.inr U)) =
      ((pairs P Q H).filter fun p => hits (Q.label p.2) U ≤ η) from filter_congr fun _ _ => Iff.rfl,
      low_right,both]
    exact (few_control (Q:=P) hq hd hb (fun y x => joinLabels P Q x y) H hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (energy_nn P Q (joinLabels P Q) q m H)) hb)

theorem energy_spread (hp : P.Base m) (hq : Q.Base m)
    (hc : P.Covers q m b ρ η) (hd : Q.Covers q m b ρ η) (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (hm : 128*a^7*b ≤ β^2)
    (hn : target P Q q m / 2 ≤ countPairs P Q H)
    (he : both P Q q m H ≤ 32*a^7 * target P Q q m ^ 2) :
    Spread (leftLabels P) (rightLabels Q) (pairs P Q H) ρ η β := by
  intro s hs
  have h₀ := target_pos hp hq q
  have hh := pow_le_pow_left₀ (by positivity) hn 2
  apply le_of_sq_le_sq _ (by positivity)
  apply (low_control hp hq hc hd hb H s hs).trans
  rw [mul_pow]
  change _ ≤ β^2 * (countPairs P Q H)^2
  linarith only [mul_le_mul_of_nonneg_left he hb,
    mul_le_mul_of_nonneg_right hm (sq_nonneg (target P Q q m)),
    mul_le_mul_of_nonneg_left hh (sq_nonneg β)]

end
end Robust
