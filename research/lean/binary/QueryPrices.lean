import SeparateTargets

/-!
# Many different queries to the rest of the word cannot share a saving
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


variable {i : Fin m} {b₀ : Fin M}

theorem Regular.one_target (hy : Regular Y N a ρ) {j : Fin m} {v : Fin h}
    (hk : ∀ w ∈ Z, v ∈ Y (w j)) : (supportAt Z j).card ≤ a := by
  have hu := hy.point v
  rw [← freq_card] at hu
  apply le_trans _ hu
  apply card_le_card
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  exact mem_filter.mpr ⟨mem_univ _,hk w hw⟩

theorem Regular.two_targets (hy : Regular Y N a ρ) {j : Fin m} {v u : Fin h}
    (hv : v ≠ u) (hk : ∀ w ∈ Z, v ∈ Y (w j)) (hk' : ∀ w ∈ Z, u ∈ Y (w j)) :
    (supportAt Z j).card ≤ N := by
  have hu := hy.pair v u hv
  rw [← freq_card] at hu
  apply le_trans _ hu
  apply card_le_card
  intro b hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  exact mem_filter.mpr ⟨mem_univ _,hk w hw,hk' w hw⟩

theorem Flat.targets (hf : Flat I W q) (hy : Regular Y N a ρ)
    (hs : Slack h M N a T q) (hi : i ∈ I)
    (hz : Z ⊆ W) (he : ∀ w ∈ Z, w i = b₀) {D : Finset (Fin m × Fin h)}
    (ht : T ≤ D.card) (hd : ∀ p ∈ D, p.1 ∈ I ∧ p.1 ≠ i ∧ ∀ w ∈ Z, knows Y w p) :
    (Z.card:ℝ) ≤ W.card * (q*(N*q) + q*(a*q)^T) := by
  have hq := hs.nn
  have hu : a*q ≤ 1 := by nlinarith only [hs.two,show 0 ≤ (a:ℝ)*q by positivity]
  rw [mul_add,← mul_assoc (W.card:ℝ) q (N*q),← mul_assoc (W.card:ℝ) q ((a*q)^T)]
  by_cases hh : Set.InjOn Prod.fst (D : Set (Fin m × Fin h))
  · let J := D.image Prod.fst
    have hj : J ⊆ I := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact (hd p hp).1
    have hn : i ∉ J := by
      intro h
      obtain ⟨p,hp,he⟩ := mem_image.mp h
      exact (hd p hp).2.1 he
    have ht' : T ≤ J.card := ht.trans_eq (card_image_of_injOn hh).symm
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (hf.source hq hz hi he hj hn (a:=a) ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hu ht') (by positivity))
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact hy.one_target (v:=p.2) (hd p hp).2.2
  · unfold Set.InjOn at hh
    push Not at hh
    obtain ⟨⟨j,u⟩,hj,⟨d,v⟩,hdv,hj',hne⟩ := hh
    change j = d at hj'
    subst d
    have huv : u ≠ v := fun h => hne (congrArg (fun a => (j,a)) h)
    obtain ⟨hjI,hji,hu⟩ := hd (j,u) hj
    have hu' := hy.two_targets huv (j:=j) hu (hd (j,v) hdv).2.2
    have hv' := hf.source hq hz hi he (singleton_subset_iff.mpr hjI)
      (show i ∉ ({j} : Finset _) by simpa using Ne.symm hji)
      (a:=N) (fun l hl => (mem_singleton.mp hl).symm ▸ hu')
    rw [card_singleton,pow_one] at hv'
    exact hv'.trans (le_add_of_nonneg_right (by positivity))

end
end Flagship.Binary
