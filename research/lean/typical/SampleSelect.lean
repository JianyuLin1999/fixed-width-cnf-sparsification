import SampleShield

/-!
# Deterministic selection with both a mass and an exceptional-set budget
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
variable {ι : Type*} {I : Finset ι} {f : ι → Point n}

theorem choose_two {u v : ι → ℝ} (hi : I.Nonempty) (hx : 0 < x) (hy : 0 < y)
    (hu : ∀ i ∈ I, 0 ≤ u i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (h₁ : avg I u ≤ x) (h₂ : avg I v ≤ y) :
    ∃ i ∈ I, u i ≤ 2*x ∧ v i ≤ 2*y := by
  have h : avg I (fun i => y*u i+x*v i) ≤ y*x+x*y := by
    rw [avg_add,avg_mul,avg_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hy.le) (mul_le_mul_of_nonneg_left h₂ hx.le)
  obtain ⟨i,hI,h'⟩ := avg_le_some hi h
  refine ⟨i,hI,le_of_mul_le_mul_left ?_ hy,le_of_mul_le_mul_left ?_ hx⟩
  · linarith only [h',mul_nonneg hx.le (hv i hI)]
  linarith only [h',mul_nonneg hy.le (hu i hI)]

theorem select_samples (I : Finset ι) (f : ι → Point n)
    (ha : Uniform A j) (hj : 1 ≤ j) (hq : 0 < q) (hb : 0 < b) :
    ∃ G ⊆ I.image f, mass q G ≤ (8*j/b)*∑ x ∈ I, q^(f x).card ∧
       avg A (fun X => flag (¬shaded I f G b X)) ≤ 2*Real.exp (-2*j) := by
  by_cases hi : I.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hi]
    refine ⟨∅,empty_subset _,by simp [mass],?_⟩
    have hh (X : Point n) : shaded ∅ f ∅ b X := by simp [shaded,marked,hb.le]
    simp [hh,avg,flag]
    positivity
  let t := ⌊4*j*I.card/b⌋₊
  have ht : (probes t I).Nonempty := card_pos.mp (by rw [card_probes];exact pow_pos (card_pos.mpr hi) _)
  have hp : 0 < (4*j/b)*∑ x ∈ I, q^(f x).card := by
    apply mul_pos (by positivity)
    exact sum_pos (fun _ _ => by positivity) hi
  have h : avg (probes t I) (fun w => avg A
      (fun X => flag (¬shaded I f (picked f w) b X))) ≤ Real.exp (-2*j) := by
    rw [avg_comm]
    exact avg_le (by positivity) fun X hx => shield_probe X hj (ha X hx) hb (Nat.lt_floor_add_one _)
  obtain ⟨w,hw,hm,hs⟩ := choose_two ht hp (Real.exp_pos _)
    (fun _ _ => mass_nn hq.le _) (fun _ _ => avg_nn (fun _ _ => flag_nn _))
    (picked_mass hi hq.le f hb (Nat.floor_le (by positivity))) h
  refine ⟨picked f w,?_,hm.trans_eq (by ring),hs⟩
  exact image_subset_iff.mpr (fun i _ => mem_image_of_mem _ (mem_probes.mp hw i))

end
end Typical.Survival
