import SixWords

/-!
# Four unit tests and an extra class of payments
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

def pays (X : Finset I) (p : I) (R : Finset I) := Disjoint X R ∧ p ∈ R

theorem payments (X : Fin 4 → Finset I) (t : Fin 4 → I)
    (hr : ∀ d, a.row A (X d)) (ht : ∀ d, t d ∈ A ∧ t d ∉ X d)
    (hd : ∀ R, a.row A R → ∀ d e, pays (X d) (t d) R → pays (X e) (t e) R → d = e)
    (S : Finset I → Prop)
    (hs : ∀ R, a.row A R → ∀ d, pays (X d) (t d) R → S R)
    (G : Finset I → Prop) (hg : ∀ R, a.row A R → G R → S R)
    (he : ∀ R, a.row A R → G R → ∀ d, ¬ pays (X d) (t d) R) :
    4 + a.amt A G ≤ a.amt A S := by
  have hl : (4:ℝ) ≤ ∑ d : Fin 4, a.amt A (pays (X d) (t d)) := by
    have h : ∑ _d : Fin 4, (1:ℝ) ≤ ∑ d : Fin 4, a.amt A (pays (X d) (t d)) :=
      sum_le_sum fun d _ => a.at_point (hr d) (ht d).1 (ht d).2
    simpa using h
  refine (add_le_add hl (le_refl _)).trans ?_
  unfold amt
  rw [a.commute univ (fun d R => mark (pays (X d) (t d) R)),a.plus]
  refine a.less fun R h => ?_
  by_cases hu : ∃ d, pays (X d) (t d) R
  · obtain ⟨d,hp⟩ := hu
    have hn : ¬G R := fun hg => he R h hg d hp
    rw [sum_eq_single_of_mem d (mem_univ _) (fun e _ hn => no
      (fun h' => hn (hd R h e d h' hp)))]
    simp [hn,hp,hs R h d hp]
  push Not at hu
  rw [sum_eq_zero (fun d _ => no (hu d)),zero_add]
  by_cases h' : G R
  · simp [h',hg R h h']
  simp [h',mark_nn]

theorem bought (hp : a.row a.J P) (hi : i ∈ P) :
    a.z P = a.amt a.J (fun R => i ∉ R ∧ ¬Disjoint P R) := by
  have h : a.β a.J + a.z a.J = a.β a.J + a.x a.J P +
      a.amt a.J (fun R => i ∉ R ∧ ¬Disjoint P R) := by
    rw [a.total,a.total_omitted (hp.sub.1 hi),a.pool hp,amt,amt,amt,a.plus,a.plus]
    refine a.agree fun R _ => ?_
    by_cases d : Disjoint P R
    · simp [d,disjoint_left.mp d hi]
    by_cases h : i ∈ R <;> simp [d,h]
  linarith only [h,a.split hp.sub.1]

/-! ## Counting missing words before injectivity is known -/

def holes (P : Finset I) (M : Fin 4 → Finset I) : Finset Word :=
  univ \ P.image (word M)

theorem all_words : (univ : Finset Word).card = 16 := by decide

theorem word_entries (D : Finset Word) :
    ∑ w ∈ D, w.card = ∑ d : Fin 4, (D.filter fun w => d ∈ w).card := by
  have h (w : Word) : w.card = ∑ d : Fin 4, if d ∈ w then 1 else 0 := by
    rw [← sum_filter,show univ.filter (fun d => d ∈ w) = w by ext;simp]
    simp
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by rw [← sum_filter];simp

namespace Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Axes P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem absent_count (d : Fin 4) :
    ((holes P M).filter fun w => d ∈ w).card + (M d).card = 8 := by
  let D := (holes P M).filter fun w => d ∈ w
  let B := (M d).image (word M)
  have hd : Disjoint D B := by
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw'
    exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_image_of_mem _ (c.sub d hi))
  have e : D ∪ B = univ.filter (fun w : Word => d ∈ w) := by
    ext w
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · exact (mem_filter.mp h).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_word.mpr hi
    intro hw
    by_cases h : w ∈ P.image (word M)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_right D (mem_image_of_mem _ (mem_word.mp hw))
    exact mem_union_left B (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,hw⟩)
  have hc : ∀ d : Fin 4, (univ.filter fun w : Word => d ∈ w).card = 8 := by decide
  rw [← c.large_image d,← card_union_of_disjoint hd,e,hc]

theorem missing_point (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) (he : word M i = word M j)
    (hw : w ∈ holes P M) : w.card ≤ 1 := by
  obtain ⟨h₀,h₆⟩ := c.repeat_zero hi hj hne he
  have h : 0 < w.card := by
    by_contra! h'
    apply (mem_sdiff.mp hw).2
    exact mem_image.mpr ⟨i,hi,h₀.trans (card_eq_zero.mp (by omega)).symm⟩
  obtain ⟨d,hd⟩ := card_pos.mp h
  have ht := card_pos.mpr (show ((holes P M).filter fun x => d ∈ x).Nonempty from
    ⟨w,mem_filter.mpr ⟨hw,hd⟩⟩)
  have hl := h₆ d
  rw [card_sdiff_of_subset (c.sub d)] at hl
  have hu := c.absent_count d
  have hn : (P.image (word M)).card < P.card := lt_of_le_of_ne card_image_le
    (fun e => hne (card_image_iff.mp e hi hj he))
  have hh : 4 ≤ (holes P M).card := by
    unfold holes
    rw [card_sdiff_of_subset (subset_univ _),all_words];omega
  have h₁ : ∑ x ∈ holes P M, x.card ≤ 4 := by
    rw [word_entries]
    have h' : ∑ e : Fin 4, ((holes P M).filter fun x => e ∈ x).card ≤
        ∑ _e : Fin 4, (1:ℕ) := by
      refine sum_le_sum fun e _ => ?_
      have := c.absent_count e
      have := c.large e
      omega
    simpa using h'
  by_contra! hm
  have h₂ : ∑ _x ∈ holes P M, (1:ℕ) < ∑ x ∈ holes P M, x.card := by
    refine sum_lt_sum (fun x hx => ?_) ⟨w,hw,hm⟩
    apply card_pos.mpr
    apply nonempty_iff_ne_empty.mpr
    intro e
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,hi,h₀.trans e.symm⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at h₂
  omega

end Axes

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
