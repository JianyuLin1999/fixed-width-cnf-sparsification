import SixAxes

/-!
# Choosing one large side in each of four directions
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

structure Axes (P : Finset I) (U : Fin 4 → Finset I) : Prop where
  wide : a.Wide P
  mem : ∀ i, U i ∈ a.sides P
  large : ∀ i, 7 ≤ (U i).card
  inj : Injective U
  distinct : ∀ i j, U i ≠ P \ U j
  cover : ∀ A ∈ a.sides P, ∃ i, A = U i ∨ A = P \ U i

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem choose_axes : ∃ U, a.Axes P U := by
  let D := a.sides P
  have hD : D.card = 8 := by
    obtain ⟨H,hh,he⟩ := b.large
    exact b.sides_count hh he (b.within hh he)
  let index (A : Finset I) : ℕ :=
    if h : A ∈ D then (D.equivFin ⟨A,h⟩).val else 0
  let pick (A : Finset I) := 7 ≤ A.card ∧
    ((P \ A).card < 7 ∨ index A < index (P \ A))
  have ho (A) (ha : A ∈ D) : pick (P \ A) ↔ ¬pick A := by
    have hs := (a.mem_sides.mp ha).1
    have hb : P \ A ∈ D := b.opp ha
    have h : index A ≠ index (P \ A) := by
      unfold index
      rw [dif_pos ha,dif_pos hb]
      intro h
      have e : A = P \ A := congrArg Subtype.val (D.equivFin.injective (Fin.ext h))
      obtain ⟨i,hi⟩ := hs.ne
      exact (mem_sdiff.mp (e ▸ hi : i ∈ P \ A)).2 hi
    have := b.tall ha
    unfold pick
    rw [Finset.sdiff_sdiff_eq_self hs.sub.1]
    omega
  let E := D.filter pick
  have he : E.card = 4 := by
    have ht : E.card = (D.filter (fun A => ¬pick A)).card := by
      refine card_bij' (fun A _ => P \ A) (fun A _ => P \ A) ?_ ?_ ?_ ?_
      · intro A ha
        obtain ⟨ha,h⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨b.opp ha,fun hx => (ho A ha).mp hx h⟩
      · intro A ha
        obtain ⟨ha,h⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨b.opp ha,(ho _ ha).mpr h⟩
      · intro A ha
        exact Finset.sdiff_sdiff_eq_self (a.mem_sides.mp (mem_filter.mp ha).1).1.sub.1
      intro A ha
      exact Finset.sdiff_sdiff_eq_self (a.mem_sides.mp (mem_filter.mp ha).1).1.sub.1
    have hc := card_filter_add_card_filter_not (s:=D) pick
    rw [← ht,hD] at hc
    change E.card + E.card = 8 at hc
    omega
  let f := (equivFinOfCardEq he).symm
  have hu (d : Fin 4) : (f d).val ∈ D ∧ pick (f d).val := mem_filter.mp (f d).property
  refine ⟨fun d => (f d).val,b,fun d => (hu d).1,fun d => (hu d).2.1,?_,?_,?_⟩
  · exact fun _ _ h => f.injective (Subtype.ext h)
  · intro i j h
    have h' := (hu i).2
    change (f i).val = P \ (f j).val at h
    rw [h] at h'
    exact (ho _ (hu j).1).mp h' (hu j).2
  intro A ha
  by_cases h : pick A
  · obtain ⟨i,hi⟩ := f.surjective ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
    exact ⟨i,Or.inl (congrArg Subtype.val hi).symm⟩
  obtain ⟨i,hi⟩ := f.surjective ⟨P \ A,mem_filter.mpr ⟨b.opp ha,(ho _ ha).mpr h⟩⟩
  refine ⟨i,Or.inr ?_⟩
  rw [hi]
  exact (Finset.sdiff_sdiff_eq_self (a.mem_sides.mp ha).1.sub.1).symm

end Wide

/-! ## Words and separation on a large side -/

abbrev Word := Finset (Fin 4)
def word (M : Fin 4 → Finset I) (i : I) : Word := univ.filter fun d => i ∈ M d
def region (P : Finset I) (M : Fin 4 → Finset I) (w : Word) (d : Fin 4) :=
  if d ∈ w then M d else P \ M d

@[simp] theorem mem_word {M : Fin 4 → Finset I} {d : Fin 4} :
    d ∈ word M i ↔ i ∈ M d := by simp [word]

namespace Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Axes P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem sub (d : Fin 4) : M d ⊆ P := (a.mem_sides.mp (c.mem d)).1.sub.1

theorem region_mem (w : Word) (d : Fin 4) : region P M w d ∈ a.sides P := by
  unfold region
  split
  · exact c.mem _
  exact c.wide.opp (c.mem _)

theorem region_row (w : Word) (d : Fin 4) : a.row P (region P M w d) :=
  (a.mem_sides.mp (c.region_mem w d)).1

omit c [DecidableEq V] in
theorem in_region (hp : i ∈ P) :
    i ∈ region P M w d ↔ (d ∈ word M i ↔ d ∈ w) := by
  unfold region
  split <;> simp_all only [mem_word,mem_sdiff,true_and,iff_true,iff_false]

theorem same (hp : i ∈ P) (hq : j ∈ P) (he : word M i = word M j)
    (hh : H ∈ a.sides P) : i ∈ H ↔ j ∈ H := by
  obtain ⟨d,h|h⟩ := c.cover H hh
  · rw [h,← mem_word,← mem_word,he]
  rw [h,mem_sdiff,mem_sdiff,← mem_word,← mem_word,he]
  simp [hp,hq]

theorem separate (hh : H ∈ a.sides P) (ht : 7 ≤ H.card) (hi : i ∈ H) (hj : j ∈ H)
    (he : word M i = word M j) : i = j := by
  by_contra hn
  obtain ⟨F,hf,hi',hj'⟩ := (c.wide.within hh ht).sep i hi j hj hn
  obtain ⟨R,hr,hR⟩ := c.wide.induce hh ht hf
  rw [← hR] at hi' hj'
  have hs := (a.mem_sides.mp hh).1.sub.1
  exact hj' (mem_inter.mpr ⟨hj,(c.same (hs hi) (hs hj) he hr).mp (mem_inter.mp hi').2⟩)

theorem large_image (d : Fin 4) :
    ((M d).image (word M)).card = (M d).card :=
  card_image_of_injOn fun _ hp _ hq => c.separate (c.mem d) (c.large d) hp hq

theorem repeat_zero (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) (he : word M i = word M j) :
    word M i = ∅ ∧ ∀ d, (P \ M d).card ≤ 6 := by
  have h (d) : i ∉ M d := fun h' => hne (c.separate (c.mem d) (c.large d) h'
    ((c.same hi hj he (c.mem d)).mp h') he)
  have hw : word M i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ht => h _ (mem_word.mp ht)
  refine ⟨hw,fun d => ?_⟩
  by_contra! ht
  have hp := mem_sdiff.mpr ⟨hi,h d⟩
  exact hne (c.separate (c.wide.opp (c.mem d)) ht hp
    ((c.same hi hj he (c.wide.opp (c.mem d))).mp hp) he)

end Axes

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
