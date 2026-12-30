import SixSeven

/-!
# Finite classes of realized traces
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

def rows (A : Finset I) : Finset (Finset I) :=
  A.powerset.filter (a.row A)

@[simp] theorem mem_rows : R ∈ a.rows A ↔ a.row A R :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub.1,h⟩⟩

theorem largest (ht : 1 < A.card) :
    ∃ R, a.row A R ∧ ∀ S, a.row A S → S.card ≤ R.card := by
  obtain ⟨P,hp⟩ := a.fam.exists_row ht
  obtain ⟨Q,hq,hm⟩ := (a.rows A).exists_max_image card ⟨P,a.mem_rows.mpr hp⟩
  exact ⟨Q,a.mem_rows.mp hq,fun _ h => hm _ (a.mem_rows.mpr h)⟩

theorem class_sum (A : Finset I) (D : Finset (Finset I)) :
    ∑ R ∈ D, a.u A R = a.amt A (fun R => R ∈ D) := by
  unfold u amt
  rw [a.commute D (fun S R => mark (R = S))]
  refine a.agree fun R _ => ?_
  by_cases h : R ∈ D
  · rw [sum_eq_single_of_mem R h (fun S _ hn => no (Ne.symm hn))]
    simp [h]
  rw [no h]
  exact sum_eq_zero fun S hs => no (fun e => h (e ▸ hs))

theorem absent (hn : ¬ a.row A S) : a.u A S = 0 := by
  rw [← a.zero A]
  exact a.agree fun R hr => no (fun h : R = S => hn (h ▸ hr))

theorem empty_weight (g : Finset I → Prop) (h : ∀ R, a.row A R → ¬g R) :
    a.amt A g = 0 := by
  rw [← a.zero A]
  exact a.agree fun R hr => no (h R hr)

theorem nonnegative (hn : P.Nonempty) : 0 ≤ a.z P := a.fam.remaining hn

theorem unique_hit (hh : a.row A H) (hb : a.row A B) (hd : Disjoint B H)
    {m : ℕ} (he : H.card = m + 1)
    (hm : ∀ R, a.row A R → Disjoint B R → R ≠ H → (H ∩ R).card ≤ m) :
    (H.card:ℝ) ≤ m * a.x A B + a.u A H := by
  refine (a.demand hb hh.sub.1 hd).trans ?_
  rw [a.pool hb,u,amt,amt,a.times,a.plus]
  refine a.less fun R hr => ?_
  by_cases e : R = H
  · subst R; simp [hd,he]
  by_cases d : Disjoint B R
  · simp [e,d]; exact_mod_cast hm _ hr d e
  simp [e,d]

/-! ## The singleton budget on four labels -/

structure Square (A : Finset I) : Prop where
  sub : A ⊆ a.J
  size : A.card = 4
  price : a.z A < 9/4

namespace Square
variable {a : Six V I} (b : a.Square A)
include b

theorem short (hr : a.row A R) : R.card ≤ 2 := by
  by_contra! hn
  linarith only [a.drop hr,b.price,a.two (hr.sub.1.trans b.sub) hn]

theorem opposite (hr : a.row A R) (he : R.card = 2) : a.row A (A \ R) := by
  apply a.whole hr
  rw [card_sdiff_of_subset hr.sub.1,b.size,he]
  norm_num
  linarith only [b.price,a.one (hr.sub.1.trans b.sub) he.ge,a.split hr.sub.1]

theorem edge (hr : a.row A R) (he : R.card = 2) : 3 - a.z A < a.u A R := by
  have hd := b.opposite hr he
  have hn : 2 ≤ (A \ R).card := by rw [card_sdiff_of_subset hr.sub.1,b.size,he]
  have h := a.unique_hit hr hd disjoint_sdiff_self_left (m:=1) he (by
    intro S hs _ hne
    by_contra! hm
    have h₁ := eq_of_subset_of_card_le (inter_subset_left : R ∩ S ⊆ R) (by omega)
    have h₂ := eq_of_subset_of_card_le (inter_subset_right : R ∩ S ⊆ S)
      ((b.short hs).trans hm)
    exact hne (h₂.symm.trans h₁))
  rw [he] at h
  push_cast at h
  linarith only [h,a.one (hd.sub.1.trans b.sub) hn,a.split hd.sub.1]

theorem through (hi : i ∈ A) : ∃ R, a.row A R ∧ R.card = 2 ∧ i ∈ R := by
  obtain ⟨R,hr,hm⟩ := a.largest (show 1 < A.card by rw [b.size]; decide)
  have hr' := b.short hr
  have e : R.card = 2 := by
    by_contra hn
    have hx := a.price hr (b:=1) fun S hs => fun _ => (hm S hs).trans (by omega)
    rw [b.size] at hx
    push_cast at hx
    have h : (R.card:ℝ) ≤ 1 := by exact_mod_cast (show R.card ≤ 1 by omega)
    linarith only [hx,h,a.split hr.sub.1,b.price,a.nonnegative hr.ne]
  by_cases h : i ∈ R
  · exact ⟨R,hr,e,h⟩
  exact ⟨_,b.opposite hr e,by rw [card_sdiff_of_subset hr.sub.1,b.size,e],
    mem_sdiff.mpr ⟨hi,h⟩⟩

theorem point (hi : i ∈ A) : a.u A {i} < a.z A - 2 := by
  obtain ⟨R,hr,he,hir⟩ := b.through hi
  have hd := b.opposite hr he
  have hn : 2 ≤ (A \ R).card := by rw [card_sdiff_of_subset hr.sub.1,b.size,he]
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < (R.erase i).card by rw [card_erase_of_mem hir,he];decide)
  obtain ⟨hne,hjr⟩ := mem_erase.mp hj
  have h : 1 + a.u A {i} ≤ a.x A (A \ R) := by
    by_cases hs : a.row A {i}
    · exact a.miss hd hs (disjoint_sdiff_self_left.mono_right
        (singleton_subset_iff.mpr hir)) (hr.sub.1 hjr)
        (fun h => (mem_sdiff.mp h).2 hjr) (by simpa using hne)
    rw [a.absent hs,add_zero]
    linarith only [a.drop hd,a.split hd.sub.1]
  linarith only [h,a.one (hd.sub.1.trans b.sub) hn,a.split hd.sub.1]

end Square

/-! ## Incidences on restrictions with traces of size at most two -/

theorem single_sum (A D : Finset I) :
    (∑ i ∈ D, a.u A {i}) = a.amt A (fun R => R.card = 1 ∧ R ⊆ D) := by
  unfold u amt
  rw [a.commute D (fun i R => mark (R = {i}))]
  refine a.agree fun R _ => ?_
  by_cases h : R.card = 1 ∧ R ⊆ D
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h.1
    have hi := singleton_subset_iff.mp h.2
    rw [sum_eq_single_of_mem i hi (fun j _ hn => no (by simpa using Ne.symm hn))]
    simp [hi]
  rw [no h]
  exact sum_eq_zero fun i hi => no (fun e => h ⟨by rw [e,card_singleton],
    by rw [e];exact singleton_subset_iff.mpr hi⟩)

theorem singles (hm : ∀ R, a.row A R → R.card ≤ 2) :
    (∑ i ∈ A, a.u A {i}) = 2 * (a.β A + a.z A) - (A.card:ℝ) * a.β A := by
  rw [a.single_sum,a.total,a.entries,a.times,a.minus]
  refine a.agree fun R hr => ?_
  have hn := card_pos.mpr hr.ne
  have hu := hm R hr
  rcases show R.card = 1 ∨ R.card = 2 by omega with h|h <;>
    norm_num [h,hr.sub.1]

theorem four_weight (b : a.Square A) : 4 < a.β A + a.z A := by
  have h := sum_lt_sum_of_nonempty (s:=A)
    (card_pos.mp (show 0 < A.card by rw [b.size];decide)) (fun i hi => b.point hi)
  rw [a.singles _] at h
  · rw [sum_const,nsmul_eq_mul,b.size] at h
    push_cast at h
    linarith only [h]
  exact fun _ hr => b.short hr

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
