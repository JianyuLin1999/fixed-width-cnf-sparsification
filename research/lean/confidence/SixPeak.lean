import SixClasses

/-!
# Four-point traces on twelve or thirteen labels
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

structure Flats (P : Finset I) : Prop where
  sub : P ⊆ a.J
  low : 12 ≤ P.card
  high : P.card ≤ 13
  bound : (P.card = 12 → a.z P < 17/4) ∧ (P.card = 13 → a.z P < 58/13)
  small : ∀ A, a.row P A → A.card ≤ 4

def incident (P : Finset I) (i : I) :=
  (a.rows P).filter fun A => A.card = 4 ∧ i ∈ A

@[simp] theorem mem_incident : A ∈ a.incident P i ↔ a.row P A ∧ A.card = 4 ∧ i ∈ A := by
  simp [incident]

namespace Flats
variable {a : Six V I} (b : a.Flats P)
include b

theorem some_four : ∃ A, a.row P A ∧ A.card = 4 := by
  have hl := b.low
  have hu := b.high
  obtain ⟨A,ha,hm⟩ := a.largest (show 1 < P.card by omega)
  refine ⟨A,ha,?_⟩
  have hs := b.small A ha
  have h := a.price ha fun R hr _ => hm R hr
  have hx := a.split ha.sub.1
  have hn := card_pos.mpr ha.ne
  have hp : (12:ℝ) ≤ P.card := by exact_mod_cast hl
  have hz : a.z P < 9/2 := by
    rcases show P.card = 12 ∨ P.card = 13 by omega with e|e
    · linarith only [b.bound.1 e]
    linarith only [b.bound.2 e]
  interval_cases t : A.card
  · push_cast at h
    linarith only [h,hp,hx,hz,a.nonnegative ha.ne]
  · push_cast at h
    linarith only [h,hp,hx,hz,a.nonnegative ha.ne]
  · push_cast at h
    linarith only [h,hp,hx,hz,a.two (ha.sub.1.trans b.sub) t.ge]
  · rfl

theorem local_price (ha : a.row P A) (he : A.card = 4) :
    (P.card:ℝ) + 4 * a.z A ≤ 4 + 4 * a.z P := by
  have h := a.price ha (b:=4) fun R hr _ => b.small R hr
  rw [he] at h
  push_cast at h
  linarith only [h,a.split ha.sub.1]

theorem square (ha : a.row P A) (he : A.card = 4) : a.Square A := by
  refine ⟨ha.sub.1.trans b.sub,he,?_⟩
  have h := b.local_price ha he
  have hl := b.low
  have hu := b.high
  rcases show P.card = 12 ∨ P.card = 13 by omega with e|e <;> rw [e] at h <;>
    push_cast at h
  · linarith only [h,b.bound.1 e]
  linarith only [h,b.bound.2 e]

theorem fee (ha : a.row P A) (he : A.card = 4) :
    a.u P A < a.β P + a.z P - 3 - P.card / 4 := by
  have h := a.beta_max ha (fun S hs => (b.small S hs).trans he.ge)
  linarith only [h,a.four_weight (b.square ha he),b.local_price ha he]

theorem per_site (ha : A ∈ a.incident P i) : a.u P A < a.β P - 7/4 := by
  obtain ⟨hr,he,_⟩ := a.mem_incident.mp ha
  have h := a.beta_max hr (fun S hs => (b.small S hs).trans he.ge)
  have d := b.square hr he
  linarith only [h,a.four_weight d,d.price]

end Flats

/-! ## Summing the weights of incident squares -/

namespace Flats
variable {a : Six V I} (b : a.Flats P)
include b

theorem lower_four :
    (P.card:ℝ) * a.β P - 3 * (a.β P + a.z P) ≤ a.amt P (fun R => R.card = 4) := by
  rw [a.entries,a.total,a.times,a.minus]
  refine a.less fun R hr => ?_
  have h := b.small R hr
  by_cases hc : R.card = 4
  · norm_num [hc]
  rw [no hc]
  have ht : (R.card:ℝ) ≤ 3 := by exact_mod_cast (show R.card ≤ 3 by omega)
  linarith only [ht]

theorem peak : ∃ i ∈ P,
    4 * ((P.card:ℝ) * a.β P - 3 * (a.β P + a.z P)) ≤
      P.card * (∑ A ∈ a.incident P i, a.u P A) := by
  have hl := b.low
  let m (i : I) := ∑ A ∈ a.incident P i, a.u P A
  obtain ⟨i,hi,ht⟩ := P.exists_max_image m (card_pos.mp (by omega))
  refine ⟨i,hi,(mul_le_mul_of_nonneg_left b.lower_four (by norm_num : (0:ℝ) ≤ 4)).trans ?_⟩
  have hm : 4 * a.amt P (fun R => R.card = 4) = ∑ i ∈ P, m i := by
    have h' (j : I) : m j = a.amt P (fun R => R.card = 4 ∧ j ∈ R) := by
      unfold m
      rw [a.class_sum]
      exact a.agree fun _ hr => by simp [hr]
    simp_rw [h']
    unfold amt
    rw [a.times,a.commute P (fun i R => mark (R.card = 4 ∧ i ∈ R))]
    refine a.agree fun R hr => ?_
    by_cases h : R.card = 4
    · have hh : P.filter (fun i => i ∈ R) = R := by
        ext j; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hr.sub.1 h,h⟩⟩
      simp only [h,true_and,mul_one,mark,← sum_filter,hh,sum_const,nsmul_eq_mul]
      norm_num
    simp [h]
  rw [hm]
  have h : ∑ j ∈ P, m j ≤ ∑ _j ∈ P, m i := sum_le_sum ht
  simpa only [sum_const,nsmul_eq_mul] using h

end Flats

/-! ## Bounding the weight of finitely many classes -/

theorem class_cap {D : Finset (Finset I)} {m : ℕ} {c : ℝ} (hd : D.card ≤ m)
    (hc : 0 ≤ c) (hu : ∀ A ∈ D, a.u P A ≤ c) : ∑ A ∈ D, a.u P A ≤ m * c := by
  have h : ∑ A ∈ D, a.u P A ≤ ∑ _A ∈ D, c := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hc)

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
