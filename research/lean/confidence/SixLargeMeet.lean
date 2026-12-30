import SixAxes

/-!
# First and second moments of the weights on thirteen-rows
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

def maxima := (a.rows a.J).filter fun R => R.card = 13
def amount := ∑ P ∈ a.maxima, a.u a.J P
def degree (i : I) := ∑ P ∈ a.maxima, a.u a.J P * mark (i ∈ P)
def overlap (P : Finset I) := ∑ Q ∈ a.maxima, a.u a.J Q * ((P ∩ Q).card:ℝ)

@[simp] theorem mem_maxima : P ∈ a.maxima ↔ a.row a.J P ∧ P.card = 13 := by
  simp [maxima]

theorem degree_sum (P : Finset I) : ∑ i ∈ P, a.degree i = a.overlap P := by
  unfold degree overlap
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← mul_sum]
  have he : P.filter (fun i => i ∈ Q) = P ∩ Q := by ext;simp
  have e (i : I) : mark (i ∈ Q) = if i ∈ Q then 1 else 0 := by
    by_cases h : i ∈ Q <;> simp [h]
  simp_rw [e]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

theorem first_moment : ∑ i ∈ a.J, a.degree i = a.amount * 13 := by
  rw [a.degree_sum,overlap,amount,sum_mul]
  refine sum_congr rfl fun P hp => ?_
  obtain ⟨h,he⟩ := a.mem_maxima.mp hp
  rw [inter_eq_right.mpr h.sub.1,he];norm_num

theorem second_moment :
    ∑ i ∈ a.J, (a.degree i)^2 = ∑ P ∈ a.maxima, a.u a.J P * a.overlap P := by
  calc
    _ = ∑ i ∈ a.J, ∑ P ∈ a.maxima, (a.u a.J P * mark (i ∈ P)) * a.degree i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul,sq]; rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun P hp => ?_
      rw [← a.degree_sum]
      have he : a.J.filter (fun i => i ∈ P) = P := by
        ext i
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨(a.mem_maxima.mp hp).1.sub.1 h,h⟩⟩
      simp only [mul_assoc,← mul_sum,mark,ite_mul,one_mul,zero_mul,← sum_filter,he]

theorem overlap_bound {u : ℝ} (hu : 0 < a.amount)
    (h : ∀ P ∈ a.maxima, a.overlap P ≤ 4 * a.amount + 29 * u) :
    37 * a.amount ≤ 957 * u := by
  have h₁ := sum_mul_sq_le_sq_mul_sq a.J (fun _ => (1:ℝ)) a.degree
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,a.size,mul_one,a.first_moment] at h₁
  have h₂ : ∑ i ∈ a.J, (a.degree i)^2 ≤ a.amount * (4 * a.amount + 29 * u) := by
    rw [a.second_moment]
    conv_rhs => lhs; unfold amount
    rw [sum_mul]
    exact sum_le_sum fun P hp => mul_le_mul_of_nonneg_left (h P hp) (a.un _ _)
  push_cast at h₁
  apply le_of_mul_le_mul_left _ hu
  linarith only [h₁,h₂]

/-! ## The sum of the eight side sizes -/

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem count : (a.sides P).card = 8 := by
  obtain ⟨H,hh,he⟩ := b.large
  exact b.sides_count hh he (b.within hh he)

theorem total_size : ∑ H ∈ a.sides P, (H.card:ℝ) = 4 * P.card := by
  have eq (H) (hh : H ∈ a.sides P) : P \ (P \ H) = H :=
    Finset.sdiff_sdiff_eq_self (a.mem_sides.mp hh).1.sub.1
  have ho : (∑ H ∈ a.sides P, ((P \ H).card:ℝ)) = ∑ H ∈ a.sides P, (H.card:ℝ) :=
    sum_bij' (fun H _ => P \ H) (fun H _ => P \ H)
      (fun _ h => b.opp h) (fun _ h => b.opp h) eq eq (fun _ _ => rfl)
  have h : (∑ H ∈ a.sides P, ((P \ H).card:ℝ)) + ∑ H ∈ a.sides P, (H.card:ℝ) =
      ∑ _H ∈ a.sides P, (P.card:ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun H hh => ?_
    have hs := (a.mem_sides.mp hh).1.sub.1
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),sub_add_cancel]
  rw [ho,sum_const,nsmul_eq_mul,b.count] at h
  push_cast at h
  linarith only [h]

theorem excess (he : P.card = 13) :
    ∑ H ∈ a.sides P, ((H.card:ℝ) - 4) = 20 := by
  rw [sum_sub_distrib,b.total_size,sum_const,nsmul_eq_mul,b.count,he]
  norm_num

end Wide

/-! ## The excess overlap of distinct thirteen-rows -/

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem excess_overlap (he : P.card = 13) {u : ℝ} (hn : 0 ≤ u)
    (hu : ∀ Q ∈ a.maxima, a.u a.J Q ≤ u) : a.overlap P ≤ 4 * a.amount + 29 * u := by
  let D := (a.maxima.erase P).filter fun Q => 5 ≤ (P ∩ Q).card
  let f := fun Q => P ∩ Q
  have good (Q) (hq : Q ∈ D) : a.row a.J Q ∧ ¬Q ⊆ P ∧ f Q ∈ a.sides P := by
    obtain ⟨h,h₅⟩ := mem_filter.mp hq
    obtain ⟨hne,h⟩ := mem_erase.mp h
    obtain ⟨hr,hc⟩ := a.mem_maxima.mp h
    have ht := a.first b.host hr hne.symm
    exact ⟨hr,fun s => hne (eq_of_subset_of_card_le s (by omega)),a.mem_sides.mpr
      ⟨a.trace hr b.ground (card_pos.mp (by omega)) (by
        intro h; rw [inter_eq_left.mpr h] at ht;omega),h₅⟩⟩
  have hin : Set.InjOn f (D : Set (Finset I)) := by
    intro Q hq R hr e
    obtain ⟨hx,hx',hs⟩ := good Q hq
    obtain ⟨hy,hy',_⟩ := good R hr
    obtain ⟨ht,hl⟩ := a.mem_sides.mp hs
    exact a.uniq b.host ht hl hx hy rfl e.symm hx' hy'
  have h₁ : ∑ Q ∈ D, (((f Q).card:ℝ) - 4) ≤ 20 := by
    rw [← sum_image (f:=fun S : Finset I => (S.card:ℝ) - 4) hin,← b.excess he]
    apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun Q hq => (good Q hq).2.2)
    intro S hs _
    have h : (5:ℝ) ≤ S.card := by exact_mod_cast (a.mem_sides.mp hs).2
    linarith only [h]
  have h₂ : ∑ Q ∈ a.maxima.erase P, a.u a.J Q * (((f Q).card:ℝ) - 4) ≤ u * 20 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hn)
    rw [mul_sum]
    unfold D
    rw [sum_filter]
    refine sum_le_sum fun Q hq => ?_
    split
    next ht =>
      have h : (5:ℝ) ≤ (f Q).card := by exact_mod_cast ht
      exact mul_le_mul_of_nonneg_right (hu Q (mem_erase.mp hq).2) (by linarith only [h])
    next ht =>
      have h : ((f Q).card:ℝ) ≤ 4 := by
        exact_mod_cast (show (P ∩ Q).card ≤ 4 by omega)
      exact mul_nonpos_of_nonneg_of_nonpos (a.un _ _) (sub_nonpos.mpr h)
  have hp := a.mem_maxima.mpr ⟨b.host,he⟩
  have h₃ : a.overlap P - a.amount * 4 =
      a.u a.J P * 9 + ∑ Q ∈ a.maxima.erase P, a.u a.J Q * (((f Q).card:ℝ) - 4) := by
    rw [overlap,amount,sum_mul,← sum_sub_distrib,← add_sum_erase _ _ hp]
    simp only [inter_self,he,← mul_sub,f]
    norm_num
  linarith only [h₂,h₃,hu _ hp]

end Wide

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
