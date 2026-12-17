import UnionLoss

/-!
# A lower bound for arbitrary real linear combinations of admissible pieces

Only the deficit on the target set is charged. There is no restriction
on the signs, on overshoot or on the error outside that set.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {I V : Type} [DecidableEq V]
    {J : Finset I} {A : I → Finset V} {S : Finset V} {τ π δ : ℝ}

def linear (J : Finset I) (A : I → Finset V) (c : I → ℝ) (x : V) :=
  ∑ i ∈ J, if x ∈ A i then c i else 0

def expenditure (J : Finset I) (A : I → Finset V) (c : I → ℝ) :=
  ∑ i ∈ J, |c i| * (A i).card

def deficit (S : Finset V) (f : V → ℝ) := ∑ x ∈ S, max 0 (1-f x)

omit [DecidableEq V] in
theorem deficit_lower (f : V → ℝ) {R : Finset V} (h : R ⊆ S) :
    (R.card:ℝ) ≤ deficit S f + ∑ x ∈ R, f x := by
  have he : (R.card:ℝ) = ∑ _x ∈ R, (1:ℝ) := by simp
  rw [he,deficit]
  refine le_trans ?_ (add_le_add_left (sum_le_sum_of_subset_of_nonneg h
    (fun x _ _ => le_max_left _ (1-f x))) _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by linarith only [le_max_right 0 (1-f x)]

theorem linear_upper (J : Finset I) (A : I → Finset V) (c b : I → ℝ) (R : Finset V)
    (h : ∀ i ∈ J, ((A i ∩ R).card:ℝ) ≤ b i) :
    ∑ x ∈ R, linear J A c x ≤ ∑ i ∈ J, |c i| * b i := by
  rw [show (∑ x ∈ R, linear J A c x) =
      ∑ i ∈ J, ∑ x ∈ R, if x ∈ A i then c i else 0 from sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _))

theorem remove_small {a p : I → ℝ} (hp : ∀ i ∈ J, 0 ≤ p i)
    (h : ∀ i ∈ J, Inaccurate (a i) (p i) S (A i)) (ha : ∀ i ∈ J, 0 ≤ a i) :
    ∃ R ⊆ S, (S.card:ℝ) ≤ (R.card:ℝ) + 2*(∑ i ∈ J, a i)*S.card ∧
      ∀ i ∈ J, ((A i ∩ R).card:ℝ) ≤ 2*p i*(A i).card := by
  let B := J.filter fun i => ((A i ∩ S).card:ℝ) ≤ 2*a i*S.card
  let U := B.biUnion fun i => A i ∩ S
  have hu : U ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hi).2
  have hU : (U.card:ℝ) ≤ 2*(∑ i ∈ J, a i)*S.card := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=B) (t:=fun i => A i ∩ S))
    rw [Nat.cast_sum] at hh
    rw [mul_sum,sum_mul]
    refine hh.trans ((sum_le_sum fun i hi => (mem_filter.mp hi).2).trans ?_)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i hi _
    exact mul_nonneg (mul_nonneg (by norm_num) (ha i hi)) (Nat.cast_nonneg _)
  refine ⟨S \ U,sdiff_subset,?_,?_⟩
  · have he : ((S \ U).card:ℝ) + U.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hu
    linarith only [hU,he]
  intro i hi
  by_cases hb : i ∈ B
  · have he : A i ∩ (S \ U) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx,hh⟩ := mem_inter.mp hx
      exact (mem_sdiff.mp hh).2 (mem_biUnion.mpr ⟨i,hb,mem_inter.mpr ⟨hx,(mem_sdiff.mp hh).1⟩⟩)
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (hp i hi)) (Nat.cast_nonneg _)
  have hb' := not_le.mp (fun he => hb (mem_filter.mpr ⟨hi,he⟩))
  have hh := h i hi
  unfold Inaccurate at hh
  have he : A i ∩ (S \ U) ⊆ A i ∩ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
  exact (Nat.cast_le.mpr (card_le_card he)).trans (by linarith only [hh,hb'])

end
end Robust
