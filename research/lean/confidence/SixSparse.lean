import SixSextet

/-!
# Pair weights and exclusion by a realized trace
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

theorem two_beta (hn : C.card = 2) : a.z C = a.β C := by
  have h := a.entries C
  have h' : a.bill C (fun R => (R.card:ℝ)) = a.β C + a.z C := by
    rw [a.total]
    apply a.agree
    intro R hr
    have h₁ := card_lt_card hr.sub
    have h₂ := card_pos.mpr hr.ne
    exact_mod_cast (show R.card = 1 by omega)
  rw [h',hn] at h
  push_cast at h
  linarith only [h]

theorem pair_price (ha : A ⊆ a.J) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    1 + a.amt A (fun R => i ∈ R ∧ j ∈ R) < a.β A := by
  have hs : ({i,j}:Finset I) ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  have he : ({i,j}:Finset I).card = 2 := by simp [hne]
  have ht := a.beta_split hs (card_pos.mp (by omega))
  have hu : a.amt A (fun R => i ∈ R ∧ j ∈ R) = a.amt A (fun R => {i,j} ⊆ R) := by
    apply a.agree
    intro R _
    simp only [insert_subset_iff,singleton_subset_iff]
  rw [hu,ht,← a.two_beta he]
  exact add_lt_add_left (a.one (hs.trans ha) he.ge) _

theorem pair_cap (ha : A ⊆ a.J) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    a.u A {i,j} < a.β A - 1 := by
  have h : a.u A {i,j} ≤ a.amt A (fun R => i ∈ R ∧ j ∈ R) :=
    a.inc fun R _ e => by simp [e]
  linarith only [a.pair_price ha hi hj hne,h]

theorem star_sum (A : Finset I) (hi : i ∉ B) :
    ∑ j ∈ B, a.u A {i,j} = a.amt A (fun R => ∃ j ∈ B, R = {i,j}) := by
  have hin : Set.InjOn (fun j => ({i,j} : Finset I)) (B : Set I) := by
    intro j hj k _ he
    change ({i,j} : Finset I) = {i,k} at he
    have : j ∈ ({i,k} : Finset I) := he ▸ (show j ∈ ({i,j} : Finset I) by simp)
    have ht : j ≠ i := fun h => hi (h ▸ hj)
    exact mem_singleton.mp ((mem_insert.mp this).resolve_left ht)
  rw [← sum_image (f:=a.u A) hin,a.class_sum]
  refine a.agree fun R _ => ?_
  simp [eq_comm]

theorem avoid_star (hb : a.row A B) (hi : i ∈ A) (hi' : i ∉ B) :
    ∑ j ∈ B, a.u A {i,j} ≤ a.β A - 1 := by
  refine le_sub_iff_add_le.mpr ((add_le_add (le_refl _) (a.at_point hb hi hi')).trans ?_)
  rw [a.star_sum A hi',a.total_omitted hi,amt,amt,amt,a.plus]
  refine a.less fun R _ => ?_
  by_cases he : ∃ j ∈ B, R = {i,j}
  · rw [yes he]
    obtain ⟨j,hj,rfl⟩ := he
    simp [hj]
  by_cases h : i ∈ R <;> simp [he,h,mark_le]

def links (A : Finset I) (i : I) := (A.erase i).filter fun j => a.row A {i,j}

@[simp] theorem mem_links : j ∈ a.links A i ↔ j ≠ i ∧ j ∈ A ∧ a.row A {i,j} := by
  simp [links,and_assoc]

/-! ## Counting pairs and singletons on a sparse six-set -/

structure Thin (H : Finset I) : Prop where
  sub : H ⊆ a.J
  size : H.card = 6
  low : a.z H < 13/4
  small : a.sparse H

namespace Thin
variable {a : Six V I} (b : a.Thin H)
include b

theorem lambda : 0 < a.β H - 1 := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < H.card by rw [b.size];decide)
  exact (a.un _ _).trans_lt (a.pair_cap b.sub hi hj hne)

theorem upper : a.β H ≤ a.z H / 2 := by
  have h := a.maximum (b:=2) b.small
  rw [b.size] at h
  push_cast at h
  linarith only [h]

theorem points (hs : A ⊆ H) :
    ∑ i ∈ A, a.u H {i} ≤ 2 * a.z H - 4 * a.β H := by
  have h : ∑ i ∈ A, a.u H {i} ≤ ∑ i ∈ H, a.u H {i} :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => a.un _ _
  rw [a.singles (A:=H) b.small,b.size] at h
  push_cast at h
  linarith only [h]

theorem vertex (hi : i ∈ H) :
    a.u H {i} + ∑ j ∈ H.erase i, a.u H {i,j} = a.β H := by
  rw [a.star_sum _ (notMem_erase i H),a.total_omitted hi,u,amt,amt,amt,a.plus]
  refine a.agree fun R hr => ?_
  by_cases ht : i ∈ R
  · have h := b.small R hr
    have hn := card_pos.mpr hr.ne
    rcases show R.card = 1 ∨ R.card = 2 by omega with h₁|h₂
    · have e : R = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ht)
        (by rw [h₁,card_singleton])).symm
      have hem : ¬ ∃ j ∈ H.erase i, R = {i,j} := by
        rintro ⟨j,hj,e'⟩
        have hne := (mem_erase.mp hj).1.symm
        rw [e'] at h₁
        simp [hne] at h₁
      rw [no hem,yes e,yes ht,add_zero]
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (R.erase i).card = 1 by
      rw [card_erase_of_mem ht,h₂])
    have hm := mem_erase.mp (show j ∈ R.erase i by simp [hj])
    have e : R = {i,j} := by rw [← hj,insert_erase ht]
    have he : ∃ k ∈ H.erase i, R = {i,k} := ⟨j,mem_erase.mpr ⟨hm.1,hr.sub.1 hm.2⟩,e⟩
    have he' : R ≠ {i} := fun h => by rw [h,card_singleton] at h₂;omega
    rw [yes he,no he',yes ht,zero_add]
  have h₁ : R ≠ {i} := fun h => ht (by simp [h])
  have h₂ : ¬ ∃ j ∈ H.erase i, R = {i,j} := by rintro ⟨j,_,rfl⟩;simp at ht
  rw [no h₁,no h₂,no ht,zero_add]

theorem neighbors (hi : i ∈ H) :
    a.u H {i} + ∑ j ∈ a.links H i, a.u H {i,j} = a.β H := by
  rw [← b.vertex hi]
  congr 1
  exact sum_subset (filter_subset _ _) fun j hj h => a.absent
    (fun hn => h (mem_filter.mpr ⟨hj,hn⟩))

theorem singleton (hi : i ∈ H) (hd : (a.links H i).card ≤ 2) :
    2 - a.β H ≤ a.u H {i} := by
  have h : (∑ j ∈ a.links H i, a.u H {i,j}) ≤ 2 * (a.β H - 1) := by
    have h₀ : ∑ j ∈ a.links H i, a.u H {i,j} ≤ ∑ _j ∈ a.links H i, (a.β H - 1) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hn,hj,_⟩ := a.mem_links.mp hj
      exact (a.pair_cap b.sub hi hj hn.symm).le
    rw [sum_const,nsmul_eq_mul] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) b.lambda.le)
  linarith only [b.neighbors hi,h]

end Thin

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
