import Typical

/-!
# Multilinear differences and the empty-set convention
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}


def Free (F : Finset (Point n)) (X : Point n) := ∀ E ∈ F, ¬E ⊆ X

def Ranked (h : ℕ) (F : Finset (Point n)) :=
  ∀ E ∈ F, 0 < E.card ∧ E.card ≤ h

theorem Free.mono (h : Free F X) (hy : Y ⊆ X) : Free F Y :=
  fun E he hz => h E he (hz.trans hy)

theorem Ranked.empty (hr : Ranked h F) : Free F ∅ := by
  intro E he h
  exact (hr E he).1.not_ge (by simpa using card_le_card h)

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_yes {p : Prop} (h : p) : flag p = 1 := if_pos h
@[simp] theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h
theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num

theorem flag_sum {α : Type*} (B : Finset α) (p : α → Prop) :
    ∑ x ∈ B, flag (p x) = ((B.filter p).card:ℝ) := by simp [flag]

def val (F : Finset (Point n)) (X : Point n) := flag (Free F X)

def diff (f : Point n → ℝ) (S : Point n) :=
  ∑ T ∈ S.powerset, (-1:ℝ)^(S.card-T.card) * f T

theorem diff_insert (f : Point n → ℝ) {v : Fin n} (hv : v ∉ S) :
    diff f (insert v S) = diff (fun X => f (insert v X)) S - diff f S := by
  unfold diff
  rw [sum_powerset_insert hv,sub_eq_add_neg,← sum_neg_distrib,add_comm (∑ T ∈ S.powerset, (-1:ℝ)^(S.card-T.card) * f (insert v T))]
  congr 1
  · refine sum_congr rfl fun T ht => ?_
    have htc := card_le_card (mem_powerset.mp ht)
    rw [card_insert_of_notMem hv,show S.card+1-T.card = S.card-T.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl fun T ht => ?_
  have hvt : v ∉ T := fun h => hv (mem_powerset.mp ht h)
  rw [card_insert_of_notMem hv,card_insert_of_notMem hvt, Nat.add_sub_add_right]

theorem invert (f : Point n → ℝ) (X : Point n) :
    ∑ S ∈ X.powerset, diff f S = f X := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert v X hv ih =>
    rw [sum_powerset_insert hv]
    have he (S) (hs : S ∈ X.powerset) :=
      diff_insert f (show v ∉ S from fun h => hv (mem_powerset.mp hs h))
    rw [sum_congr rfl he,sum_sub_distrib,ih,ih]
    ring

theorem diff_const (hs : S.Nonempty) :
    diff (fun _ => (1:ℝ)) S = 0 := by
  obtain ⟨v,hv⟩ := hs
  rw [← insert_erase hv,diff_insert _ (notMem_erase _ _)]
  exact sub_self _

theorem diff_bound (F : Finset (Point n)) (S : Point n) :
    |diff (val F) S| ≤ 2^S.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hu (T : Point n) (_ : T ∈ S.powerset) :
      |(-1:ℝ)^(S.card-T.card)* val F T| ≤ 1 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,val,
      abs_of_nonneg (flag_nn _)]
    exact flag_le _
  apply (sum_le_sum hu).trans
  simp

end
end Typical.Survival
