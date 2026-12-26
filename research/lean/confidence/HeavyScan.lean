import HeavyScalar

/-!
# Exposing an edge up to its first missing vertex

Vertices in `A` are sampled at time `t`. A second block `B` may have a
different sampling time `s`. The set `S` is forced present.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}

variable {A B : Finset V} {i : V} {s : ℝ}

def trial (H : Graph V) (A B : Finset V) (w : V → ℝ) (t s : ℝ) (S : Finset V) :=
  mean B w s (fun Y => mean A w t (fun X => okay H (Y ∪ (X ∪ S))))

theorem trial_same (hd : Disjoint B A) (w : V → ℝ) (t : ℝ) (H : Graph V) :
    trial H A B w t t ∅ = survive H (B ∪ A) w t := by
  simp only [trial,survive,blocks hd,union_empty]

theorem trial_single (H : Graph V) (A : Finset V) (w : V → ℝ) (t : ℝ) :
    trial H A ∅ w t t ∅ = survive H A w t := by
  simpa only [empty_union] using trial_same (disjoint_empty_left (s:=A)) w t H

theorem split (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : 0 ≤ s) (hi : i ∈ A)
    (H : Graph V) (B S : Finset V) :
    trial H A B w t s S ≤
      exp (-(t*w i))*trial (outside H {i}) (A \ {i}) B w t s ∅ +
      (1-exp (-(t*w i)))*trial H A B w t s (insert i S) := by
  have ha : i ∉ A \ {i} := by simp
  have he : insert i (A \ {i}) = A := by rw [sdiff_singleton_eq_erase,insert_erase hi]
  have hr (f : Finset V → ℝ) :
      mean A w t f = exp (-(t*w i))*mean (A \ {i}) w t f +
        (1-exp (-(t*w i)))*mean (A \ {i}) w t (fun X => f (insert i X)) := by
    simpa only [he] using insert_mean ha w t f
  unfold trial
  rw [←Profile.linear]
  apply Profile.monotone hs (fun v _ => (hw v).le)
  intro Y _
  have hfix : mean A w t (fun X => okay H (Y ∪ (X ∪ insert i S))) =
      mean (A \ {i}) w t (fun X => okay H (Y ∪ (insert i X ∪ S))) := by
    rw [hr]
    simp only [insert_union,union_insert,insert_idem]
    ring
  rw [hfix,hr]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  have hl : Legal H (Y ∪ (X ∪ S)) → Legal (outside H {i}) (Y ∪ (X ∪ ∅)) := by
    intro h E hE hsub
    rw [union_empty] at hsub
    exact h E (mem_filter.mp hE).1 (hsub.trans (union_subset_union Subset.rfl subset_union_left))
  by_cases hy : Legal H (Y ∪ (X ∪ S))
  · simp only [okay,if_pos hy,if_pos (hl hy),le_refl]
  simp only [okay,if_neg hy]
  split <;> norm_num

/-- The residual vertices of an edge can be tested in any order.
Only the first absent vertex is charged against the budget. -/
theorem scan (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : 0 ≤ s) (hE : E ∈ H)
    (hsub : E ⊆ S ∪ Y) (hY : Y ⊆ A) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hq : 0 < q) (hm : miss t Y.card ≤ q)
    (ho : ∀ v ∈ A, trial (outside H {v}) (A \ {v}) B w t s ∅ ≤ exp (log q*(T-w v))) :
    q * trial H A B w t s S ≤ miss t Y.card * exp (log q*T) := by
  induction Y using Finset.induction_on generalizing S with
  | empty =>
    rw [union_empty] at hsub
    have hn (U X : Finset V) : ¬Legal H (U ∪ (X ∪ S)) :=
      fun h => h E hE (hsub.trans (subset_union_right.trans subset_union_right))
    simp only [trial,okay,if_neg (hn _ _),fixed,card_empty,miss_zero,mul_zero,zero_mul,le_refl]
  | @insert i Y hi ih =>
    obtain ⟨hiA,hYA⟩ := insert_subset_iff.mp hY
    rw [card_insert_of_notMem hi] at hm ⊢
    have he : E ⊆ insert i S ∪ Y := by rwa [insert_union,←union_insert]
    have hit := ih he hYA ((miss_mono ht (Nat.le_succ _)).trans hm)
    have h₀ := exp_nonneg (-(t*w i))
    have h₁ := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hw i).le)))
    refine (mul_le_mul_of_nonneg_left (split hw ht hs hiA H B S) hq.le).trans ?_
    rw [mul_add,mul_left_comm q (exp _),mul_left_comm q (1-exp _)]
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ho i hiA) hq.le) h₀)
      (mul_le_mul_of_nonneg_left hit h₁)).trans (coordinate ht hm (hh i hiA) T)

end
end Flagship.Containers.Routing.Precision.Heavy
