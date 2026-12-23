import KeepUpper

/-!
# An extremum of the subrow inequality on a probability box
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

omit [DecidableEq V] in
theorem corner (hp : ∀ v, 0 ≤ p v) (hd : ∀ v, p v ≤ d) (S : Finset V) (a c : ℝ) :
    ∃ m ≤ S.card, (∑ v ∈ S, p v * c) + a * Transversal.rests p S ≤
       m * (d*c) + a * (1-d)^m := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => exact ⟨0,le_rfl,by simp [Transversal.rests]⟩
  | @insert v S hv ih =>
    have he : Transversal.rests p (insert v S) = (1-p v) * Transversal.rests p S :=
      prod_insert hv
    rw [sum_insert hv,he,card_insert_of_notMem hv]
    rcases le_total c (a * Transversal.rests p S) with h|h
    · obtain ⟨m,hm,he⟩ := ih a
      exact ⟨m,by omega,by linarith only [he,mul_le_mul_of_nonneg_left h (hp v)]⟩
    obtain ⟨m,hm,he⟩ := ih (a * (1-d))
    refine ⟨m+1,by omega,?_⟩
    rw [pow_succ,Nat.cast_succ]
    linarith only [he,mul_nonneg (sub_nonneg.mpr (hd v)) (sub_nonneg.mpr h)]

def discount (d : ℝ) (k : ℕ) := Transversal.activity d k / d

omit [DecidableEq V] in
theorem boxed (hp : ∀ v, 0 ≤ p v) (hmax : ∀ v, p v ≤ d) (hd : 0 < d)
    (hd' : d ≤ 1) (hr : S.card ≤ k) :
    (∑ v ∈ S, p v * discount d k) ≤ 1 - Transversal.rests p S := by
  obtain ⟨m,hm,he⟩ := corner hp hmax S 1 (discount d k)
  rw [discount,mul_div_cancel₀ _ hd.ne',one_mul,one_mul] at he
  apply le_sub_iff_add_le.mpr
  apply he.trans
  rcases Nat.eq_zero_or_pos m with hh|hh
  · simp [hh]
  have h := Transversal.rate_mono hd' hh (hm.trans hr)
  rw [Transversal.activity,Transversal.activity,le_div_iff₀ (by positivity : (0:ℝ) < m)] at h
  unfold Transversal.activity
  linarith only [h]

end
end Flagship.Containers.Routing.Persistence
