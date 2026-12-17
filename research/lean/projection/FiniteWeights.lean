import Mathlib

/-!
# Elementary finite weights

A source of the input need not be a distribution. All bounds below
retain their meaning after multiplying its weights by a constant.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type} {μ : X → ℝ} {I J : Finset X} {t B : ℝ}

def mass (μ : X → ℝ) (I : Finset X) := ∑ x ∈ I, μ x

@[simp] theorem mass_empty (μ : X → ℝ) : mass μ ∅ = 0 := sum_empty

theorem mass_nn (hμ : ∀ x, 0 ≤ μ x) (I : Finset X) : 0 ≤ mass μ I :=
  sum_nonneg fun _ _ => hμ _

theorem mass_mono (hμ : ∀ x, 0 ≤ μ x) (h : I ⊆ J) : mass μ I ≤ mass μ J :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hμ x)

theorem mass_union [DecidableEq X] (hμ : ∀ x, 0 ≤ μ x) (I J : Finset X) :
    mass μ (I ∪ J) ≤ mass μ I + mass μ J :=
  (le_add_of_nonneg_right (mass_nn hμ (I ∩ J))).trans (sum_union_inter (s₁:=I) (s₂:=J) (f:=μ)).le

theorem mass_biUnion [DecidableEq X] (hμ : ∀ x, 0 ≤ μ x) (D : Finset Y) (f : Y → Finset X) :
    mass μ (D.biUnion f) ≤ ∑ y ∈ D, mass μ (f y) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D hy ih =>
    rw [biUnion_insert,sum_insert hy]
    exact (mass_union hμ _ _).trans (add_le_add_right ih _)

theorem mass_cover [DecidableEq X] (hμ : ∀ x, 0 ≤ μ x) (D : Finset Y) (f : Y → Finset X)
    (h : I ⊆ D.biUnion f) (hb : ∀ y ∈ D, mass μ (f y) ≤ B) :
    mass μ I ≤ D.card * B := by
  refine (mass_mono hμ h).trans ((mass_biUnion hμ D f).trans ((sum_le_sum hb).trans ?_))
  rw [sum_const,nsmul_eq_mul]

theorem markov (hμ : ∀ x, 0 ≤ μ x) {f : X → ℝ} (hf : ∀ x ∈ J, 0 ≤ f x)
    (hi : I ⊆ J) (ht : ∀ x ∈ I, t ≤ f x) :
    t*mass μ I ≤ ∑ x ∈ J, μ x*f x := by
  rw [mass,mul_sum]
  refine (sum_le_sum (g:=fun x => μ x*f x) fun x hx => ?_).trans
    (sum_le_sum_of_subset_of_nonneg hi (fun x hx _ => mul_nonneg (hμ x) (hf x hx)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (ht x hx) (hμ x)

theorem weighted_swap (μ : X → ℝ) (I : Finset X) (J : Finset Y) (P : X → Y → Prop) :
    ∑ x ∈ I, μ x * ((J.filter (P x)).card:ℝ) =
    ∑ y ∈ J, mass μ (I.filter fun x => P x y) := by
  simp only [mass,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_sum,mul_ite,mul_one,mul_zero,sum_filter]
  rw [sum_comm]

theorem positive_exists (h : 0 < mass μ I) : I.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,mass_empty] at h
  exact lt_irrefl _ h

end
end Robust
