import SoftCover

/-!
# A bound for the minimum cover before averaging
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def quote (q x : ℝ) (f : Finset V → ℝ) (S X : Finset V) :=
  charge q x S * bit (OpenAt f X S) * wt f X

theorem groups (hb : Based H W) (hl : Light H x) (hx : 0 < x)
    (hu : x ≤ 1) (hq : 0 < q) (hqx : q ≤ x) (h : A ⊆ H) (X : Finset V) :
    bill q (A.biUnion (group H X)) ≤ ∑ S ∈ A, charge q x S := by
  induction A using Finset.induction_on with
  | empty => simp [bill_none]
  | @insert S A hs ih =>
    obtain ⟨he,hA⟩ := insert_subset_iff.mp h
    rw [biUnion_insert,sum_insert hs]
    exact (subadd (fun _ => hq.le) _ _).trans (add_le_add
      (group_bill hb hl hx hu hq hqx he _) (ih hA))

theorem proposed (hb : Based H W) (hl : Light H x) (hx : 0 < x) (hu : x ≤ 1)
    (hq : 0 < q) (hqx : q ≤ x) (X : Finset V) :
    let f := energy H x
    Half.τ q H * wt f X ≤ q * ((hot f W X).card * wt f X) + ∑ S ∈ H, quote q x f S X := by
  intro f
  have h := (buy hb hl hx hq X).trans (add_le_add le_rfl
    (groups hb hl hx hu hq hqx (filter_subset (OpenAt f X) H) _))
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ wt f X from (Real.exp_pos _).le)).trans_eq ?_
  rw [add_mul,mul_assoc,sum_filter,sum_mul]
  congr 1
  exact sum_congr rfl fun S _ => by
    by_cases hh : OpenAt f X S <;> simp [quote,bit,hh]

end
end Flagship.Containers.Routing.Soft
