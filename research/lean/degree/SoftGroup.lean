import SoftServe

/-!
# Controlling the total price assigned to each witness
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def group (H : Graph V) (X S : Finset V) := H.filter (Serves X S)

def charge (q x : ℝ) (S : Finset V) := q * (q/x)^(S.card-1)

omit [DecidableEq V] in
theorem split_price (hx : 0 < x) (he : E.Nonempty) (q : ℝ) :
    q^E.card = charge q x E * x^(E.card-1) := by
  rw [charge,mul_assoc,←mul_pow,div_mul_cancel₀ _ hx.ne',←pow_succ',
    Nat.sub_add_cancel (card_pos.mpr he)]

theorem group_bill (hb : Based H W) (hl : Light H x) (hx : 0 < x) (hu : x ≤ 1)
    (hq : 0 < q) (hqx : q ≤ x) (hS : S ∈ H) (X : Finset V) :
    bill q (group H X S) ≤ charge q x S := by
  have hp : 0 ≤ charge q x S := by unfold charge;positivity
  rw [bill_sum]
  by_cases h : 2 ≤ (S \ X).card
  · have hi : group H X S ⊆ above H (S \ X) := by
      intro E he
      obtain ⟨hh,hs⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨hh,?_⟩
      rcases hs.2 with ht|rfl
      · exact ht.2
      · exact sdiff_subset
    have ht := (sum_le_sum_of_subset_of_nonneg hi
      (f:=fun E => x^(E.card-1)) (fun _ _ _ => by positivity)).trans (hl _ h)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht hp).trans_eq (mul_one _))
    rw [mul_sum]
    refine sum_le_sum fun E he => ?_
    obtain ⟨hh,hs⟩ := mem_filter.mp he
    rw [split_price hx (hb E hh).1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity : 0 ≤ q/x) ((div_le_one hx).mpr hqx)
        (Nat.sub_le_sub_right hs.1 1)) hq.le) (by positivity)
  · have hi : group H X S ⊆ {S} := by
      intro E he
      exact mem_singleton.mpr (((mem_filter.mp he).2).2.resolve_left (fun h₁ => h h₁.1))
    refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans ?_
    rw [sum_singleton,split_price hx (hb S hS).1]
    exact mul_le_of_le_one_right hp (pow_le_one₀ hx.le hu)

end
end Flagship.Containers.Routing.Soft
