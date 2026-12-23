import SoftDense
import SoftHigh

/-!
# Combining pointwise estimates at different prices and rates
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- An estimate with rate c and cost p can pay p*c towards each edge of its part. -/
structure Offer (V : Type) where
  part : Graph V
  cost : ℝ
  rate : ℝ

def Offer.valid (o : Offer V) (H : Graph V) (W : Finset V) (q : ℝ) :=
  o.part ⊆ H ∧ 0 ≤ o.cost ∧ 0 < o.rate ∧ Certified o.part W q o.rate

def Offer.weight (o : Offer V) := o.cost * o.rate
def Offer.value (o : Offer V) (E : Finset V) := o.weight * flag o.part E

theorem Offer.sub {o : Offer V} (h : o.valid H W q) (hb : Based H W) :
    Based o.part W := fun E he => hb E (h.1 he)

omit [DecidableEq V] in
theorem contracted (hb : Based A W) (hq : 0 < q) (hx : q ≤ x) :
    x * bill q A ≤ q * bill x A := by
  rw [bill_sum,bill_sum,mul_sum,mul_sum]
  refine sum_le_sum fun E he => ?_
  conv_lhs => rw [←Nat.succ_pred_eq_of_pos (card_pos.mpr (hb E he).1),pow_succ']
  conv_rhs => rw [←Nat.succ_pred_eq_of_pos (card_pos.mpr (hb E he).1),pow_succ']
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq.le hx _) (hq.trans_le hx).le) hq.le

theorem Offer.high {o : Offer V} (h : o.valid H W q)
    (hb : Based H W) (ht : Twin H) (hq : 0 < q) (ho : 1 < o.rate) :
    o.weight * bill q o.part ≤ o.cost * (2*q*W.card) := by
  have hf := Offer.sub h hb
  obtain ⟨hs,hd,hr,x,a,c,hx,hu,ha,_,hc,hp⟩ := h
  have hx' := hq.trans_le hx
  have h₁ := Families.high hf (ht.sub hs) hx' hu ha (ho.trans_le hc) hp
  have h₂ := mul_le_mul_of_nonneg_left (contracted hf hq hx) hr.le
  have h₃ := (mul_le_mul_of_nonneg_right hc (bill_pos hx'.le o.part)).trans h₁
  unfold weight
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  apply le_of_mul_le_mul_left _ hx'
  rw [mul_left_comm]
  exact h₂.trans ((mul_left_comm _ _ _).le.trans
    ((mul_le_mul_of_nonneg_left h₃ hq.le).trans_eq (by ring)))

end
end Flagship.Containers.Routing.Soft.Families
