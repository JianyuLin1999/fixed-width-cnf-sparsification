import PivotExtend

/-!
# How many original vertices must survive for a test to be eligible
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def need (D : ℕ) (C : Host n) := (vertices C).card - (parts C + 2 * C.card / D)

theorem need_upper (hn : C.Nonempty) (hc : C ⊆ pairs n) (D : ℕ) :
    parts C + need D C ≤ (vertices C).card := by
  have hh := ((has_parts hn).size hc).2
  exact (Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.le_add_right (parts C) (2*C.card/D)) _) _).trans_eq
    (Nat.add_sub_of_le hh)

theorem need_sample (hd : 0 < D) (he : eligible D U C) :
    need D C ≤ (vertices C ∩ U).card := by
  let z := (vertices C \ U).card
  have hz : (z - parts C) ≤ 2*C.card / D := by
    rw [Nat.le_div_iff_mul_le hd,mul_comm,Nat.mul_sub]
    unfold z
    unfold eligible at he
    omega
  have h := card_sdiff_add_card_inter (vertices C) U
  unfold z at hz
  unfold need
  omega

theorem need_lower (hd : 0 < D) (he : 2 ≤ (D:ℝ)*η)
    (hr : 0 < ρ) (hk : 1/ρ = α+4*η)
    (hn : C.Nonempty) (hc : C ⊆ pairs n) (ho : One C ρ) :
    (α+3*η)*C.card ≤ (need D C:ℝ) := by
  have h : (C.card:ℝ)/ρ ≤ (vertices C).card - (parts C:ℝ) := by
    rw [div_le_iff₀ hr,mul_comm]
    exact (has_parts hn).density hc ho
  rw [div_eq_mul_one_div,hk] at h
  have h₁ : ((2*C.card/D:ℕ) : ℝ) ≤ η * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < D)
    have h₂ : ((2*C.card/D:ℕ) : ℝ) * D ≤ 2 * (C.card:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2*C.card) D
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) C.card)]
  have h₂ : ((vertices C).card:ℝ) ≤ (need D C:ℝ) + (parts C:ℝ) + ((2*C.card/D:ℕ):ℝ) := by
    exact_mod_cast (show (vertices C).card ≤ need D C + parts C + 2*C.card/D by unfold need;omega)
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot
