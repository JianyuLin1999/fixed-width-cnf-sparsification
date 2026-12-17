import MarkedPrice

/-!
# A binomial moment for nonempty residual labels
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem nonempty_mass (hq : 0 ≤ q) (W : Finset V) :
    ∑ T ∈ W.powerset.erase ∅, q^T.card ≤ (q*W.card)*Real.exp (q*W.card) := by
  have ht := released_cost hq le_rfl W
  rw [←sum_erase_add _ _ (show ∅ ∈ W.powerset from mem_powerset.mpr (empty_subset _)),
    card_empty,pow_zero] at ht
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(q*W.card)))
    (Real.exp_pos (q*W.card)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
  linarith

theorem exp_card (hx : 2*x ≤ k) : Real.exp x ≤ 2^k := by
  calc
    _ ≤ Real.exp ((k:ℝ)*(1/2)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      have hh : Real.exp (1/2) * Real.exp (1/2) ≤ 3 := by
        rw [←Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
        exact Real.exp_one_lt_three.le
      nlinarith

def labels (W : Finset V) (m : ℕ) :=
  W.powerset.filter fun T => T.Nonempty ∧ T.card ≤ m

theorem lengths (hq : 0 ≤ q) (hm : j*(m-1) ≤ k) (hx : 2*(q*W.card) ≤ 2^j*k) :
    ∑ T ∈ labels W m, q^T.card ≤ 4^k * (q*W.card) := by
  let u : ℝ := 2^j
  let b := q/u
  have hu : 0 < u := by unfold u; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hh : 2*(b*W.card) ≤ k := by
    unfold b
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ hu,mul_comm (k:ℝ)]
    exact hx
  have hsub : labels W m ⊆ W.powerset.erase ∅ := fun T ht =>
    mem_erase.mpr ⟨(mem_filter.mp ht).2.1.ne_empty,(mem_filter.mp ht).1⟩
  calc
    _ ≤ ∑ T ∈ labels W m, ((2:ℝ)^k*u) * b^T.card := by
      refine sum_le_sum fun T ht => ?_
      obtain ⟨_,hn,hd⟩ := mem_filter.mp ht
      have ht' := card_pos.mpr hn
      have he : u*b = q := by unfold b;field_simp
      rw [←he,mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold u
      rw [←pow_mul,←pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hy := Nat.mul_le_mul_left j hd
      rw [Nat.mul_sub, Nat.mul_one] at hm
      omega
    _ ≤ ∑ T ∈ W.powerset.erase ∅, ((2:ℝ)^k*u) * b^T.card :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (2^k*u)*(b*W.card*Real.exp (b*W.card)) := by
      rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (nonempty_mass hb W) (by positivity)
    _ ≤ (2^k*u)*(b*W.card*2^k) := by gcongr;exact exp_card hh
    _ = _ := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      unfold b
      field_simp

end
end Flagship.Containers.Routing.Expansion
