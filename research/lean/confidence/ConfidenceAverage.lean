import ConfidenceBill

/-!
# A weighted Park–Pham estimate with no restriction on the time parameter
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

omit [DecidableEq V] in
theorem ticket_cost (hw : ∀ v, 0 < w v) (ha : 1 ≤ a) (F : Finset V) (d : ℕ) :
    ticket w a d F ≤ 1 / a^(d+1) := by
  have hp : 0 < a := by linarith
  unfold ticket
  split
  next h =>
    have hu := prod_le_prod (s:=F)
      (fun v _ => (first_degree hp (hw v)).1) (fun v _ => (first_degree hp (hw v)).2)
    rw [prod_const,one_div,inv_pow] at hu
    rw [← one_div] at hu
    exact hu.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ha (show d+1 ≤ F.card from h)))
  positivity

theorem average (hr : ranked H W k) (hw : ∀ v, 0 < w v) (ha : 1 ≤ a) (d : ℕ) :
    mean W w a (fun X => okay H X * bill H X d w) ≤ (2:ℝ)^k / a^(d+1) := by
  have hp : 0 < a := by linarith
  rw [ticket_mean hr.base hp hw,←Profile.fixed W w a (2^k/a^(d+1))]
  apply Profile.monotone hp.le (fun v _ => (hw v).le)
  intro Z _
  apply le_trans (sum_le_sum fun F _ => ticket_cost hw ha F d)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := card_le_card (erase_subset ∅ (core H Z).powerset)
  rw [card_powerset] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (size_core hr Z))

end
end Flagship.Containers.Routing.Precision
