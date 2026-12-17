import RootExact

/-!
# The condition at one point forces a finite depth obstruction
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem falling_step (ha : 0 ≤ a) (hq : 0 < q) (hb : 0 < b) (hs : b ≤ x)
    (ht : jointLoss a b / q ≤ b) :
    x - jointLoss a x / q ≥ b - jointLoss a b / q := by
  have hx := hb.trans_le hs
  have hm := joint_scaled (b:=x) (y:=b) ha (by positivity : 0 ≤ b/x)
    ((div_le_one hx).mpr hs) (by rw [mul_div_cancel₀ _ hx.ne'])
  rw [←mul_div_assoc,div_le_iff₀ hx] at hm
  have hy := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hs)
  rw [div_mul_eq_mul_div,div_le_iff₀ hq] at hy
  field_simp
  apply le_of_mul_le_mul_right _ hb
  linarith

theorem finite_exit (ha : 0 ≤ a) (hq : 0 < q) (hb : 0 < b)
    (ht : chance a * chance b < chance (b*q)) :
    ∃ n, sequence a q n < b := by
  have hh : jointLoss a b / q < b := by
    rw [div_lt_iff₀ hq,←not_le,←chance_order,joint_exact ha]
    exact not_le.mpr ht
  let x := b - jointLoss a b / q
  have hx : 0 < x := sub_pos.mpr hh
  by_contra! hf
  have hl (n : ℕ) : sequence a q n + n*x ≤ a/q := by
    induction n with
    | zero => simp [sequence]
    | succ n ih =>
      have hc : x ≤ sequence a q n - jointLoss a (sequence a q n)/q :=
        falling_step ha hq hb (hf n) hh.le
      rw [sequence,Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (a/q/x)
  rw [div_lt_iff₀ hx] at hn
  linarith [hl n, hf n]

end Shadow

end
end Flagship.Containers.Routing
