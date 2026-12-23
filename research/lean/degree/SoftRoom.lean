import SoftGauge
import SoftTouch

/-!
# Enough pairs for all copies in one step
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem enough (k : ℕ) (hq : 0 < q) (hb : 0 ≤ b)
    (hw : 1/q ≤ z) (hn : n ≤ z) (hz : b ≤ z) :
    (n:ℝ)*b*(1+b)*(2*2^k) ≤ (room z k:ℝ)*q^(k+2) := by
  let s := z+k+8
  let u := (2:ℝ)^s
  have h : (s:ℝ) ≤ u := by unfold u; exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  have h₁ : (z:ℝ)+1 ≤ u := (show (z:ℝ)+1 ≤ s by exact_mod_cast
    (show z+1 ≤ s by unfold s;omega)).trans h
  have h₂ : 2 ≤ u := (show (2:ℝ) ≤ s by exact_mod_cast
    (show 2 ≤ s by unfold s;omega)).trans h
  have h₃ : (2:ℝ)^k ≤ u :=
    pow_le_pow_right₀ (by norm_num) (show k ≤ s by unfold s;omega)
  have hn' : (n:ℝ) ≤ u := (Nat.cast_le.mpr hn).trans (by linarith)
  have hb' : b ≤ u := by linarith
  have hh : 1+b ≤ u := by linarith
  have hw' : 1/q ≤ u := by linarith
  rw [←div_le_iff₀ (by positivity),div_eq_mul_one_div,
      show 1/q^(k+2) = (1/q)^(k+2) by rw [div_pow,one_pow]]
  calc
    _ ≤ u*u*u*(u*u)*u^(k+2) := by gcongr
    _ = u^(k+7) := by rw [show k+7 = k+2+5 by omega,pow_add u (k+2)];ring
    _ ≤ u^s := pow_le_pow_right₀ (by linarith) (by unfold s;omega)
    _ = _ := by rw [room,sq,pow_mul];push_cast;rfl

theorem fits (V : Type) [Fintype V] (hq : 0 < q) (hb : 0 ≤ b)
    (hw : 1/q ≤ z) (hn : n ≤ z) (hz : b ≤ z) :
    ample V q b n (room z (Fintype.card V)) := by
  unfold ample
  rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  exact enough _ hq hb hw hn hz

end
end Flagship.Containers.Routing.Soft.Families
