import SignedMissCore
import PositiveMass

/-! Fixed-degree polynomials over a prime field give the existing finite
good-signed-test Sample interface, for any retained third of the alphabet. -/
namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]

theorem field_positive_miss (r : ℕ) (x : X ↪ ZMod p) (ks : r+2 ≤ Fintype.card X)
    (large : 48*(r+2)*(r+1)^2 ≤ Fintype.card X)
    (K : Finset (Finset (X×ZMod p))) (width : ∀ P∈K,P.card≤r+1)
    (good : (level (V:=X×ZMod p) (r+2)).card ≤ 24*(blocked K (r+2)).card) :
    (((letters (k:=r+2) x).filter (avoids K)).card:ℝ)*Fintype.card X
      ≤ 48*(r+2:ℝ)*(r+1)*(letters (k:=r+2) x).card := by
  have room : r+1 < Fintype.card (X × ZMod p) := by
    simp only [Fintype.card_prod,ZMod.card]
    have := (Fact.out : p.Prime).two_le
    have mul := Nat.le_mul_of_pos_right (Fintype.card X) (show 0<p by omega)
    omega
  have tr := transverse_good K (r+1) width (by omega) room (by omega) (by
    rw [ZMod.card]; exact (Fact.out : p.Prime).pos) large good
  exact positive_miss_from_rows r x ks K (row_density x ks K tr)

theorem field_signed_sample (r : ℕ) (x : X ↪ ZMod p) (ks : r+2 ≤ Fintype.card X)
    (large : 48*(r+2)*(r+1)^2 ≤ Fintype.card X)
    (powle : (Fintype.card X)^(r+2) ≤ p)
    (R : Finset (Finset (X×ZMod p))) (sub : R⊆letters (k:=r+2) x)
    (kept : (letters (k:=r+2) x).card ≤ 3*R.card) :
    ExactWidth.Prefix.Sample (r+2) R (3*(48*(r+2:ℝ)*(r+1)+2*(r+2))/Fintype.card X) := by
  have rewrite : ((r+2:ℕ):ℝ) = (r:ℝ)+2 := by norm_cast
  apply (by simpa only [rewrite] using (sample_of_graphs x ks (by omega) (by omega) (by simpa using powle) R sub kept
    (48*(r+2:ℝ)*(r+1)) (by positivity)))
  intro K h good
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    field_positive_miss r x ks large K (fun P hp=>by have := h P hp;omega) good

#print axioms field_positive_miss
#print axioms field_signed_sample
end ExplicitCNF.Signed
