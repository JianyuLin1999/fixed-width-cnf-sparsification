import MarkedReport

/-!
# Changing the sampling law to pay for an arbitrary number of simultaneous blocks
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def tilt (H : Graph V) (W : Finset V) (p a : ℝ) (Y : Finset V) :=
  p^Y.card * Real.exp (a * (blocked H W Y).card)

theorem tilt_nn (hp : 0 ≤ p) : 0 ≤ tilt H W p a Y := by
  unfold tilt
  positivity

omit [DecidableEq V] in
theorem released_cost (hq : 0 ≤ q) (ha : q ≤ a) (J : Finset V) :
    (∑ T ∈ J.powerset, q^T.card) ≤ Real.exp (a*J.card) := by
  have h := Finset.prod_one_add (f := fun _ : V => q) J
  simp only [prod_const] at h
  rw [← h,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a]) _

def fare (H : Graph V) (W : Finset V) (p a q α : ℝ) (s : ℕ) (Y P T : Finset V) :=
  tilt H W p a Y * α^s * q / Real.exp (a * (freed H W Y P).card) * q^T.card

theorem fare_nn (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ α) :
    0 ≤ fare H W p a q α s Y P T := by
  unfold fare tilt
  positivity

theorem discounted (hx : X ⊆ Y \ P) (ha : 0 ≤ a) :
    Real.exp (a * (blocked H W X).card) * Real.exp (a * (freed H W Y P).card) ≤
      Real.exp (a * (blocked H W Y).card) := by
  have h₁ := card_le_card (falls (H := H) (W := W) hx)
  have h₂ := card_le_card (falls (H := H) (W := W) (sdiff_subset : Y \ P ⊆ Y))
  have h₃ : (blocked H W X).card + (freed H W Y P).card ≤ (blocked H W Y).card := by
    rw [freed,card_sdiff_of_subset (falls sdiff_subset)]
    omega
  rw [← Real.exp_add,Real.exp_le_exp,←mul_add,←Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₃) ha

theorem Swap.fee (hc : Swap H W X F C s k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ α) (hl : α ≤ 1) (hv : q ≤ p*α)
    (ha : 0 ≤ a) (hP : X ⊆ (X ∪ C) \ P) (ht : F.card = C.card + (T.card+1)) :
    tilt H W p a X * q^F.card ≤ fare H W p a q α s (X ∪ C) P T := by
  have hq' : q^C.card ≤ p^C.card * α^s :=
    (pow_le_pow_left₀ hq hv _).trans ((mul_pow _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hl hc.room) (by positivity)))
  have hd := discounted (H := H) (W := W) hP ha
  unfold fare tilt
  rw [ht, pow_add, pow_succ,card_union_of_disjoint (disjoint_of_subset_right hc.part hc.apart),
    pow_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = (p^X.card * q^T.card * q) * q^C.card *
        (Real.exp (a * (blocked H W X).card) * Real.exp (a * (freed H W (X ∪ C) P).card)) := by ring
    _ ≤ (p^X.card * q^T.card * q) * (p^C.card * α^s) *
        Real.exp (a * (blocked H W (X ∪ C)).card) := by gcongr
    _ = _ := by ring

end
end Flagship.Containers.Routing
