import PivotalSwap

/-!
# Exact expectation of the generating polynomial of the minimal differences
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem pointed_row (hZ : Z ⊆ W) (v : ℝ) (f : Finset V → ℝ) :
    (∑ F ∈ W.powerset, if pointed H Z F then v * f F else 0)
    = v * (∑ F ∈ (core H Z).powerset.erase ∅, f F) := by
  have he : W.powerset.filter (pointed H Z) = (core H Z).powerset.erase ∅ := by
    ext F
    simp only [mem_filter,mem_powerset,pointed,mem_erase,nonempty_iff_ne_empty]
    exact and_iff_right_of_imp fun hf => hf.2.trans ((filter_subset _ _).trans hZ)
  rw [←sum_filter,he,mul_sum]

theorem transport (hb : Based H W) (w : ℝ) (f : Finset V → ℝ) :
    op W w (fun X => okay H X * ∑ F ∈ live H X, w^F.card*f F)
      = op W w (fun Z => ∑ F ∈ (core H Z).powerset.erase ∅, f F) := by
  unfold op
  refine Eq.trans (sum_congr rfl fun X _ =>
    (opens_row hb (w^X.card) (fun F => w^F.card*f F) X).symm) ?_
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun F _ => swap hb w F (f F)) ?_
  rw [sum_comm]
  exact sum_congr rfl fun Z hZ => pointed_row (mem_powerset.mp hZ) _ f

theorem power_sum (D : Finset V) (x : ℝ) :
    (∑ F ∈ D.powerset.erase ∅, x^F.card) = (1+x)^D.card - 1 := by
  have h := prod_one_add (f:=fun _ : V => x) D
  simp only [prod_const] at h
  have h₁ := add_sum_erase D.powerset (fun F => x^F.card) (by simp : ∅ ∈ D.powerset)
  rw [card_empty,pow_zero,←h] at h₁
  linarith

theorem moment (hb : Based H W) (ha : 0 < a) (q : ℝ) :
    law W a (fun X => okay H X * bill q (live H X)) =
      law W a (fun Z => (1+q/odds a)^(core H Z).card - 1) := by
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have h := transport hb (odds a) (fun F => (q/odds a)^F.card)
  simp only [←mul_pow,mul_div_cancel₀ _ hw.ne',power_sum] at h
  simp only [law,bill_sum,h]

end Pivotal

end
end Flagship.Containers.Routing
