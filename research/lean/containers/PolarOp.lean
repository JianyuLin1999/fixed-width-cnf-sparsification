import PolarTile

/-!
# Replacing the proposing sample by the receiving sample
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

variable {P : Finset V}

theorem two_dim (hv : v ∉ W) (p q : ℝ) (f : Finset V → Finset V → ℝ) :
    op (insert v W) p (fun X => op (insert v W) q (f X)) =
    op W p (fun X => op W q (fun R => f X R + q*f X (insert v R) +
      p*(f (insert v X) R + q*f (insert v X) (insert v R)))) := by
  simp only [op_insert hv,op_plus]

omit [DecidableEq V] in
theorem op_up (hp : 0 ≤ p) {f g : Finset V → ℝ} (hg : ∀ X ⊆ W, f X ≤ g X) :
    op W p f ≤ op W p g :=
  sum_le_sum fun X hx => mul_le_mul_of_nonneg_left (hg X (mem_powerset.mp hx))
    (pow_nonneg hp X.card)

def total (A : Graph V) (L : Finset V → Finset V → Prop)
    (P W : Finset V) (p q : ℝ) :=
  op W p (fun X => op W q (fun R => bit (test A L P X R)))

theorem total_one (hd : Down L) (hv : v ∈ W) (hs : v ∉ P) (hq : 0 ≤ q) (hm : q ≤ p) :
    total A L P W p q ≤ total A L (insert v P) W p q := by
  have hh : v ∉ W.erase v := notMem_erase _ _
  conv_lhs => rw [total,←insert_erase hv,two_dim hh]
  conv_rhs => rw [total,←insert_erase hv,two_dim hh]
  exact op_up (hq.trans hm) fun _ hx => op_up hq fun _ hr =>
    tile hd (fun h => hh (hx h)) (fun h => hh (hr h)) hs hq hm

theorem total_up (hd : Down L) (hs : P ⊆ W) (hq : 0 ≤ q) (hm : q ≤ p) :
    total A L ∅ W p q ≤ total A L P W p q := by
  induction P using Finset.induction_on with
  | empty => exact le_rfl
  | @insert v P hv ih =>
    obtain ⟨hw,hp⟩ := insert_subset_iff.mp hs
    exact (ih hp).trans (total_one hd hw hv hq hm)

theorem total_law (W P : Finset V) (a b : ℝ) :
    law W a (fun X => law W b (fun R => bit (test A L P X R))) =
    total A L P W (odds a) (odds b) / (Real.exp b)^W.card / (Real.exp a)^W.card := by
  simp only [total,law,op,←mul_div_assoc,←sum_div]

end Shadow

end
end Flagship.Containers.Routing
