import EraseBit
import EraseCube

/-!
# A two-column exponential form of Hölder's inequality
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem exp_holder (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hf : avg W p (fun Y => exp (f Y)) ≤ exp a)
    (hg : avg W p (fun Y => exp (g Y)) ≤ exp b) :
    avg W p (fun Y => exp ((1-β)*f Y+β*g Y)) ≤ exp ((1-β)*a+β*b) := by
  have h₁ : avg W p (fun Y => exp (f Y-a)) ≤ 1 := by
    simp only [exp_sub,avg_div,div_le_one (exp_pos _)]
    exact hf
  have h₂ : avg W p (fun Y => exp (g Y-b)) ≤ 1 := by
    simp only [exp_sub,avg_div,div_le_one (exp_pos _)]
    exact hg
  have hx := avg_le (W:=W) (f:=fun Y => exp ((1-β)*(f Y-a)+β*(g Y-b)))
    (g:=fun Y => (1-β)*exp (f Y-a)+β*exp (g Y-b)) hp hp' (fun Y _ =>
      exp_mix hb hb' (f Y-a) (g Y-b))
  rw [avg_lin] at hx
  have hz : avg W p (fun Y => exp ((1-β)*(f Y-a)+β*(g Y-b))) ≤ 1 :=
    hx.trans (by nlinarith)
  have he : ∀ Y, (1-β)*(f Y-a)+β*(g Y-b) = ((1-β)*f Y+β*g Y)-((1-β)*a+β*b) :=
    fun _ => by ring
  simp only [he,exp_sub,avg_div,div_le_one (exp_pos _)] at hz
  exact hz

def Good (W : Finset V) (h : Finset V → ℝ) :=
  (∀ Y ⊆ W, 0 < h Y) ∧ ∀ X Y, X ⊆ Y → Y ⊆ W → h Y ≤ h X

theorem Good.restrict (hh : Good W h) (hx : X ⊆ W) : Good X h :=
  ⟨fun Y hY => hh.1 Y (hY.trans hx),fun A B hab hB => hh.2 A B hab (hB.trans hx)⟩

theorem Good.branch [DecidableEq V] (hh : Good (insert i W) h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Good W (fun X => (1-t)*h X+t*h (insert i X)) := by
  constructor
  · intro X hx
    exact mix_pos ht ht' (hh.1 X (hx.trans (subset_insert _ _)))
      (hh.1 _ (insert_subset_insert i hx))
  intro X Y hxy hy
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hh.2 X Y hxy (hy.trans (subset_insert _ _)))
      (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hh.2 _ _ (insert_subset_insert i hxy)
      (insert_subset_insert i hy)) ht)

end
end Flagship.Containers.Routing.Erasure
