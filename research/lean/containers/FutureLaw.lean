import ResponseLaw
import LinkCover
import HeadTransfer

/-!
# The future avoidance probability after a deterministic insertion
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

def Z (H : Graph V) (W : Finset V) (t : ℝ) (X : Finset V) : ℝ :=
  law W t (fun Y => okay H (X ∪ Y))

def D (H : Graph V) (W : Finset V) (t : ℝ) (X : Finset V) : ℝ :=
  -Real.log (Z H W t X)

@[simp] theorem start (H : Graph V) (W : Finset V) (t : ℝ) :
    Z H W t ∅ = law W t (okay H) := by simp [Z]

theorem Z_nonneg (ht : 0 ≤ t) (H : Graph V) (W X : Finset V) : 0 ≤ Z H W t X :=
  accept_nonneg ht W (fun Y => Legal H (X ∪ Y))

theorem Z_le (ht : 0 ≤ t) (H : Graph V) (W X : Finset V) : Z H W t X ≤ 1 := by
  conv_rhs => rw [←law_const W t 1]
  exact law_mono ht fun _ _ => by unfold okay; split <;> norm_num

theorem Z_anti (ht : 0 ≤ t) (H : Graph V) (W : Finset V) :
    Antitone (Z H W t) := by
  intro X Y h
  apply law_mono ht
  intro S _
  by_cases hy : Legal H (Y ∪ S)
  · have hx := hy.mono (union_subset_union_left h)
    simp [okay,hx,hy]
  · simp only [okay,if_neg hy]
    split <;> norm_num

theorem Z_zero (hx : ¬Legal H X) (W : Finset V) (t : ℝ) : Z H W t X = 0 := by
  apply accept_eq (P := fun Y => Legal H (X ∪ Y))
  intro Y _
  have hh : ¬Legal H (X ∪ Y) := fun h => hx (h.mono subset_union_left)
  simp [testFn,hh]

theorem Z_pos (ht : 0 ≤ t) (hx : Legal H X) (W : Finset V) : 0 < Z H W t X := by
  have ha := odds_nonneg ht
  unfold Z law op
  refine div_pos (lt_of_lt_of_le ?_ (single_le_sum (f := fun Y => odds t^Y.card *
    okay H (X ∪ Y)) (fun Y _ => ?_) (mem_powerset.mpr (empty_subset W)))) (by positivity)
  · simp [okay,hx]
  unfold okay
  split <;> positivity

theorem D_nn (ht : 0 ≤ t) (hx : Legal H X) (W : Finset V) : 0 ≤ D H W t X :=
  neg_nonneg.mpr (Real.log_nonpos (Z_pos ht hx W).le (Z_le ht H W X))

theorem one_sub (ht : 0 ≤ t) (hx : Legal H X) (W : Finset V) :
    1 - Z H W t X ≤ D H W t X := by
  unfold D
  linarith [Real.log_le_sub_one_of_pos (Z_pos ht hx W)]

theorem start_loss (hb : Based H W) (ht : 0 ≤ t) :
    D H W t ∅ = loss (odds t) H W := by
  rw [D,start,(log_okay (fun E he => (hb E he).1) ht W).2,neg_neg]

end Sprinkle


end
end Flagship.Containers.Routing
