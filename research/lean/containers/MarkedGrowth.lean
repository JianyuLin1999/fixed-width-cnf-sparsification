import MarkedMean

/-!
# Control of the additive term in a link bound under a weighted restriction
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


theorem drift (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : Based H W)
    (hs : thinLinks H W q x d) (hu : d ≤ 1/2) :
    (∑ X ∈ inputs H W, tilt H W p q X * X.card) ≤
    (∑ X ∈ inputs H W, tilt H W p q X) * (2*(x+3*p*W.card)) := by
  let w := tilt H W p q
  let I := inputs H W
  have hz : (∑ X ∈ I,w X * (q * (blocked H W X).card + 3*p*W.card)) ≤
      (∑ X ∈ I,w X) * (x+3*p*W.card) + (∑ X ∈ I,w X*X.card) * (1/2) := by
    rw [sum_mul, sum_mul,←sum_add_distrib]
    refine sum_le_sum fun X hX => ?_
    have hv : q * (blocked H W X).card ≤ x+(1/2:ℝ)*X.card :=
      (hs X (mem_filter.mp hX).2).trans (by gcongr)
    have hw : 0 ≤ w X := tilt_nn hp
    nlinarith [mul_le_mul_of_nonneg_left hv hw]
  have hv : (∑ X ∈ I,w X * X.card) ≤ _ := (tilt_first hp hq hb).trans hz
  change (∑ X ∈ I,w X * X.card) ≤ (∑ X ∈ I,w X) * (2*(x+3*p*W.card))
  linarith

def envelope (W : Finset V) (p x d : ℝ) (m : ℕ) := x + 2*d*(3*p*W.card)*m

omit [DecidableEq V] in
theorem envelope_pos (hp : 0 ≤ p) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    0 ≤ envelope W p x d m := by unfold envelope; positivity

theorem one_step (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : Based H W)
    (hs : thinLinks H W q x d) (hu : d ≤ 1/2) (hd : 0 ≤ d) (m : ℕ) :
    (∑ X ∈ inputs H W, tilt H W p q X * envelope W p (x+d*X.card) d m) ≤
    (∑ X ∈ inputs H W, tilt H W p q X) * ((1+2*d)*envelope W p x d (m+1)) := by
  let w := tilt H W p q
  let I := inputs H W
  have hw : 0 ≤ ∑ X ∈ I,w X := sum_nonneg fun _ _ => tilt_nn hp
  have hz : (∑ X ∈ I, w X * X.card) ≤ (∑ X ∈ I, w X) * (2*(x+3*p*W.card)) :=
    drift hp hq hb hs hu
  calc
    _ = (∑ X ∈ I,w X) * envelope W p x d m + (∑ X ∈ I,w X * X.card) * d := by
      rw [sum_mul,sum_mul,←sum_add_distrib]
      exact sum_congr rfl fun X _ => by unfold w envelope; ring
    _ ≤ (∑ X ∈ I,w X) * envelope W p x d m + ((∑ X ∈ I,w X) * (2*(x+3*p*W.card))) * d :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hz hd)
    _ ≤ _ := by
      change _ ≤ (∑ X ∈ I,w X) * _
      rw [mul_assoc _ _ d, ←mul_add]
      apply mul_le_mul_of_nonneg_left _ hw
      unfold envelope
      rw [Nat.cast_succ]
      nlinarith [show 0 ≤ d^2*(3*p*W.card)*(m+1:ℝ) by positivity]

end
end Flagship.Containers.Routing
