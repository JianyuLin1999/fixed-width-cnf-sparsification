import ReachTail

/-!
# An explicit rank-independent conclusion in terms of q times the local size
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


namespace Reach



theorem absorb_cube (hi : 48 ≤ i) :
    2^26 * (i:ℝ)^3 ≤ 2^i := by
  induction i,hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h : 48 ≤ (i:ℝ) := by exact_mod_cast hi
    have he := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ i+1)
      (by linarith : (i:ℝ)+1 ≤ (5/4:ℝ)*i) 3
    rw [Nat.cast_succ,pow_succ (2:ℝ) i]
    linarith [show (0:ℝ) ≤ (i:ℝ)^3 by positivity]

theorem scale_cube (hi : 48 ≤ i) (hl : l ≤ 2*i+1) :
    scale (2*i) l ≤ 2^19*(i:ℝ)^3 := by
  have h : 48 ≤ (i:ℝ) := by exact_mod_cast hi
  have he : (l:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast hl
  unfold scale
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show (l:ℝ) ≤ 4*i by linarith) (sq_nonneg (i:ℝ))]

theorem ready (hi : 48 ≤ i) (hl : l ≤ 2*i+1) (hv : 1+L*q ≤ 2^i) :
    Ready L (2*i) l q := by
  have h : 128*scale (2*i) l ≤ 2^i := by linarith [scale_cube hi hl,absorb_cube hi]
  unfold Ready
  refine (mul_le_mul_of_nonneg_left hv (by unfold scale;positivity : 0 ≤ 128*scale (2*i) l)).trans ?_
  conv_rhs => rw [two_mul i,pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem cube_tail (hi : 48 ≤ i) (hn : Near H L) (hv : 1+L*q ≤ 2^i)
    (hr : ∀ E ∈ H, E ⊆ W) (hq : 0 < q)
    (hp : 2^19 * (i:ℝ)^3 * q ≤ p) (hp' : p ≤ 1)
    (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hl : min (W.card+1) (2^(2*i)) < 2^(2*i+1) := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [pow_succ]
    have := Nat.one_le_two_pow (n:=2*i)
    omega
  exact full_tail (by omega) hn (ready hi le_rfl hv)
    (fun E he => ⟨hr E he,(card_le_card (hr E he)).trans (Nat.le_succ _)⟩)
    (by omega) hl hq ((mul_le_mul_of_nonneg_right (scale_cube hi le_rfl) hq.le).trans hp) hp' hw


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
