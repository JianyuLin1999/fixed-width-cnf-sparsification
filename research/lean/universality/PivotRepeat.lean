import PivotDraw

/-!
# Amplifying an increasing property by independent trials
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V : Type*} [DecidableEq V] {W : Finset V} {g : Finset V → ℝ}


omit [DecidableEq V] in
theorem coin_factor (W : Finset V) (p x : ℝ) (f : Finset V → ℝ) :
    coin W p (fun Y => x * f Y) = x * coin W p f := by
  simpa using coin_linear W p x 0 f f

theorem coin_repeat (hg : Antitone g) (hg' : ∀ X, g X = 0 ∨ g X = 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : coin W p g ≤ 1/2)
    (hu : j * p ≤ 1) : coin W (j * p) g ≤ room j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine le_trans (b:=coin W 0 (fun _ => 1)) (coin_mono (by norm_num) (by norm_num) ?_) ?_
    · intro X _
      rcases hg' X with he|he <;> simp [he]
    rw [coin_fixed]
    norm_num [room]
  | succ j ih =>
    push_cast at hu ⊢
    have hb : j*p ≤ 1 := by linarith
    have hc : 0 ≤ (j:ℝ)*p := by positivity
    have hd : 0 ≤ j*p + p - j*p*p := by
      linarith [mul_le_mul_of_nonneg_left hp' hc]
    have hi : j*p + p - j*p*p ≤ (j+1)*p := by linarith [mul_nonneg hc hp]
    refine (coin_decreasing hd hi hu hg W).trans ?_
    rw [←coin_union]
    have hn : 0 ≤ coin W p g := by
      conv_lhs => rw [←coin_fixed W p 0]
      refine coin_mono hp hp' fun X _ => ?_
      rcases hg' X with he|he <;> simp [he]
    have hx (X : Finset V) (_ : X ⊆ W) :
        coin W p (fun Y => g (X ∪ Y)) ≤ coin W p g * g X := by
      rw [mul_comm,←coin_factor]
      refine coin_mono hp hp' fun Y _ => ?_
      rcases hg' X with he|he
      · rw [he,zero_mul,←he]
        exact hg subset_union_left
      rw [he,one_mul]
      exact hg subset_union_right
    refine (coin_mono hc hb hx).trans ?_
    rw [coin_factor,room,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih hb) hn).trans
      (mul_le_mul_of_nonneg_right ha (room_pos j).le)

theorem amplify (hg : Antitone g) (hg' : ∀ X, g X = 0 ∨ g X = 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : coin W p g ≤ 1/2)
    (hq : j * p ≤ q) (hu : q ≤ 1) : coin W q g ≤ room j :=
  (coin_decreasing (by positivity) hq hu hg W).trans
    (coin_repeat hg hg' hp hp' ha (hq.trans hu))

end
end Flagship.Containers.Routing.Universality.Pivot
