import BlockRow

/-!
# The best uniform activity allowed by rows of bounded size
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

def activity (d : ℝ) (k : ℕ) := (1 - (1 - d)^k) / k

theorem positive (hd : 0 < d) (hd' : d ≤ 1) (hk : 0 < k) : 0 < activity d k :=
  div_pos (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hd') (by linarith) hk.ne'))
    (by positivity)

theorem activity_nn (hd : 0 ≤ d) (hd' : d ≤ 1) (k : ℕ) : 0 ≤ activity d k :=
  div_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hd') (by linarith)))
    (by positivity)

theorem last_term (hd' : d ≤ 1) (n : ℕ) :
    (n:ℝ) * (1-d)^n * d ≤ 1 - (1-d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_nonneg (pow_nonneg (sub_nonneg.mpr hd') n) (sq_nonneg d)
    have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem rate_mono (hd' : d ≤ 1) (hn : 0 < n) (hk : n ≤ k) :
    activity d k ≤ activity d n := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ ih
    have hkn : 0 < k := hn.trans_le hk
    unfold activity
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,Nat.cast_succ]
    linarith only [last_term hd' k]

omit [DecidableEq V] in
theorem uniform (hd' : d ≤ 1) (hr : ∀ E ∈ H, E.card ≤ k) :
    feasible H (fun _ => d) (fun _ => activity d k) := by
  intro E he S hs
  simp only [rests,prod_const,sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos S.card with ht|ht
  · simp [ht]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < S.card)).mp
    (rate_mono hd' ht ((card_le_card hs).trans (hr _ he)))

end
end Flagship.Containers.Routing.Transversal
