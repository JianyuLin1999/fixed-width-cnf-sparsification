import RankExpense

/-!
# Integral covers from a linear bound on blocked vertices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def duration (j : ℕ) := (2*j)*j

theorem time_bound (hj : 2 ≤ j) (hr : r < 2^j) :
    (r:ℝ) < rateStep j ^duration j := by
  have hh : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h : 2 ≤ rateStep j ^ (2*j) := by
    unfold rateStep
    have h' := one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1/(2*j:ℝ) by positivity]
      : (-2:ℝ) ≤ 1/(2*j:ℝ)) (2*j)
    refine le_trans ?_ h'
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  rw [duration,pow_mul]
  exact (show (r:ℝ) < 2^j by exact_mod_cast hr).trans_le
    (pow_le_pow_left₀ (by norm_num) h _)

theorem link_cover (hj : 2 ≤ j) (hr : r < 2^j) (hH : ranked H W r)
    (hq : 0 < q) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (ht : thinLinks H W q x d) (hm : 2*d*duration j ≤ 1) :
    ∃ G, Covers G H ∧ bill q G ≤ 24 * (x + 1536*d*q*W.card*duration j) := by
  have hu : (1:ℝ) ≤ duration j := by
    exact_mod_cast (show 1 ≤ duration j by unfold duration; nlinarith)
  obtain ⟨G,hg,hc⟩ := link_budget hj hr.le hq (by nlinarith) hd hH
    Subset.rfl hH ht hx (time_bound hj hr)
  have he : (1+2*d)^duration j ≤ 3 := by
    calc
      _ ≤ (Real.exp (2*d))^duration j := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (2*d)]) _
      _ ≤ Real.exp 1 := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; linarith
      _ ≤ _ := Real.exp_one_lt_three.le
  refine ⟨_,hg,hc.trans ?_⟩
  have h₁ : total r ≤ 8 := by unfold total; linarith [show (0:ℝ) ≤ (1/2:ℝ)^r by positivity]
  have h₂ : total r * (1+2*d)^duration j ≤ 24 :=
    (mul_le_mul h₁ he (by positivity) (by norm_num)).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_right h₂ (envelope_pos (W := W) (m := duration j)
    (by positivity : 0 ≤ 256*q) hd hx)).trans_eq (by unfold envelope; ring)

theorem square_log (hr : 2 ≤ r) (hH : ranked H W r) (hq : 0 < q) (hd : 0 ≤ d)
    (ht : ∀ Y, Legal H Y → q * (blocked H W Y).card ≤ d * Y.card)
    (hm : 4*d*(r.log2+1:ℝ)^2 ≤ 1) :
    ∃ G, Covers G H ∧ bill q G ≤ 73728 * d * q * W.card * (r.log2+1:ℝ)^2 := by
  have hj : 2 ≤ r.log2+1 := by
    have h := Nat.lt_log2_self (n := r)
    by_contra! hc
    rw [show r.log2 = 0 by omega] at h
    norm_num at h
    omega
  have hD : (duration (r.log2+1) : ℝ) = 2*(r.log2+1:ℝ)^2 := by
    unfold duration;push_cast; ring
  obtain ⟨G,hg,hc⟩ := link_cover hj Nat.lt_log2_self hH hq hd (le_refl (0:ℝ))
    (fun Y hy => by simpa using ht Y hy) (by rw [hD];linarith)
  exact ⟨_,hg,hc.trans_eq (by rw [hD];ring)⟩

end
end Flagship.Containers.Routing
