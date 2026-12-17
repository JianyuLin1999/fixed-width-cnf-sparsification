import FutureStep

/-!
# Induction with a fixed reserve of sampling time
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

theorem induct (hj : 4 ≤ j) (hn : W.card ≤ 2^j) (hK : k ≤ 2^j)
    (hu : 0 < u) (hq : 0 ≤ q) (hq' : 2*q ≤ u) (ha : 512*q ≤ a)
    (hm : (k:ℝ) < (rateStep j)^m)
    (ht : (m:ℝ)*((↑(4*j:ℕ):ℝ)*a)+u ≤ t) (ht' : t ≤ 1)
    (hk : 1 ≤ k) (hr : ranked H W k) :
    ∃ G, Covers G H ∧ bill q G ≤ budget k (2^j) * (q/u) * D H W t ∅ := by
  have ha' : 0 ≤ a := by linarith
  induction m generalizing k t H with
  | zero =>
    rw [pow_zero] at hm
    exact ((show (1:ℝ) ≤ k by exact_mod_cast hk).not_gt hm).elim
  | succ m ih =>
    let c := (↑(4*j:ℕ):ℝ)*a
    have hc : 0 ≤ c := by unfold c;positivity
    have ht₁ : (m:ℝ)*c+c+u ≤ t := by
      rw [Nat.cast_succ,add_mul,one_mul] at ht
      exact ht
    have ht₂ : u ≤ t-c := by linarith [show 0 ≤ (m:ℝ)*c by positivity]
    by_cases he : k = 1
    · subst k
      exact easy (by linarith) (by linarith) hu hq (one_le_pow₀ (by norm_num)) hk hr
    obtain ⟨s,hs,hv,hd,hle⟩ := drop_ok hk (show 2 ≤ j by omega)
    rw [pow_succ] at hm
    have hh := lt_of_mul_lt_mul_right (hle.trans_lt hm) (step_pos _).le
    have hs' : 1 ≤ s := by omega
    have hi : ∀ A : Graph V, ranked A W s → ∃ G, Covers G A ∧
        bill q G ≤ budget s (2^j) * (q/u) * D A W (t-c) ∅ :=
      fun A hx => ih (le_trans hs.le hK) hh (by change (m:ℝ)*c+u ≤ t-c;linarith)
        (by linarith) hs' hx
    have hstep := step hj (by omega : 2 ≤ k) hs' hs hd hn hK hu hq hq' ha ht₂
      (by linarith) hr hi
    rw [show (↑(4*j:ℕ):ℝ)*a+(t-c) = t by unfold c; ring] at hstep
    exact hstep

theorem clock_budget (hj : 4 ≤ j) (hr : r < 2^l) :
    (r:ℝ) < rateStep j ^ ((2*j)*l) := by
  have hh : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h : 2 ≤ rateStep j ^ (2*j) := by
    unfold rateStep
    have h' := one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1/(2*j:ℝ) by positivity]
      : (-2:ℝ) ≤ 1/(2*j:ℝ)) (2*j)
    refine le_trans ?_ h'
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  rw [pow_mul]
  exact (show (r:ℝ) < 2^l by exact_mod_cast hr).trans_le
    (pow_le_pow_left₀ (by norm_num) h _)

end Sprinkle

end
end Flagship.Containers.Routing
