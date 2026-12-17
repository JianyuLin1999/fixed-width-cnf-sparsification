import ReachStep

/-!
# Charging both rank reduction and thinning to the same time budget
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


theorem induct (hj : 4 ≤ j) (hZ : 1024 ≤ (2:ℝ)^j) (hK : k ≤ 2^j)
    (hu : 0 < u) (hq : 0 ≤ q) (hq' : 2*q ≤ u) (ha : 512*q ≤ a)
    (hm : (k:ℝ) < (rateStep j)^m)
    (ht : (m:ℝ)*(2*((↑(4*j:ℕ):ℝ)*a))+u ≤ t) (ht' : t ≤ 1)
    (htb : t ≤ 2^j*((↑(4*j:ℕ):ℝ)*a))
    (hv : 64*(L*t) ≤ 2^j) (hn : Near H L) (hk : 1 ≤ k) (hr : ranked H W k) :
    ∃ G, Covers G H ∧ bill q G ≤ budget k (2^j) * (q/u) * D H W t ∅ := by
  have ha' : 0 ≤ a := by linarith
  induction m generalizing k t H with
  | zero =>
    rw [pow_zero] at hm
    exact ((show (1:ℝ) ≤ k by exact_mod_cast hk).not_gt hm).elim
  | succ m ih =>
    let c := (↑(4*j:ℕ):ℝ)*a
    have hc : 0 ≤ c := by unfold c;positivity
    have ht₁ : (m:ℝ)*(2*c)+2*c+u ≤ t := by
      rw [Nat.cast_succ,add_mul,one_mul] at ht
      exact ht
    have ht₂ : u ≤ t-c-c := by linarith [show 0 ≤ (m:ℝ)*c by positivity]
    by_cases he : k = 1
    · subst k
      exact easy (by linarith) (by linarith) hu hq (one_le_pow₀ (by norm_num)) hk hr
    obtain ⟨s,hs,hv,hd,hle⟩ := drop_ok hk (show 2 ≤ j by omega)
    rw [pow_succ] at hm
    have hh := lt_of_mul_lt_mul_right (hle.trans_lt hm) (step_pos _).le
    have hs' : 1 ≤ s := by omega
    change t ≤ 2^j*c at htb
    have h₁ : 0 ≤ (L:ℝ) * c := by positivity
    have hi : ∀ A : Graph V, Near A L → ranked A W s → ∃ G, Covers G A ∧
        bill q G ≤ budget s (2^j) * (q/u) * D A W (t-c-c) ∅ :=
      fun A ha₁ hx => ih (le_trans hs.le hK) hh (by change (m:ℝ)*(2*c)+u ≤ t-c-c;linarith)
        (by linarith) (by change t-c-c ≤ 2^j*c; linarith) (by linarith) ha₁ hs' hx
    have hv' : 64*(L * chance (t-c)) ≤ 2^j := by
      have he' : chance (t-c) ≤ t-c := by unfold chance;linarith [Real.add_one_le_exp (-(t-c))]
      linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) L)]
    have hstep := step hj (by omega : 2 ≤ k) hs' hs hd hn hZ hv' hK hu hq hq' ha hc ht₂
      (by linarith) (by linarith) hr hi
    rw [show (↑(4*j:ℕ):ℝ)*a+(t-c) = t by unfold c; ring] at hstep
    exact hstep

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
