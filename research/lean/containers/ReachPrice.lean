import ReachAt
import UniversalTail

/-!
# A dimension-free price bound with logarithms of sampled local volume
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



def Ready (L j l : ℕ) (q : ℝ) : Prop :=
  128 * scale j l * (1+L*q) ≤ 2^j

theorem divide (ha : 0 < a) (ht : a ≤ t) :
    ∃ n : ℕ, ∃ u : ℝ, a ≤ u ∧ u ≤ 2*a ∧ u ≤ t ∧ n*u = t := by
  let n := ⌊t/a⌋₊
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ t/a by
      rw [Nat.cast_one,one_le_div ha]; exact ht))
  have hn' : (0:ℝ) < n := by linarith
  refine ⟨n,t/n,?_,?_,?_,mul_div_cancel₀ _ hn'.ne'⟩
  · rw [le_div_iff₀ hn',mul_comm]
    exact (le_div_iff₀ ha).mp (Nat.floor_le (by exact div_nonneg (ha.le.trans ht) ha.le))
  · rw [div_le_iff₀ hn']
    have h : t/a < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ ha).mp h,mul_le_mul_of_nonneg_right hn ha.le]
  exact div_le_self (ha.le.trans ht) hn

theorem price (hj : 10 ≤ j) (hn : Near H L) (hs : Ready L j l q)
    (hr : ranked H W r) (hr' : 1 ≤ r) (hl : min r (2^j) < 2^l)
    (hq : 0 < q) (ht : scale j l * q ≤ t) (ht' : t ≤ 1) :
    ∃ G, Covers G H ∧ t * bill q G ≤ 4*q*loss (odds t) H W := by
  have hl' : 1 ≤ l := by
    by_contra! hh
    rw [show l = 0 by omega,pow_zero] at hl
    exact (not_le.mpr hl) (le_min hr' Nat.one_le_two_pow)
  have ha : 0 < scale j l := lt_of_lt_of_le (by norm_num) (scale_min hj hl')
  obtain ⟨n,u,h₁,h₂,h₃,he⟩ := divide (by positivity) ht
  have hu : 0 ≤ u := le_trans (by positivity) h₁
  unfold Ready at hs
  have hh : 0 ≤ scale j l * L * q := by positivity
  have htb : u ≤ 2^j*q := by
    linarith [mul_le_mul_of_nonneg_right (show 2*scale j l ≤ 2^j by linarith) hq.le]
  have hv : 64*(L*u) ≤ 2^j := by linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) L)]
  obtain ⟨G,hg,hc⟩ := at_time hj hn hr hr' hl hq h₁ (h₃.trans ht') htb hv
  refine ⟨G,hg,?_⟩
  have hd := amplify_loss hu hr.base n
  rw [he,start_loss hr.base (hu.trans h₃)] at hd
  calc
    _ = n * (u * bill q G) := by rw [←mul_assoc,he]
    _ ≤ n*(4*q*D H W u ∅) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hd hq.le]


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
