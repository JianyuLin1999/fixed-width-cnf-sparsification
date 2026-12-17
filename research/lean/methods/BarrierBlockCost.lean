import BarrierShift

/-!
# A necessary budget for crossing a dyadic interval
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def due (l i : ℕ) := min (2^i) (max 1 (l-i))

def length (i k : ℕ) := min k (2*2^i) - min k (2^i)

theorem Transition.wage (g : Transition n k s p q t a M) : 1 ≤ a/q :=
  (one_le_div g.hq).mpr g.ha

theorem Transition.toll (g : Transition n k s p q t a M) (hh : k ≤ 4*2^i)
    (hd : (2:ℝ)^l ≤ q*n) :
    (due l i:ℝ) * (k - (s:ℝ)) ≤ 360*(2:ℝ)^i * (a/q) := by
  have hw := g.wage
  have h₀ : (0:ℝ) < 2^i := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hw h₀.le
  have h₂ : (due l i:ℝ) ≤ 2^i := by exact_mod_cast (min_le_left (2^i) (max 1 (l-i)))
  have h₃ : (k:ℝ) ≤ 4*2^i := by exact_mod_cast hh
  have h₄ : (s:ℝ) ≤ k := by exact_mod_cast g.down.le
  have h₅ : 0 ≤ a/q := by linarith
  by_cases hj : 6 ≤ l-i
  · by_cases hs : s+2 ≤ k
    · obtain ⟨z,hz,hn,hk,hz'⟩ :=
        scale_from_size (by omega : 0 < k) hh hd g.ha hj
      have hf := necessary hs g.hp g.ht g.top g.hu g.hq g.ha g.time hz hn hk g.cap g.ok
      have hb := accumulated (by linarith) hw hz' hf
      have he : (due l i:ℝ) ≤ (↑(l-i):ℝ) := by
        exact_mod_cast (show due l i ≤ l-i by unfold due;omega)
      have ht := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (k-1-s))
      have heq : (↑(k-1-s):ℝ) = k-1-(s:ℝ) := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];norm_num
      rw [heq] at hb ht
      linarith [mul_le_mul_of_nonneg_right h₃ h₅]
    · have hx : k = s+1 := by have := g.down;omega
      rw [hx,Nat.cast_add,Nat.cast_one]
      linarith
  · have hx : (due l i:ℝ) ≤ 6 := by
      exact_mod_cast (show due l i ≤ 6 by unfold due;omega)
    linarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h₄),
      Nat.cast_nonneg (α:=ℝ) s]

theorem length_mono (hs : s ≤ k) (i : ℕ) : length i s ≤ length i k ∧
    length i k - length i s ≤ k-s := by
  unfold length; omega

end
end Flagship.Containers.Routing.RatioBound.Barrier
