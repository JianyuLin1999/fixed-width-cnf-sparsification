import PivotEraseLong

/-!
# The coefficient and time schedules for dyadic ranks
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def allowance (k : ℕ) : ℝ := 3-1/(2:ℝ)^(k+1)

theorem allowance_le (k : ℕ) : allowance k ≤ 3 :=
  sub_le_self _ (by positivity)

theorem allowance_pos (k : ℕ) : 0 < allowance k := by
  have he : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  unfold allowance
  linarith [one_div_le_one_div_of_le one_pos he]

theorem allowance_step (hk : 0 < k) :
    allowance k + 1/(2:ℝ)^(k+2) ≤ allowance (2*k) := by
  have he : (2:ℝ)^(k+2) ≤ 2^(2*k+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : 1/(2:ℝ)^(k+1) = 2*(1/(2:ℝ)^(k+2)) := by
    rw [pow_succ (2:ℝ) (k+1)]
    field_simp
  unfold allowance
  linarith [one_div_le_one_div_of_le (by positivity) he]

def Span (P p q : ℝ) (n : ℕ) := 3*P/4 + (n:ℝ)*draw q ≤ p

theorem Span.step (ht : Room P p) (hq : 0 < q) (hu : Span P p q (n+1)) :
    draw q ≤ P/4 ∧ Split p (draw q) (remProb p (draw q)) ∧
      Room P (remProb p (draw q)) ∧ Span P (remProb p (draw q)) q n := by
  have ha := draw_pos hq
  have hn := mul_nonneg (show (0:ℝ) ≤ n by positivity) ha.le
  unfold Span at hu ⊢
  rw [Nat.cast_add,Nat.cast_one] at hu
  have hp : draw q < p := by linarith [ht.pos]
  have hs := Split.rem ht.lt ha hp
  have hb : remProb p (draw q) ≤ p := by
    rw [remProb,div_le_iff₀ (sub_pos.mpr hs.fst_lt)]
    nlinarith [ht.lt]
  refine ⟨by linarith [ht.hi],hs,⟨ht.pos,ht.small,?_,hb.trans ht.hi⟩,?_⟩ <;>
    linarith [hs.total,mul_pos ha hs.snd]

end
end Flagship.Containers.Routing.Erasure
