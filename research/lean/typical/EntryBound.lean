import TraceFlow

/-!
# Tracking all lower-dimensional traces along an avoidance event
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem entry_identity (s n i : ℕ) (x y z : ℝ) :
    (2^s/(n:ℝ)) * (traceRate s n i x y * (((s:ℝ)+1)*z)) =
      entryRate s n i x y * z := by
  rw [entryRate,traceRate,factor_succ]
  ring

theorem observe_upper (hn : 0 < n) (hi : i < j) (hd : 0 ≤ d) (hs : s < h)
    (hg : Uniform G (s+1)) (ht : TraceTest A F h j d)
    (hh : Tracked A F h j i x d) :
    observing A F G h i ≤ entryRate s n i x (tracked A F h j i d) * G.card +
      addition h j s d := by
  let y := tracked A F h j i d
  have he (v : Fin n) (_ : v ∈ univ) :
      traces A F (residualAt G v) i ≤ traceRate s n i x y * (residualAt G v).card +
        passing h j s d := hh s hs.le _ (residual_rank hg v)
  have hu := sum_le_sum he
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    residual_total hg,Nat.cast_succ] at hu
  apply (ht i hi s hs G hg).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 2^s/(n:ℝ))) d).trans
  rw [mul_add,entry_identity]
  have hf : (2^s/(n:ℝ))*(n*passing h j s d) = 2^s*passing h j s d := by field_simp
  rw [hf]
  have h₀ := passing_ge (by omega : 1 ≤ j) hd h s
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) hs.le) (hd.trans h₀)
  rw [addition,add_mul,one_mul]
  unfold y
  linarith only [h₀,h₁]

theorem entry_next (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : y ≤ x*z) (i s n : ℕ) :
    ((i:ℝ)+1)*entryRate s n i x y ≤ ((s:ℝ)+1)*traceRate (s+1) n (i+1) x z := by
  have hx' := zero_lt_one.trans_le hx
  have hh := factor_pos (s+1)
  rw [entryRate,traceRate,pow_succ,Nat.cast_succ]
  calc
    _ ≤ ((i:ℝ)+1)*(((s:ℝ)+1) * factor (s+1) * (x*(i+1)/n)^s * (x*z) / n) := by gcongr; linarith
    _ = _ := by ring

theorem zero_count (A F G : Finset (Point n)) (i : ℕ) :
    traces A F G i ≤ G.card * law A i (val F) := by
  rw [traces,←law_mul]
  refine law_mono fun X _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (flag_nn _)

theorem zero_trace (A F G : Finset (Point n)) (i h j : ℕ) (hd : 0 ≤ d) (x : ℝ) :
    traces A F G i ≤ traceRate 0 n i x (tracked A F h j i d) * G.card + passing h j 0 d := by
  apply (zero_count A F G i).trans
  simp only [traceRate,factor,show Nat.choose 0 2 = 0 by decide,pow_zero,one_mul,tracked,passing]
  have hh : 0 ≤ leakage h j d := by unfold leakage addition passing; positivity
  linarith only [hd,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hh) (Nat.cast_nonneg G.card)]

end
end Typical.Survival
