import CenterExceptions

/-!
# Exceptional short cliques, uniformly over all the marked sets
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}


def atypical (H : Graph n 2) (F : Finset (Point n)) (t i : ℕ) (e : ℝ) (Y : Point n) :=
  (layer i H).filter fun X => Y ⊆ X ∧ excessive H F t i e X Y

structure Calibrated (H : Graph n 2) (j t : ℕ) (x e : ℝ) : Prop where
  size : 0 < n
  length : t+1 ≤ j
  pos : 0 < t
  accurate : Accurate j (t+1) e H
  common : Common (t+t) x H
  nonnegative : 0 ≤ x
  error : 0 < e
  small : e ≤ 1/2
  comparison : x ≤ e
  square : 16*x ≤ e^2

theorem Calibrated.pinned_rare (hc : Calibrated H j t x e)
    (hi : i ≤ t) (F : Finset (Point n)) (Y : Point n) :
    ((atypical H F t i e Y).card:ℝ) ≤
      exceptionalSize t e*(2*((t:ℝ)*2^t/n)^(Y.card+1)*ideal n 2 0 i) := by
  obtain ⟨B,hB,hb⟩ := center_exceptions hc.size hc.common hc.nonnegative hc.error
    (by linarith [hc.small]) hc.comparison hc.square hi F Y
  have h : atypical H F t i e Y ⊆ B.biUnion (fun v => if v ∈ Y then ∅ else pinned H i (insert v Y)) := by
    intro X hx
    obtain ⟨hl,hy,he⟩ := mem_filter.mp hx
    obtain ⟨v,hv,hxv,hvy⟩ := hb X (uniform_layer _ _ _ hl) hy he
    exact mem_biUnion.mpr ⟨v,hv,by rw [if_neg hvy]; exact mem_filter.mpr ⟨hl,insert_subset hxv hy⟩⟩
  have hp := ideal_pos hc.size 2 0 i
  apply (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  have he (v : Fin n) (_ : v ∈ B) :
      ((if v ∈ Y then ∅ else pinned H i (insert v Y)).card:ℝ) ≤
      2*((t:ℝ)*2^t/n)^(Y.card+1)*ideal n 2 0 i := by
    split
    · simp only [card_empty,Nat.cast_zero]; positivity
    rename_i hv
    have hr := pin_bound hc.size hc.accurate hc.small (Nat.le_succ t)
      ((Nat.le_succ t).trans hc.length) hi (insert v Y)
    rwa [card_insert_of_notMem hv] at hr
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hB (by positivity)

def rare (H : Graph n 2) (F : Finset (Point n)) (t i h : ℕ) (e : ℝ) :=
  (range h).biUnion fun s => (sets n s).biUnion (atypical H F t i e)

theorem Calibrated.by_size (hc : Calibrated H j t x e) (hi : i ≤ t)
    (hs : s < h) (F : Finset (Point n)) :
    (((sets n s).biUnion (atypical H F t i e)).card:ℝ) ≤
    (2*exceptionalSize t e*((t:ℝ)*2^t)^h/n)*ideal n 2 0 i := by
  have ht := hc.pos
  have hn := hc.size
  have hp := ideal_pos hn 2 0 i
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have he (Y) (hy : Y ∈ sets n s) : ((atypical H F t i e Y).card:ℝ) ≤
      exceptionalSize t e*(2*((t:ℝ)*2^t/n)^(s+1)*ideal n 2 0 i) := by
    simpa only [mem_sets.mp hy] using hc.pinned_rare hi F Y
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,card_sets]
  have hz := size_pos t e
  apply (mul_le_mul_of_nonneg_right (show (n.choose s:ℝ) ≤ (n:ℝ)^s by exact_mod_cast Nat.choose_le_pow n s)
    (by positivity)).trans
  have hh : ((t:ℝ)*2^t)^(s+1) ≤ ((t:ℝ)*2^t)^h := pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast ht) (one_le_pow₀ (by norm_num))) hs
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity)) (Nat.cast_nonneg n)) hp.le)
  rw [div_pow,pow_succ (n:ℝ)]
  exact le_of_eq (by field_simp)

theorem Calibrated.rare_count (hc : Calibrated H j t x e) (hi : i ≤ t)
    (hl : h*(2*exceptionalSize t e*((t:ℝ)*2^t)^h/n) ≤ e) (F : Finset (Point n)) :
    ((rare H F t i h e).card:ℝ) ≤ e*ideal n 2 0 i := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun _ hs => hc.by_size hi (mem_range.mp hs) F)).trans
  rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (ideal_pos hc.size _ _ _).le

end
end Typical.Survival
