import PivotWeights

/-!
# A weighted clique count with an additive error in the base

Write s for the square root of a cut discrepancy in vertex counts.
For n vertices the additive error is at most (2c)^n s, even if
the graph has loops or the vertex weights become very small.
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {C : A → A → Prop} {c s : ℝ} {f : A → ℝ}

def count (C : A → A → Prop) (c : ℝ) : ℕ → (A → ℝ) → ℝ
  | 0, _ => 1
  | n+1, f => ∑ x, f x * (c^n * count C c n (restricted C f x))

theorem count_nn (C : A → A → Prop) (hc : 0 ≤ c) (n : ℕ) (hf : UnitWeight f) :
    0 ≤ count C c n f := by
  induction n generalizing f with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    exact sum_nonneg fun x _ => mul_nonneg (hf x).1
      (mul_nonneg (pow_nonneg hc _) (ih (hf.restrict C x)))

theorem Jumbled.upper (h : Jumbled C c s) (hc : 1 ≤ c) (hs : 0 < s)
    (n : ℕ) (hf : UnitWeight f) :
    count C c n f ≤ (total f + margin c s n)^n := by
  induction n generalizing f with
  | zero => simp [count]
  | succ n ih =>
    obtain ⟨hn,hm,hi,hd⟩ := margin_bounds hc hs n
    have hc' := zero_lt_one.trans_le hc
    have ht := hf.nn
    have hi' := hn.trans hd
    let K := (total f + margin c s (n+1))^n
    have hk : 0 ≤ K := by unfold K; positivity
    let g := fun x => c^n * count C c n (restricted C f x)
    have good (x) (hx : x ∉ above C c s f) : g x ≤ K := by
      simp only [above,mem_filter,mem_univ,true_and,not_lt] at hx
      apply (mul_le_mul_of_nonneg_left (ih (hf.restrict C x)) (pow_nonneg hc'.le _)).trans
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg hc'.le (add_nonneg (hf.restrict C x).nn hn))
      linarith only [hx,hm]
    have crude (x) : g x ≤ c^n * K := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc'.le _)
      exact (ih (hf.restrict C x)).trans (pow_le_pow_left₀
        (add_nonneg (hf.restrict C x).nn hn) (add_le_add (sub_total hf C x) hd) _)
    rw [count,pow_succ']
    apply (upper_sum hf (h.above_size hs hf) hk (by positivity : 0 ≤ c^n*K) good crude).trans
    change _ ≤ (total f + margin c s (n+1))*K
    linarith only [mul_le_mul_of_nonneg_right hi hk]

theorem Jumbled.lower (h : Jumbled C c s) (hc : 1 ≤ c) (hs : 0 < s)
    (n : ℕ) (hf : UnitWeight f) (ht : margin c s n ≤ total f) :
    (total f - margin c s n)^n ≤ count C c n f := by
  induction n generalizing f with
  | zero => simp [count]
  | succ n ih =>
    obtain ⟨hn,hm,_,_⟩ := margin_bounds hc hs n
    have hc' := zero_lt_one.trans_le hc
    let K := (total f - margin c s (n+1))^n
    have hk : 0 ≤ K := pow_nonneg (sub_nonneg.mpr ht) _
    let g := fun x => c^n * count C c n (restricted C f x)
    have good (x) (hx : x ∉ below C c s f) : K ≤ g x := by
      simp only [below,mem_filter,mem_univ,true_and,not_lt] at hx
      have hv : total f - margin c s (n+1) ≤ c*(total (restricted C f x)-margin c s n) := by
        linarith only [hx,hm]
      have hr : margin c s n ≤ total (restricted C f x) := by
        apply le_of_mul_le_mul_left _ hc'
        linarith only [ht,hv]
      apply (pow_le_pow_left₀ (sub_nonneg.mpr ht) hv n).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (ih (hf.restrict C x) hr) (pow_nonneg hc'.le _)
    rw [count,pow_succ']
    refine le_trans ?_ (lower_sum hf (h.below_size hs hf) hk good (fun x =>
      mul_nonneg (pow_nonneg hc'.le _) (count_nn C hc'.le n (hf.restrict C x))))
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (le_trans (le_add_of_nonneg_right (mul_nonneg hc'.le hn)) hm)) hk

end
end Robust.Mixing
