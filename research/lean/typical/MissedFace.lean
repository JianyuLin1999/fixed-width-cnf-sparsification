import FacetTokens

/-!
# Sampling lower-dimensional faces with replacement
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b d : ℝ}

def sample (w : Fin t → Token n) := univ.image fun i => (w i).1

theorem miss_words (F : Finset (Point n)) (C : Point n) (t : ℕ) :
    (probes t (tokens F)).filter (fun w => Free (sample w) C) =
      probes t (tokens F \ touching F C) := by
  ext w
  simp only [mem_filter,mem_probes,Free,sample,mem_image,mem_univ,true_and,touching]
  constructor
  · rintro ⟨hw,hf⟩ i
    exact mem_sdiff.mpr ⟨hw i,fun h => hf _ ⟨i,rfl⟩ (mem_filter.mp h).2⟩
  rintro hw
  refine ⟨fun i => (mem_sdiff.mp (hw i)).1,?_⟩
  rintro E ⟨i,rfl⟩ h
  exact (mem_sdiff.mp (hw i)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hw i)).1,h⟩)

theorem avoid_bound {N M : ℕ} (hn : 0 < N) (hm : M ≤ N)
    (hb : 0 < b) (hh : b < M) (hj : 1 ≤ j) (ht : 4*j*N/b < (t:ℝ)+1) :
    ((↑(N-M:ℕ):ℝ) / N)^t ≤ Real.exp (-3*j) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hc : (M:ℝ) ≤ N := Nat.cast_le.mpr hm
  have hcl : b ≤ (N:ℝ) := hh.le.trans hc
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have he : (↑(N-M:ℕ):ℝ) / N ≤ Real.exp (-(b/N)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [Nat.cast_sub hm,div_le_iff₀ hp,add_mul,neg_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  apply (pow_le_pow_left₀ (by positivity) he _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,← mul_div_assoc]
  have h₁ := (div_lt_iff₀ hb).mp ht
  rw [neg_le,le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hj' hp.le]

def missed (F : Finset (Point n)) (b : ℝ) (C : Point n) (w : Fin t → Token n) :=
  b < (touching F C).card ∧ Free (sample w) C

theorem miss_rate (F : Finset (Point n)) (C : Point n) (hb : 0 < b)
    (hj : 1 ≤ j) (ht : 4*j*(tokens F).card/b < (t:ℝ)+1) :
    avg (probes t (tokens F)) (fun w => flag (missed F b C w)) ≤ Real.exp (-3*j) := by
  by_cases hh : b < (touching F C).card
  · have hm : touching F C ⊆ tokens F := filter_subset _ _
    have hn : 0 < (tokens F).card :=
      (Nat.cast_pos.mp (hb.trans hh)).trans_le (card_le_card hm)
    simp only [missed,hh,true_and]
    rw [avg,flag_sum,miss_words,card_probes,card_probes,card_sdiff_of_subset hm,
      Nat.cast_pow,Nat.cast_pow,← div_pow]
    exact avoid_bound hn (card_le_card hm) hb hh hj ht
  simp only [missed,hh,false_and,flag_no (not_false)]
  simp [avg,(Real.exp_pos _).le]

theorem avg_le_some {ι : Type*} {K : Finset ι} {f : ι → ℝ} (hk : K.Nonempty)
    (h : avg K f ≤ d) : ∃ x ∈ K, f x ≤ d := by
  apply exists_le_of_sum_le (g:=fun _ => d) hk
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hk))).mp h

end
end Typical.Survival
