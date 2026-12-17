import MissedFace

/-!
# One deterministic level of the descending cover
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b d : ℝ}

def protectedBy (F G : Finset (Point n)) (b : ℝ) (B : Point n) :=
  ∀ C ⊆ B, Free G C → ((touching F C).card:ℝ) ≤ b

theorem protection (B : Point n) (hj : 1 ≤ j) (hs : B.card = j) (hb : 0 < b)
    (ht : 4*j*(tokens F).card/b < (t:ℝ)+1) :
    avg (probes t (tokens F)) (fun w => flag (¬protectedBy F (sample w) b B)) ≤
      Real.exp (-2*j) := by
  have hh (w : Fin t → Token n) (_ : w ∈ probes t (tokens F)) :
      flag (¬protectedBy F (sample w) b B) ≤ ∑ C ∈ B.powerset, flag (missed F b C w) := by
    by_cases h : protectedBy F (sample w) b B
    · rw [flag_no (not_not.mpr h)]
      exact sum_nonneg fun _ _ => flag_nn _
    apply (flag_le _).trans
    unfold protectedBy at h
    push Not at h
    obtain ⟨C,hc,hf,hg⟩ := h
    have he : missed F b C w := ⟨hg,hf⟩
    exact (flag_yes he).ge.trans (single_le_sum (f:=fun C => flag (missed F b C w))
      (fun _ _ => flag_nn _) (mem_powerset.mpr hc))
  apply (avg_mono hh).trans
  rw [avg_sum]
  apply (sum_le_sum (fun C _ => miss_rate F C hb hj ht)).trans
  rw [sum_const,card_powerset,nsmul_eq_mul,hs,Nat.cast_pow,Nat.cast_ofNat]
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h j)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem avg_comm {ι κ : Type*} (K : Finset ι) (L : Finset κ) (f : ι → κ → ℝ) :
    avg K (fun x => avg L fun y => f x y) = avg L (fun y => avg K fun x => f x y) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem select_faces (ha : Uniform A j) (hf : Uniform F (s+1)) (hj : 1 ≤ j) (hb : 0 < b) :
    ∃ G : Finset (Point n), Uniform G s ∧ (G.card:ℝ) ≤ 4*j*(tokens F).card/b ∧
      avg A (fun B => flag (¬protectedBy F G b B)) ≤ Real.exp (-2*j) := by
  let t := ⌊4*j*(tokens F).card/b⌋₊
  have hn : (probes t (tokens F)).Nonempty := by
    rw [← card_pos,card_probes]
    by_cases h : (tokens F).card = 0
    · simp [t,h]
    exact pow_pos (Nat.pos_of_ne_zero h) _
  have he : avg (probes t (tokens F))
      (fun w => avg A (fun B => flag (¬protectedBy F (sample w) b B))) ≤ Real.exp (-2*j) := by
    rw [avg_comm]
    exact avg_le (Real.exp_pos _).le fun B h => protection B hj (ha _ h) hb (Nat.lt_floor_add_one _)
  obtain ⟨w,hw,hu⟩ := avg_le_some hn he
  refine ⟨sample w,?_,?_,hu⟩
  · intro Y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact token_rank hf (mem_probes.mp hw i)
  have hh : (sample w).card ≤ t := card_image_le.trans (by simp)
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))

end
end Typical.Survival
