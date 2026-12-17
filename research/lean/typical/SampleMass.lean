import PairedFaces

/-!
# Sampling with replacement and tracking the cost of distinct observed faces
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
variable {ι : Type*} {I : Finset ι} {f : ι → Point n}

theorem probe_mean (hi : I.Nonempty) (i : Fin t) (v : ι → ℝ) :
    avg (probes t I) (fun w => v (w i)) = avg I v := by
  let w := fun (r : Fin t) (x : ι) => if i = r then v x else (1:ℝ)
  have h₁ (r : Fin t) : ∑ x ∈ I, w r x =
      (I.card:ℝ) * (if i = r then avg I v else 1) := by
    by_cases h : i = r
    · have hp : (I.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hi)).ne'
      simp [w,h,avg,mul_div_cancel₀ _ hp]
    simp [w,h]
  have h₂ (u : Fin t → ι) : ∏ r : Fin t, w r (u r) = v (u i) := by simp [w]
  have h₃ := prod_univ_sum (fun _ : Fin t => I) w
  simp_rw [h₁,h₂] at h₃
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h₃
  simp only [prod_ite_eq,mem_univ,if_true] at h₃
  have hp : 0 < (I.card:ℝ)^t := pow_pos (Nat.cast_pos.mpr (card_pos.mpr hi)) _
  rw [avg,card_probes,Nat.cast_pow,div_eq_iff hp.ne',mul_comm]
  exact h₃.symm

def picked (f : ι → Point n) (w : Fin t → ι) := univ.image (fun i => f (w i))

theorem picked_mass (hi : I.Nonempty) (hq : 0 ≤ q) (f : ι → Point n)
    (hb : 0 < b) (ht : (t:ℝ) ≤ 4*j*I.card/b) :
    avg (probes t I) (fun w => mass q (picked f w)) ≤
      (4*j/b)*∑ x ∈ I, q^(f x).card := by
  have hl (w : Fin t → ι) (_ : w ∈ probes t I) :
      mass q (picked f w) ≤ ∑ i, q^(f (w i)).card :=
    sum_image_le_of_nonneg (f:=fun E : Point n => q^E.card) (fun _ _ => by positivity)
  refine (avg_mono hl).trans ?_
  rw [avg_sum]
  simp_rw [show ∀ i : Fin t, avg (probes t I) (fun w => q^(f (w i)).card) =
    avg I (fun x => q^(f x).card) from fun i => probe_mean hi i (fun x => q^(f x).card)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ht (avg_nn (fun _ _ => by positivity))).trans
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hi)
  rw [avg]
  field_simp
  exact le_rfl

end
end Typical.Survival
