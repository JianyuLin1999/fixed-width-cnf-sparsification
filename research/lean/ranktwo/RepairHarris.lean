import RepairPlan

/-!
# Positive association for two decreasing functions under the sampling law
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem mix_cov (hp : 0 ≤ p) (hq : p ≤ 1) (ha : c ≤ a) (hb : d ≤ b)
    (h : a*b ≤ x) (h' : c*d ≤ y) :
    (p*a+(1-p)*c)*(p*b+(1-p)*d) ≤ p*x+(1-p)*y := by
  have hn := sub_nonneg.mpr hq
  have hh := mul_nonneg (mul_nonneg hp hn) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  linarith only [hh,mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_left h' hn]

theorem harris (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (W : Finset V)
    (hf : Antitone f) (hg : Antitone g) :
    mean W w t f * mean W w t g ≤ mean W w t (fun X => f X * g X) := by
  induction W using Finset.induction_on generalizing f g with
  | empty => simp [mean,Profile.line]
  | @insert i W hi ih =>
    rw [insert_mean hi,insert_mean hi,insert_mean hi]
    have aux (F : Finset V → ℝ) (h : Antitone F) :
        mean W w t (fun X => F (insert i X)) ≤ mean W w t F :=
      Profile.monotone ht (fun _ _ => (hw _).le) (fun X _ => h (subset_insert i X))
    apply mix_cov (exp_pos _).le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht (hw i).le))) (aux f hf) (aux g hg) (ih hf hg)
    exact ih (f:=fun X => f (insert i X)) (g:=fun X => g (insert i X))
      (fun _ _ h => hf (insert_subset_insert i h)) (fun _ _ h => hg (insert_subset_insert i h))

omit [DecidableEq V] in
theorem decreasing (H : Graph V) : Antitone (okay H) := by
  intro X Y hs
  have h : Legal H Y → Legal H X := fun h E he hh => h E he (Subset.trans hh hs)
  by_cases hy : Legal H Y
  · simp [okay,hy,h hy]
  simpa [okay,hy] using ok_nn H X

theorem union_law (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (H G : Graph V) (W : Finset V) :
    survive H W w t * survive G W w t ≤ survive (H ∪ G) W w t := by
  apply (harris hw ht W (decreasing H) (decreasing G)).trans
  apply le_of_eq
  apply Profile.same _ w t
  intro X _
  have hh : Legal (H ∪ G) X ↔ Legal H X ∧ Legal G X := by
    simp only [Legal,mem_union]
    aesop
  simp only [okay,hh]
  split_ifs <;> simp_all

theorem union_base (ha : Based H W) (hb : Based G W) : Based (H ∪ G) W := by
  intro E he
  exact (mem_union.mp he).elim (ha E) (hb E)

theorem union_loss (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (ha : Based H W) (hb : Based G W) :
    Dloss (H ∪ G) W w t ≤ Dloss H W w t + Dloss G W w t := by
  have hp := (Profile.safe ha ht (fun i _ => hw i)).1
  have hq := (Profile.safe hb ht (fun i _ => hw i)).1
  have h := log_le_log (mul_pos hp hq) (union_law hw ht H G W)
  rw [log_mul hp.ne' hq.ne'] at h
  unfold Dloss
  linarith only [h]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
