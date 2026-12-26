import RepairHarris

/-!
# Transferring an integral cover price across edited edges
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

omit [DecidableEq V] in
theorem costly_mono (h : H ⊆ G) (hc : Costly H w T) : Costly G w T :=
  fun F hf => hc F ⟨fun E he => hf.1 E (h he),hf.2⟩

theorem costly_trim (hw : ∀ i, 0 < w i) (ha : Based G W) (hc : Costly G w T) (H : Graph V) :
    Costly H w (T - Fragments.price w (G \ H)) := by
  intro F hf
  have hh : Hits (F ∪ (G \ H)) G := by
    constructor
    · intro E he
      by_cases h : E ∈ H
      · obtain ⟨X,hx,hs⟩ := hf.1 E h
        exact ⟨X,mem_union_left _ hx,hs⟩
      exact ⟨E,mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩),Subset.rfl⟩
    intro E he
    rcases mem_union.mp he with h|h
    · exact hf.2 _ h
    exact (ha _ (mem_sdiff.mp h).1).1
  exact sub_le_iff_le_add.mpr ((hc _ hh).trans (union_bill hw _ _))

omit [DecidableEq V] in
theorem loss_le (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (ha : Based G W) (h : H ⊆ G) :
    Dloss H W w t ≤ Dloss G W w t := by
  apply neg_le_neg
  apply log_le_log (Profile.safe ha ht (fun i _ => hw i)).1
  apply Profile.monotone ht (fun i _ => (hw i).le)
  intro X _
  have hh : Legal G X → Legal H X := fun hl E he => hl E (h he)
  by_cases he : Legal G X
  · simp [okay,he,hh he]
  simpa [okay,he] using ok_nn H X

omit [DecidableEq V] in
theorem empty_law (W : Finset V) (w : V → ℝ) (t : ℝ) :
    survive (∅ : Graph V) W w t = 1 := by
  have hh : okay (∅ : Graph V) = fun _ => 1 := by funext X; simp [okay,Legal]
  simp [survive,hh,Profile.fixed]

theorem extra_sites (hb : Based H A) (ha : A ⊆ W) (w : V → ℝ) (t : ℝ) :
    survive H W w t = survive H A w t := by
  have he : Based (∅ : Graph V) (W \ A) := by simp [Based]
  have h := disjoint_law hb he disjoint_sdiff_self_right w t
  simpa only [union_empty,union_sdiff_of_subset ha,empty_law,mul_one] using h

theorem disjoint_loss (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (ha : Based H A)
    (hb : Based G B) (hd : Disjoint A B) :
    Dloss (H ∪ G) (A ∪ B) w t = Dloss H A w t + Dloss G B w t := by
  unfold Dloss
  rw [disjoint_law ha hb hd,log_mul (Profile.safe ha ht (fun i _ => hw i)).1.ne'
    (Profile.safe hb ht (fun i _ => hw i)).1.ne',neg_add]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
