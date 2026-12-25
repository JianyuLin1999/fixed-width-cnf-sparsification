import JumpDerivative
import JumpExposure

/-!
# An upper bound for shared purchases
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def charge (w : V → ℝ) (A : I → Finset V) (i : I) (S : Finset I) :=
  mass w (A i \ S.biUnion A)

theorem mix_charge {A : I → Finset V} (hw : ∀ v, 0 < w v)
    (ha : 0 < a) (hu : ∀ j ∈ L, a ≤ u j) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : ∀ v ∈ A i₀, ∃ j ∈ L, v ∈ A j) :
    mix L u (charge w A i₀) t ≤ mass w (A i₀) * (shield a t * area L u t) := by
  have he (S : Finset I) : charge w A i₀ S =
      ∑ v ∈ A i₀, if v ∈ S.biUnion A then 0 else w v := by
    unfold charge mass
    rw [show A i₀ \ S.biUnion A = (A i₀).filter (fun v => v ∉ S.biUnion A) by
      ext; simp,sum_filter]
    simp only [ite_not]
  unfold mix mass
  simp only [he,mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨j,hj,hv'⟩ := hk v hv
  refine le_trans ?_ (absent_le ha hu hj ht (hw v).le)
  refine mix_mono (fun i hi => ha.le.trans (hu _ hi)) ht
    (f:=fun S => if v ∈ S.biUnion A then 0 else w v) ?_
  intro S _
  by_cases hm : j ∈ S
  · simp [hm,mem_biUnion.mpr ⟨j,hm,hv'⟩]
  simp only [if_neg hm]
  split
  · exact (hw v).le
  exact le_rfl

theorem speed_floor {A : I → Finset V} (hw : ∀ v, 0 < w v)
    (ha : 0 < a) (hu : ∀ i ∈ L, a ≤ u i) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : ∀ i ∈ L, ∀ v ∈ A i, ∃ j ∈ L.erase i, v ∈ A j)
    (hc : ∀ i ∈ L, ∀ S ⊆ L.erase i, f S ≤ charge w A i S + u i*f (insert i S)) :
    -(∑ i ∈ L, mass w (A i) * (shield a t * area (L.erase i) u t)) ≤ speed L u f t := by
  rw [←sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  have hm := mix_charge hw ha (L:=L.erase i) (u:=u)
    (fun j hj => hu j (mem_of_mem_erase hj)) ht (hk _ hi)
  refine (neg_le_neg hm).trans ?_
  unfold mix
  rw [←sum_neg_distrib]
  refine sum_le_sum fun S hS => ?_
  rw [←mul_neg]
  refine mul_le_mul_of_nonneg_left (by linarith [hc _ hi S (mem_powerset.mp hS)]) ?_
  exact mul_nonneg (prod_nonneg fun j hj =>
    mul_nonneg ht.1 (ha.le.trans (hu j (mem_of_mem_erase (mem_powerset.mp hS hj)))))
    (prod_nonneg fun _ _ => sub_nonneg.mpr ht.2)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
