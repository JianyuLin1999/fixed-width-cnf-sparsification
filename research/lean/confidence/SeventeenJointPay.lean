import SeventeenMarkCost
import SeventeenRows

/-!
# Charging a family of four-element traces subject to eligibility
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

variable {K G₀ L₀ M₁ : Finset (Finset I)}

/-- Count only the units that meet the extra eligibility condition g. -/
theorem joint_pay (g : V → Finset I → Prop)
    (hQ : Q.card = 8) (hl : ∀ A ∈ K, A ⊆ Q ∧ A.card = 4)
    (hu : ∀ A ∈ K, ∀ i ∈ Q \ A, 1 ≤ mass w ((living W f Q).filter fun v =>
      Disjoint A (omissions f Q v) ∧ g v A ∧ i ∈ omissions f Q v)) :
    K.card * (4:ℝ) ≤ ∑ v ∈ living W f Q, w v *
      ((((K.filter fun A => Disjoint A (omissions f Q v) ∧ g v A).card *
        (omissions f Q v).card : ℕ)) : ℝ) := by
  let R := omissions f Q
  calc
    _ = ∑ _A ∈ K, (4 : ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ A ∈ K, ∑ i ∈ Q \ A, mass w ((living W f Q).filter fun v =>
        Disjoint A (R v) ∧ g v A ∧ i ∈ R v) := by
      refine sum_le_sum fun A ha => ?_
      have hx := sum_le_sum (hu A ha)
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (hl A ha).1,hQ,(hl A ha).2] at hx
      simpa [R] using hx
    _ = _ := by
      simp only [mass,sum_filter]
      simp_rw [show ∀ A : Finset I,
          (∑ i ∈ Q \ A, ∑ v ∈ living W f Q,
            if Disjoint A (R v) ∧ g v A ∧ i ∈ R v then w v else 0) =
          ∑ v ∈ living W f Q, ∑ i ∈ Q \ A,
            if Disjoint A (R v) ∧ g v A ∧ i ∈ R v then w v else 0
          from fun _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have hs : R v ⊆ Q := filter_subset _ _
      have eq (A : Finset I) :
          (∑ i ∈ Q \ A, if Disjoint A (R v) ∧ g v A ∧ i ∈ R v then w v else 0) =
          if Disjoint A (R v) ∧ g v A then (R v).card * w v else 0 := by
        rw [show (∑ i ∈ Q \ A, if Disjoint A (R v) ∧ g v A ∧ i ∈ R v then w v else 0) =
            ∑ i ∈ Q \ A, if (Disjoint A (R v) ∧ g v A) ∧ i ∈ R v then w v else 0 by
              simp only [and_assoc]]
        by_cases hh : Disjoint A (R v) ∧ g v A
        · have hf : (Q \ A).filter (fun i => i ∈ R v) = R v := by
            ext i
            exact mem_filter.trans (and_iff_right_of_imp fun hi =>
              mem_sdiff.mpr ⟨hs hi,fun h => disjoint_left.mp hh.1 h hi⟩)
          simp only [hh,true_and,if_true,←sum_filter,hf,sum_const,nsmul_eq_mul]
        simp [hh]
      rw [sum_congr rfl (fun A _ => eq A),←sum_filter,sum_const,nsmul_eq_mul]
      simp only [R,Nat.cast_mul]
      ring

theorem Family.row_pay (a : Family W w f T) (hp : RowAt f Q P) (hi : i ∈ Q \ P) :
    1 ≤ mass w ((living W f Q).filter fun v =>
      Disjoint P (omissions f Q v) ∧ i ∈ omissions f Q v) := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hh := a.charge hp hi hn
  rw [←pool_charge hi] at hh
  refine hh.trans (a.mono ?_)
  intro v hv
  obtain ⟨hv,hx⟩ := mem_sdiff.mp hv
  obtain ⟨hr,hd⟩ := hp.neighbor hv
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hr⟩,
    hd,mem_omissions.mpr ⟨hi,hx⟩⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
