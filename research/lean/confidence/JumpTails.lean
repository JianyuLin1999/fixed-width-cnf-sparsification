import SpectrumSaving
import JumpOffers
import JumpOverlap
import JumpProducts

/-!
# Simultaneous discounts for almost disjoint unit tails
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
def discountRate (w : V → ℝ) (A : I → Finset V) (L : Finset I) :=
  ∏ i ∈ L, (1 - saving w (A i))

structure Light (w : V → ℝ) (L : Finset I) (A : I → Finset V) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : (L.card:ℝ)^2 * ε ≤ 1/1000
  large : ∀ i ∈ L, 1-ε < mass w (A i)
  thin : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → mass w (A i ∩ A j) < ε

variable {A : I → Finset V}

omit [DecidableEq I] in
theorem Light.restrict (h : Light w L A ε) (hs : R ⊆ L) : Light w R A ε := by
  have hc : (R.card:ℝ) ≤ L.card := by exact_mod_cast card_le_card hs
  exact ⟨h.pos,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    h.pos.le).trans h.small,fun i hi => h.large i (hs hi),
    fun i hi j hj => h.thin i (hs hi) j (hs hj)⟩

omit [DecidableEq I] [DecidableEq V] in
theorem tiny (hε : 0 ≤ ε) (hs : (n:ℝ)^2 * ε ≤ 1/1000) :
    (n:ℝ) * ε ≤ 1/1000 := by
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) n
  exact (mul_le_mul_of_nonneg_right hn hε).trans hs

theorem active_offer (hw : ∀ v, 0 < w v) (h : Light w L A ε)
    (hu : ∀ i ∈ L, mass w (A i) ≤ 1) :
    Offer w (allHit L A) (∏ i ∈ L, mass w (A i)) := by
  have hh (i) (hi : i ∈ L) := mass_mono hw
    (show own L A i ⊆ A i from sdiff_subset)
  have he : (∑ i ∈ L, (1-mass w (own L A i))) ≤ 1/2 := by
    have hs (i) (hi : i ∈ L) : 1-mass w (own L A i) ≤ ε + L.card*ε := by
      have hp := private_lower hw hi (fun i hi j hj hn => (h.thin i hi j hj hn).le) h.pos.le
      linarith only [hp,h.large i hi]
    have h' := sum_le_sum hs
    rw [sum_const,nsmul_eq_mul] at h'
    linarith only [h',tiny h.pos.le h.small,h.small]
  exact (product_offer hw L A).restrict (fun _ h => h)
    (product_half (fun _ _ => mass_nn hw _) (fun i hi => (hh i hi).trans (hu i hi))
      hh he (counted_twice hw (L.biUnion A) L A) (mass_nn hw _))

theorem Light.discount (hw : ∀ v, 0 < w v) (h : Light w L A ε) :
    Offer w (allHit L A) (discountRate w A L) := by
  let S := L.filter fun i => mass w (A i) ≤ 1
  have hs : S ⊆ L := filter_subset _ _
  have hp := active_offer hw (h.restrict hs) (fun i hi => (mem_filter.mp hi).2)
  refine hp.restrict (fun E he i hi => he i (hs hi)) (le_of_eq ?_)
  unfold S discountRate
  rw [prod_filter]
  refine prod_congr rfl fun i _ => ?_
  unfold saving
  split
  · rename_i h
    rw [max_eq_right (sub_nonneg.mpr h),sub_sub_cancel]
  rename_i h
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),sub_zero]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
