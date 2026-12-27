import OmitBill
import OmitMean

/-!
# A mixed test on every induced set of varying vertices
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

theorem cover_mass_sum (f : I → Finset V) (hj : 0 < (J.card:ℝ))
    (A : Finset V) (w : V → ℝ) :
    (∑ i ∈ J, mass w (A ∩ f i)) =
      (J.card:ℝ) * (mass w A - ∑ u ∈ A, freq f J u * w u) := by
  have h (i : I) : mass w (A ∩ f i) = mass w A - mass w (A \ f i) := by
    have he : A \ (A ∩ f i) = A \ f i := by ext; simp
    unfold mass
    rw [←he,sum_sdiff_eq_sub inter_subset_left]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub]
  exact congrArg (fun x => (J.card:ℝ) * mass w A - x) (sum_sdiff_freq f hj A w)

/-- Averaging the mixed tests on A intersected with each pure cover.
An edge with endpoints u,v contributes on a fraction 1-f(u)-f(v)
of the labels. The right side charges omissions outside A. -/
theorem mixed_balance (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hj : 0 < (J.card:ℝ)) (ha : A ⊆ living W f J) :
    (∑ u ∈ A, w u * (1 - 2 * freq f J u) * (2 - deg H A w u)) ≤
      2 * ∑ u ∈ living W f J \ A, freq f J u * w u := by
  have h := sum_le_sum (s:=J) fun i hi =>
    mixed_bill hw hr hc ho hi (inter_subset_left.trans ha : A ∩ f i ⊆ _)
  rw [←mul_sum,sum_sub_distrib,cover_mass_sum f hj,links_mean ho hj] at h
  have he : (∑ i ∈ J, mass w (living W f J \ f i)) =
      (J.card:ℝ) * ∑ u ∈ living W f J, freq f J u * w u := sum_sdiff_freq f hj _ w
  rw [he,←mul_sub,←mul_assoc,mul_comm 2,mul_assoc] at h
  have hz := le_of_mul_le_mul_left h hj
  rw [sum_sdiff_eq_sub ha]
  have hd : (∑ u ∈ A, w u * (1 - 2 * freq f J u) * (2 - deg H A w u)) =
      2 * mass w A - 4 * (∑ u ∈ A, freq f J u * w u) -
        ∑ u ∈ A, w u * (1 - 2 * freq f J u) * deg H A w u := by
    rw [mass,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [hd,hz]

theorem full_balance (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hj : 0 < (J.card:ℝ)) :
    (∑ u ∈ living W f J, w u * (1 - 2 * freq f J u) *
      (2 - deg H (living W f J) w u)) ≤ 0 := by
  simpa using
    mixed_balance hw hr hc ho hj (Subset.refl (living W f J))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
