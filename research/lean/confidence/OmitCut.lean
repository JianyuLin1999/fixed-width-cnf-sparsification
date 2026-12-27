import OmitBalance
import OmitCross

/-!
# Charging the boundary of an arbitrary induced set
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

/-- Each external omission pays at most its mass, and at most
the price of the pairs it sends into A. -/
theorem cut_balance (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hj : 0 < (J.card:ℝ)) (ha : A ⊆ living W f J) :
    (∑ u ∈ A, w u * (1 - 2 * freq f J u) * (2 - deg H A w u)) ≤
      2 * ∑ u ∈ living W f J \ A, freq f J u * (w u * min 1 (deg H A w u)) := by
  have h := sum_le_sum (s:=J) fun i hi => cross_bill hw hr hc ho hi ha
  rw [←mul_sum,sum_sub_distrib,cover_mass_sum f hj,sum_add_distrib,←mul_sum,
    links_mean ho hj,sum_sdiff_freq f hj _ (fun u => w u * min 1 (deg H A w u))] at h
  have he : (∑ i ∈ J, mass w (A \ f i)) =
      (J.card:ℝ) * ∑ u ∈ A, freq f J u * w u := sum_sdiff_freq f hj _ w
  rw [he,←mul_sub,mul_left_comm 2,mul_left_comm 2,←mul_add] at h
  have hz := le_of_mul_le_mul_left h hj
  have hd : (∑ u ∈ A, w u * (1 - 2 * freq f J u) * (2 - deg H A w u)) =
      2 * mass w A - 4 * (∑ u ∈ A, freq f J u * w u) -
        ∑ u ∈ A, w u * (1 - 2 * freq f J u) * deg H A w u := by
    rw [mass,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [hd,hz]
end
end Flagship.Containers.Routing.Precision.Spectrum.Split
