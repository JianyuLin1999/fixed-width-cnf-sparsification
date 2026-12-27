import OmitExpand
import OmitAnchor

/-!
# Exactness of the averaged test on the varying graph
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

/-- If all vertices vary among equal-price candidate covers, averaging the
tests that leave all of A unbought still detects every cheaper price. -/
theorem keep_iff (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (ho : ∀ i, Pure H W w T (f i)) (hj : 0 < (J.card:ℝ))
    (hl : living W f J = W) :
    Costly H w T ↔ ∀ A ⊆ W,
      2 * (mass w A - ∑ u ∈ A, freq f J u * w u) ≤ links H w A A +
        2 * ∑ u ∈ W \ A, freq f J u * (w u * min 1 (deg H A w u)) := by
  constructor
  · intro hc A ha
    simpa only [hl] using keep_balance hw hr hc ho hj (show A ⊆ living W f J by rwa [hl])
  intro h
  have hg : (∑ u ∈ W, freq f J u * w u) = mass w W - T := by
    have he (i : I) : mass w (W ∩ f i) = T := by
      rw [inter_eq_right.mpr (ho i).1]
      exact (ho i).2.1
    have hh := cover_mass_sum f hj W w
    simp_rw [he,sum_const,nsmul_eq_mul] at hh
    linarith only [mul_left_cancel₀ hj.ne' hh]
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < J.card by exact_mod_cast hj)
  have ht : mass w (f i) = T := (ho i).2.1
  rw [←ht,anchor_links_iff hw hr hf (ho i).1]
  intro A ha
  have he : (∑ u ∈ W \ A, freq f J u * (w u * min 1 (deg H A w u))) ≤
      ∑ u ∈ W \ A, freq f J u * w u := by
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hw u).le (min_le_left _ _)) ?_
    unfold freq
    positivity
  rw [sum_sdiff_eq_sub (f:=fun u => freq f J u * w u) ha,hg] at he
  have hs : mass w (W \ f i) + mass w (f i) = mass w W := sum_sdiff (ho i).1
  linarith only [hs,ht,he,h A ha]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
