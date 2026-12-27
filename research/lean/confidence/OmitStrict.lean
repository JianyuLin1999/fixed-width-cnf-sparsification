import OmitExpand

/-!
# Strict expansion in every focused obstruction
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

theorem Failure.expand (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (ha : A ⊆ living W f J) (hn : A.Nonempty) :
    mass w A < links H w A A +
      ∑ u ∈ living W f J \ A, w u * min 1 (deg H A w u) := by
  have h := keep_balance hw hr hc ho a.labels ha
  have ht : 2 * (∑ u ∈ A, freq f J u * w u) < mass w A := by
    rw [mass,mul_sum]
    refine sum_lt_sum_of_nonempty hn fun u hu => ?_
    linarith only [mul_pos (a.freq_small (ha hu)) (hw u)]
  have he : 2 * (∑ u ∈ living W f J \ A, freq f J u * (w u * min 1 (deg H A w u))) ≤
      ∑ u ∈ living W f J \ A, w u * min 1 (deg H A w u) := by
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    have hd : 0 ≤ deg H A w u := sum_nonneg fun v _ => (hw v).le
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (hw u).le (le_min zero_le_one hd))
      (le_of_lt (sub_pos.mp (a.freq_small (mem_sdiff.mp hu).1)))
  linarith only [h,he,ht]

theorem Failure.half_mass (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (ha : A ⊆ living W f J)
    (hn : ∀ u ∈ A, ∀ v ∈ A, ({u,v} : Finset V) ∉ H) :
    mass w A < mass w (living W f J \ A) := by
  rcases A.eq_empty_or_nonempty with he|he
  · obtain ⟨v,hv,_⟩ := a.above_quarter
    rw [he,sdiff_empty,mass,sum_empty]
    exact sum_pos (fun u _ => hw u) ⟨v,hv⟩
  have h := a.expand hw hr hc ho ha he
  rw [links_vanish w hn,zero_add] at h
  exact h.trans_le (sum_le_sum fun u _ => mul_le_of_le_one_right (hw u).le (min_le_left _ _))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
