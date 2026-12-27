import OmitTransfer

/-!
# A high degree pays for the low degrees across an edge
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

theorem Failure.cut_witness (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (ha : A ⊆ living W f J)
    (hd : ∀ u ∈ A, deg H (living W f J) w u ≤ 2)
    (hl : ∃ u ∈ A, deg H (living W f J) w u < 2) :
    ∃ v ∈ living W f J \ A,
      deg H A (omissionDeficit w f J) v < 2 * freq f J v * min 1 (deg H A w v) := by
  obtain ⟨u,hu,hs⟩ := hl
  by_contra! he
  have h := cut_transfer hw hr hc ho a.labels ha
  refine (lt_irrefl (0:ℝ)) (lt_of_lt_of_le ?_ (h.trans (sum_nonpos ?_)))
  · refine sum_pos' (fun v hv => mul_nonneg (mul_pos (hw _) (a.freq_small (ha hv))).le
      (sub_nonneg.mpr (hd v hv))) ?_
    exact ⟨u,hu,mul_pos (mul_pos (hw u) (a.freq_small (ha hu))) (sub_pos.mpr hs)⟩
  exact fun v hv => mul_nonpos_of_nonneg_of_nonpos (hw v).le (sub_nonpos.mpr (he v hv))

theorem edge_witness (hw : ∀ v, 0 < w v)
    (he : deg H A (omissionDeficit w f J) v₀ < 2 * freq f J v₀ * min 1 (deg H A w v₀)) :
    ∃ u ∈ A, ({v₀,u} : Finset V) ∈ H ∧ 1/2 < freq f J v₀ + freq f J u := by
  by_contra! hh
  apply he.not_ge
  have hn : 0 ≤ 2 * freq f J v₀ := by unfold freq; positivity
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hn).trans ?_
  unfold deg
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hu,ha⟩ := adj_mem.mp hu
  unfold omissionDeficit
  linarith only [mul_le_mul_of_nonneg_right (hh u hu ha) (hw u).le]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
