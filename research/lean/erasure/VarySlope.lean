import VaryForm

/-!
# A one-site slope decreases under the stationary equation
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem Chosen.gap (ht : Chosen W P p K f) (hx : X ∈ K) (hy : Y ∈ K) :
    log (f X) - log (f Y) = drift W p f X - drift W p f Y := by
  have hh := restricted_pos ht.ideal ht.prob.pos ht.prob.small (drift W p f)
  rw [ht.form (ht.ideal.ground hx),ht.form (ht.ideal.ground hy),unitize,unitize,
    log_div (restricted_iff.mpr hx).ne' hh.ne',log_div (restricted_iff.mpr hy).ne' hh.ne']
  simp [restricted,hx,hy]

theorem Chosen.slope (ht : Chosen W P p K f) (hi : i ∈ W)
    (hu : ∀ Y ⊆ W, insert i Y ∈ K → log (f (insert i Y)) - log (f Y) ≤ c)
    (hx : X ⊆ W) : f (insert i X) ≤ exp c * f X := by
  by_cases hy : insert i X ∈ K
  · have hv := ht.positive (ht.ideal.lower (subset_insert _ _) hy)
    have hh := exp_le_exp.mpr (sub_le_iff_le_add.mp (hu _ hx hy))
    rwa [exp_add,exp_log hv,exp_log (ht.positive hy)] at hh
  have hl : f (insert i X) ≤ 0 := le_of_not_gt fun h =>
    hy (ht.inside _ (insert_subset_iff.mpr ⟨hi,hx⟩) h)
  exact hl.trans (mul_nonneg (exp_pos _).le (ht.prob.nn _ hx))

theorem Chosen.proj_slope (ht : Chosen W P p K f) (hi : i ∈ W)
    (hu : ∀ Y ⊆ W, insert i Y ∈ K → log (f (insert i Y)) - log (f Y) ≤ c)
    (hx : insert i X ∈ K) :
    log (proj W p eighth f (insert i X)) ≤ c + log (proj W p eighth f X) := by
  have hz := ht.ideal.lower (subset_insert _ _) hx
  rw [←exp_le_exp,exp_add,exp_log (ht.full hx),exp_log (ht.full hz)]
  have hl := mul_rate ht.prob.pos e_lt
  unfold proj margin
  rw [←avg_scale]
  refine avg_le (rem_pos hl ht.prob.small).le (rem_lt hl ht.prob.small).le ?_
  intro Y hy
  rw [insert_union]
  exact ht.slope hi hu (union_subset (ht.ideal.ground hz) hy)

theorem Chosen.drift_slope (ht : Chosen W P p K f) (hi : i ∈ W) (hn : i ∉ X)
    (hu : ∀ Y ⊆ W, insert i Y ∈ K → log (f (insert i Y)) - log (f Y) ≤ c)
    (hx : insert i X ∈ K) :
    log (f (insert i X)) - log (f X) ≤ c/4 := by
  let l := fun Y => log (proj W p eighth f Y)
  have he : avg X eighth (fun Y => l (insert i Y)) ≤ avg X eighth (fun Y => c+l Y) :=
    avg_le e_pos.le e_lt.le fun _ hy => ht.proj_slope hi hu
      (ht.ideal.lower (insert_subset_insert i hy) hx)
  rw [avg_plus,avg_const] at he
  rw [ht.gap hx (ht.ideal.lower (subset_insert _ _) hx)]
  change 2*avg (insert i X) eighth l - 2*avg X eighth l ≤ _
  rw [avg_insert hn]
  unfold eighth at *
  linarith

end
end Flagship.Containers.Routing.Erasure
