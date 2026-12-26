import DelayGrid

/-!
# Conditioning on any specified set of selected clones
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

open Half (quote)

variable [Fintype V] {Z : Finset (V × Fin m)}

theorem quote_score (hm : 0 < m) (H : Graph V) (q s : ℝ)
    {D : Finset (V × Fin m)} (hd : D ⊆ Z) :
    score Z (induced (blow H m) Z) (fun _ => q) s D =
      score univ H (quote q Z) s (downstairs D) := by
  unfold score
  rw [←row_law]
  have hz : Spectrum.cut Z univ = Z := by ext; simp [Spectrum.cut]
  rw [hz]
  refine congrArg (fun z : ℝ => z^96) (Profile.same ?_ _ _)
  intro X hx
  have he : Legal (induced (blow H m) Z) (D ∪ X) ↔ Legal (blow H m) (D ∪ X) := by
    constructor
    · exact fun h E he hs => h E (mem_filter.mpr ⟨he,hs.trans (union_subset hd hx)⟩) hs
    exact fun h E he => h E (mem_filter.mp he).1
  have hdown : downstairs (D ∪ X) = downstairs D ∪ downstairs X := by
    unfold downstairs
    rw [image_union]
  simp only [okay,he,blow_legal _ hm,hdown]

theorem quote_drift (hm : 0 < m) (H : Graph V) (Z : Finset (V × Fin m)) (q s : ℝ) :
    drift Z (induced (blow H m) Z) (fun _ => q) s =
      drift univ H (quote q Z) s := by
  rw [drift,drift,←sum_fiberwise Z Prod.fst]
  refine sum_congr rfl fun i _ => ?_
  rw [←row_mass Z q i,sum_mul]
  have hc : Spectrum.cut Z {i} = Z.filter (fun z => z.1 = i) := by
    simp [Spectrum.cut]
  rw [hc]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  rw [quote_score hm H q s (empty_subset Z),quote_score hm H q s (singleton_subset_iff.mpr hz)]
  simp [downstairs,he]

theorem grid_drift (hw : ∀ v, 0 ≤ w v) (hr : ranked H univ r)
    (ht : Costly H w T) (hq : 0 < q) (hs : Erasure.scale r ≤ s) :
    exp (-(s*q))^r*T*score univ H (grid w q) s ∅ ≤ drift univ H (grid w q) s := by
  obtain ⟨m,hm,Z,he⟩ := realize_grid w q
  have hr' : ranked (blow H m) (univ ×ˢ univ) r := fun _ h => within h hr
  have hc : Heavy q T (induced (blow H m) Z) := by
    intro J hj
    obtain ⟨G,hg,hg',_⟩ := Half.attained hr.base w
    have hl := Half.mono hr.base hw (u:=quote q Z)
      (fun v => by rw [he]; exact (grid_bounds hw hq v).1)
    have h₁ := ht G (to_hits hg)
    rw [hg'] at h₁
    exact (h₁.trans hl).trans (Half.projected hm hr.base hq.le hj)
  have hv := ordinary_drift (Half.rank_inside hr' Z) hc hq hs
  rw [quote_drift hm,quote_score hm H q s (empty_subset Z),he] at hv
  simpa only [downstairs,image_empty] using hv

end
end Flagship.Containers.Routing.Delay
