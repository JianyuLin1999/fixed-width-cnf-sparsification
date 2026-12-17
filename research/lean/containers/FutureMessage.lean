import FutureCharge

/-!
# A message consisting of the new sample, a short ending and a subset of a canonical edge
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

def reports (H : Graph V) (W Y : Finset V) (m : ℕ) :=
  (endings H W Y m).sigma fun T => (found H (Y ∪ T)).powerset

theorem message (ht : 0 ≤ t) (hj : 4 ≤ j) (hq : 0 ≤ q) (ha : 512*q ≤ a)
    (hk : 2 ≤ k) (hm : k-s = drops k j) (hr : ranked H W k)
    (he : X ∈ inputs H W) (hf : F ∈ remain H (rare H W X t (cutoff j) s) X) :
    ∃ Y ∈ inputs H W, ∃ T, (⟨T,F⟩ : (_ : Finset V) × Finset V) ∈ reports H W Y (k-s) ∧
      Y \ F = X ∧ mass H W a t j X * q^F.card ≤
        mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s)) := by
  obtain ⟨hw,hx⟩ := mem_filter.mp he
  have h := (mem_filter.mp hf).1
  obtain ⟨hW,hk'⟩ := active_size hr h
  have hc : 0 < cutoff j := by unfold cutoff; positivity
  have hh := large ht hc hr hx hf
  obtain ⟨hm',hn,hn'⟩ := split_size hj hk hm hh hk'
  obtain ⟨U,hu⟩ : (powersetCard (F.card - (k-s)) F).Nonempty := powersetCard_nonempty.mpr (show F.card - (k-s) ≤ F.card from Nat.sub_le _ _)
  obtain ⟨hu₁,hu₂⟩ := mem_powersetCard.mp hu
  have hv := survives hr hf (card_pos.mp (by omega)) hu₁ (by omega)
  have hy : Legal H (X ∪ U) := by
    by_contra h'
    rw [Z_zero h'] at hv
    exact (mul_pos (pow_pos hc _) (Z_pos ht hx _)).not_ge hv
  have he' : X ∪ U ∪ (F \ U) = X ∪ F := by rw [union_assoc,union_sdiff_of_subset hu₁]
  refine ⟨X ∪ U,mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hw)
    (hu₁.trans hW)),hy⟩,F \ U,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sdiff_subset.trans hW,?_⟩,?_⟩,?_⟩,?_,pay_move ht hj hq ha
        (disjoint_of_subset_right hu₁ (apart h)) (by omega) (by omega) hv⟩
  · rw [card_sdiff_of_subset hu₁]; omega
  · rw [he'];exact hazard Subset.rfl h
  · rw [he'];exact mem_powerset.mpr (finds hx h)
  · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (apart h),
      sdiff_eq_empty_iff_subset.mpr hu₁,union_empty]

end Sprinkle

end
end Flagship.Containers.Routing
