import ReachRare
import FutureInduct

/-!
# The suffix of a switch always lies in a single original edge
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


namespace Reach


def tightEnds (H : Graph V) (W Y : Finset V) (m : ℕ) : Graph V :=
  (endings H W Y m).filter fun T => ∃ E ∈ H, T ⊆ E

def reports (H : Graph V) (W Y : Finset V) (m : ℕ) :=
  (tightEnds H W Y m).sigma fun T => (found H (Y ∪ T)).powerset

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
    (hu₁.trans hW)),hy⟩,F \ U,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sdiff_subset.trans hW,?_⟩,?_⟩,?_⟩,?_⟩,?_,pay_move ht hj hq ha
        (disjoint_of_subset_right hu₁ (apart h)) (by omega) (by omega) hv⟩
  · rw [card_sdiff_of_subset hu₁]; omega
  · rw [he'];exact hazard Subset.rfl h
  · obtain ⟨E,hE,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨E,hE,sdiff_subset.trans sdiff_subset⟩
  · rw [he'];exact mem_powerset.mpr (finds hx h)
  · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (apart h),
      sdiff_eq_empty_iff_subset.mpr hu₁,union_empty]

theorem send_all (ht : 0 ≤ t) (hj : 4 ≤ j) (hq : 0 ≤ q) (ha : 512*q ≤ a)
    (hk : 2 ≤ k) (hm : k-s = drops k j) (hr : ranked H W k) :
    ∑ X ∈ inputs H W, mass H W a t j X * bill q (remain H (rare H W X t (cutoff j) s) X) ≤
    ∑ Y ∈ inputs H W, ∑ _ ∈ reports H W Y (k-s),
      mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s)) := by
  simp only [bill_sum,mul_sum]
  rw [sum_sigma',sum_sigma']
  apply pay_by_decoding _ _ _ _ (fun z => ⟨z.1 \ z.2.2,z.2.2⟩)
  · exact fun z _ => mul_nonneg (mass_nn (le_trans (by positivity) ha) ht _ _ _ _) (by positivity)
  intro z hz
  obtain ⟨X,F⟩ := z
  obtain ⟨hh,hf⟩ := mem_sigma.mp hz
  obtain ⟨Y,hy,T,hu,he,hc⟩ := message ht hj hq ha hk hm hr hh hf
  refine ⟨⟨Y,T,F⟩,mem_sigma.mpr ⟨hy,hu⟩,?_,hc⟩
  change (⟨Y \ F,F⟩ : (_ : Finset V) × Finset V) = ⟨X,F⟩
  rw [he]

theorem reports_size (hr : ranked H W k) (Y : Finset V) (m : ℕ) :
    (reports H W Y m).card ≤ (tightEnds H W Y m).card * 2^k := by
  rw [reports,card_sigma]
  calc
    _ ≤ ∑ _ ∈ tightEnds H W Y m, 2^k := by
      refine sum_le_sum fun T _ => ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (found_size (fun E he => (hr E he).2.2) _)
    _ = _ := by rw [sum_const,smul_eq_mul]

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
