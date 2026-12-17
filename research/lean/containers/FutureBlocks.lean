import RareLoss

/-!
# Charging singleton completions by the log of the future survival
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

def endings (H : Graph V) (W Y : Finset V) (m : ℕ) : Graph V :=
  (powersetCard m W).filter fun T => ¬Legal H (Y ∪ T)

theorem blocked_cost (ht : 0 < t) (hy : Legal H Y) (W : Finset V) :
    (blocked H W Y).card * t ≤ D H W t Y := by
  have hm : Z H W t Y ≤ law W t (absent (blocked H W Y)) := by
    apply law_mono ht.le
    intro S _
    by_cases hh : Legal H (Y ∪ S)
    · have hd : Disjoint (blocked H W Y) S := by
        refine disjoint_left.mpr fun v hv hu => ?_
        exact (mem_filter.mp hv).2 (hh.mono (insert_subset (mem_union_right _ hu)
          subset_union_left))
      simp [okay,absent,hh,hd]
    · simp only [okay,if_neg hh,absent]
      split <;> norm_num
  rw [absent_law (show blocked H W Y ⊆ W from filter_subset _ _)] at hm
  have hh := Real.log_le_log (Z_pos ht.le hy W) hm
  rw [Real.log_exp] at hh
  unfold D
  linarith

theorem singleton_end (H : Graph V) (W Y : Finset V) :
    endings H W Y 1 = (blocked H W Y).image fun v => {v} := by
  ext S
  simp only [endings,mem_filter,mem_powersetCard,mem_image,blocked]
  constructor
  · rintro ⟨⟨hw,hs⟩,hh⟩
    obtain ⟨v,rfl⟩ := card_eq_one.mp hs
    exact ⟨v,⟨singleton_subset_iff.mp hw,by simpa using hh⟩,rfl⟩
  · rintro ⟨v,⟨hv,hh⟩,rfl⟩
    exact ⟨⟨singleton_subset_iff.mpr hv,card_singleton _⟩,by simpa using hh⟩

theorem rank_one (ht : 0 < t) (hr : ranked H W 1) (hq : 0 ≤ q) :
    bill q H ≤ (q/t) * D H W t ∅ := by
  have hs : H ⊆ endings H W ∅ 1 := by
    intro F hf
    obtain ⟨hn,hw,hk⟩ := hr _ hf
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hw,le_antisymm hk (card_pos.mpr hn)⟩,?_⟩
    exact fun hh => hh F hf subset_union_right
  have hh : H.card ≤ (blocked H W ∅).card := by
    rw [singleton_end] at hs
    exact (card_le_card hs).trans card_image_le
  have he : bill q H = H.card * q := by
    rw [bill_sum]
    refine (sum_congr rfl (g := fun _ => q) (fun E he => ?_)).trans
      (by rw [sum_const,nsmul_eq_mul])
    rw [le_antisymm (hr E he).2.2 (card_pos.mpr (hr E he).1),pow_one]
  rw [he]
  calc
    _ ≤ (blocked H W ∅).card * q := by gcongr
    _ = (q/t)*((blocked H W ∅).card * t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (blocked_cost ht hr.base.empty_ok W) (by positivity)

end Sprinkle

end
end Flagship.Containers.Routing
