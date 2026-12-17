import PinCount

/-!
# The same component count controls density, separated points and image counts
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {e : Fin n → Fin m}

theorem locked.sub (h : locked C Z a) (ha : A ⊆ C) : locked A Z a :=
  fun _ hb => h _ (hb.trans ha)

theorem Budget.both (h₁ : Budget A Z i) (h₂ : Budget B Z j)
    (hd : Disjoint (vertices A) (vertices B)) (ha : A ⊆ pairs n) :
    Budget (A ∪ B) Z (i+j) := by
  have he : (vertices (A ∪ B) \ Z).card = (vertices A \ Z).card +
      (vertices B \ Z).card := by
    rw [union_vertices,union_sdiff_distrib,
      card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset)]
  constructor
  · rw [he]
    exact Nat.add_le_add h₁.bound h₂.bound
  · intro a h
    have hA := h₁.density a (h.sub subset_union_left)
    have hB := h₂.density a (h.sub subset_union_right)
    rw [he,card_union_of_disjoint (no_common hd ha)]
    push_cast
    linarith
  · intro m Δ J R z e hj hD hr hf
    have hA := h₁.maps z e hj hD (fun f hp => (hr f hp).mono subset_union_left) hf
    have hB := h₂.maps z e hj hD (fun f hp => (hr f hp).mono subset_union_right) hf
    rw [union_vertices,card_union_of_disjoint hd,countCap_join]
    exact (trace_union z _ _ _).trans (Nat.mul_le_mul hA hB)
  intro D P hs hp hf
  have hA := h₁.gap (sub_sep hs subset_union_left) inter_subset_right (hf.sub subset_union_left)
  have hB := h₂.gap (sub_sep hs subset_union_right) inter_subset_right (hf.sub subset_union_right)
  have he' : P.card = (P ∩ vertices A).card + (P ∩ vertices B).card := by
    rw [union_vertices] at hp
    rw [←card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left,inter_eq_left.mpr hp]
  rw [he',mul_add,mul_add,union_vertices,card_union_of_disjoint hd]
  omega

theorem exists_count (hp : Parts C k) (hg : C ⊆ pairs n) (Z : Finset (Fin n)) :
    ∃ c, Budget C Z c := by
  induction hp with
  | @one C hc =>
    by_cases ht : Disjoint (vertices C) Z
    · exact ⟨1,outside hc hg ht⟩
    exact ⟨0,initial hc ht⟩
  | join _ _ hd ih ij =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hg
    obtain ⟨i,hi⟩ := ih ha
    obtain ⟨j,hj⟩ := ij hb
    exact ⟨_,hi.both hj hd ha⟩

def freeParts (C : Host n) (Z : Finset (Fin n)) : ℕ :=
  if h : ∃ c, Budget C Z c then h.choose else 0

theorem budget (hn : C.Nonempty) (hg : C ⊆ pairs n) (Z : Finset (Fin n)) :
    Budget C Z (freeParts C Z) := by
  unfold freeParts
  rw [dif_pos (exists_count (has_parts hn) hg Z)]
  exact (exists_count (has_parts hn) hg Z).choose_spec

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
