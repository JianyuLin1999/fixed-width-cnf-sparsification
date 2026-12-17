import MarkedCipher
import ExpandTerminal

/-!
# Queries on unrestricted auxiliary downsets
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- In particular, the charge for the signature fits in the complement of its container. -/
def Routes (K H : Graph V) (W : Finset V) (q δ D : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, I ⊆ W → Legal K I →
    f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧
    D * (f I).card + (g (f I)).card ≤ (W.card:ℝ) ∧
    Costs q δ (induced H (g (f I))) (g (f I))

def after (K : Graph V) (W X : Finset V) : Finset V :=
  W \ (X ∪ blocked K W X)

theorem apart (K : Graph V) (W : Finset V) (hx : Legal K X) :
    Disjoint X (blocked K W X) := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  exact (mem_filter.mp hv').2 (by rwa [insert_eq_of_mem hv])

theorem freed (hD : 0 ≤ D) (hw : X ⊆ W) (hx : Legal K X)
    (h : D*X.card < (blocked K W X).card) :
    after K W X ⊂ W ∧ D*X.card + X.card + (after K W X).card < W.card := by
  have hs : X ∪ blocked K W X ⊆ W := union_subset hw (filter_subset _ _)
  have ht : (after K W X).card + (X.card + (blocked K W X).card) = W.card := by
    rw [after,card_sdiff_of_subset hs, ←card_union_of_disjoint (apart K W hx)]
    exact Nat.sub_add_cancel (card_le_card hs)
  have hp : 0 < (blocked K W X).card := by
    exact_mod_cast (lt_of_le_of_lt (show 0 ≤ D*X.card by positivity) h)
  refine ⟨⟨sdiff_subset,fun hs' => by have := card_le_card hs';omega⟩,?_⟩
  have ht' : ((after K W X).card:ℝ) + (X.card+(blocked K W X).card : ℝ) = W.card :=
    by exact_mod_cast ht
  linarith

theorem reject_smaller (hw : X ⊆ W) (hx : Legal K X) :
    inputs (insert X K) W ⊂ inputs K W := by
  have hs : inputs (insert X K) W ⊆ inputs K W := by
    intro Y hy
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,fun E he => hl E (mem_insert_of_mem he)⟩
  refine (ssubset_iff_of_subset hs).mpr ⟨X,mem_filter.mpr ⟨mem_powerset.mpr hw,hx⟩,?_⟩
  intro h'
  exact (mem_filter.mp h').2 X (mem_insert_self ..) Subset.rfl

theorem yes_legal (hi : I ⊆ W) (hl : Legal K I) (hx : X ⊆ I) :
    I \ X ⊆ after K W X ∧ Legal (residual K X (after K W X)) (I \ X) := by
  have h : I \ X ⊆ after K W X := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨hi hv,fun h' => ?_⟩
    exact (mem_filter.mp ((mem_union.mp h').resolve_left hv')).2 (hl.mono (insert_subset hv hx))
  exact ⟨h,(residual_legal h).mpr (by rwa [union_sdiff_of_subset hx])⟩

theorem nested (h : U ⊆ W) (H : Graph V) (X : Finset V) :
    residual H X U = induced (residual H X W) U := by
  ext E
  simp only [residual,induced,mem_image,mem_filter]
  constructor
  · rintro ⟨T,⟨ht,hu⟩,rfl⟩
    exact ⟨⟨_,⟨ht,hu.trans (union_subset_union_right h)⟩,rfl⟩,cut.mpr hu⟩
  · rintro ⟨⟨T,⟨ht,_⟩,rfl⟩,hu⟩
    exact ⟨_,⟨ht,cut.mp hu⟩,rfl⟩

theorem lift_cost (hq : 0 ≤ q) (hd : 0 ≤ δ) (hu : U ⊆ W)
    (h : Costs q δ (induced (residual H X W) U) U) :
    Costs q δ (induced H (X ∪ U)) (X ∪ U) := by
  rw [←nested hu] at h
  obtain ⟨G,hg,hc⟩ := h
  exact ⟨G,lift_cover hg,hc.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card subset_union_right)) (by positivity))⟩

end
end Flagship.Containers.Routing.Expansion
