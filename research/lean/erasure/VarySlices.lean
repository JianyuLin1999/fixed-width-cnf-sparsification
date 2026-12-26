import VaryIdeal

/-!
# Deleting a principal upset and taking its section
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

def without (K : Graph V) (S : Finset V) := K.filter (fun X => ¬ S ⊆ X)

def afterSet (K : Graph V) (S : Finset V) := K.filter (fun X => S ∪ X ∈ K)

theorem after_mem (hk : IdealOn W K) : X ∈ afterSet K S ↔ S ∪ X ∈ K := by
  rw [afterSet,mem_filter]
  exact ⟨And.right,fun hx => ⟨hk.lower subset_union_right hx,hx⟩⟩

theorem IdealOn.after (hk : IdealOn W K) (hs : S ∈ K) : IdealOn W (afterSet K S) := by
  refine ⟨(after_mem hk).mpr (by simpa using hs),fun _ hx => hk.ground (mem_filter.mp hx).1,?_⟩
  intro X Y hy hx
  exact (after_mem hk).mpr (hk.lower (union_subset_union Subset.rfl hy) ((after_mem hk).mp hx))

theorem IdealOn.without_top (hk : IdealOn W K) (hs : S.Nonempty) :
    IdealOn W (without K S) := by
  refine ⟨mem_filter.mpr ⟨hk.empty,fun h => hs.ne_empty (subset_empty.mp h)⟩,
    fun _ hx => hk.ground (mem_filter.mp hx).1,?_⟩
  intro X Y hy hx
  exact mem_filter.mpr ⟨hk.lower hy (mem_filter.mp hx).1,fun h =>
    (mem_filter.mp hx).2 (h.trans hy)⟩

theorem mass_without (hk : IdealOn W K) (hs : S ⊆ W) (hp : p < 1) :
    mass W p (without K S) = mass W p K - p^S.card * mass W p (afterSet K S) := by
  have he : ∀ X, mark (without K S) X = mark K X - (if S ⊆ X then mark K X else 0) := by
    intro X
    by_cases h : S ⊆ X <;> simp [h,mark,without]
  have hh : (fun X => mark K (S ∪ X)) = mark (afterSet K S) := by
    funext X; simp [mark,after_mem hk]
  unfold mass
  rw [show mark (without K S) = _ from funext he,avg_minus,avg_pin hp hs,hh]

theorem ex_without (hf : Density W p f) (hi : Inside W K f)
    (hs : S ⊆ W) :
    ex W p f (mark (without K S)) = 1-p^S.card*avg W p (fun X => f (S ∪ X)) := by
  have hh : ∀ X ⊆ W, f X * mark (without K S) X = f X - (if S ⊆ X then f X else 0) := by
    intro X hx
    rcases (hf.nn X hx).eq_or_lt with h|h
    · simp [←h]
    by_cases hs : S ⊆ X <;> simp [hs,mark,without,hi _ hx h]
  unfold ex
  rw [avg_congr hh,avg_minus,avg_pin hf.small hs,hf.one]

end
end Flagship.Containers.Routing.Erasure
