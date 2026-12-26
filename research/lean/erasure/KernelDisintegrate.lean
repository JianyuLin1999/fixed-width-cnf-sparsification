import KernelSplit

/-!
# Conditional expectations and their supports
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

theorem Split.cond (hs : Split p a b) (hf : Density W p f) (hx : X ⊆ W)
    (l : Finset V → ℝ) :
    Erasure.margin W b f X * ex W b (Erasure.blue W b f X) l =
      ex W b (fun Y => f (X ∪ Y)) l := by
  have he : ∀ Y ⊆ W, Erasure.margin W b f X * Erasure.blue W b f X Y = f (X ∪ Y) := by
    intro Y hy
    rcases (hs.margin hf).nn X hx |>.eq_or_lt with h|h
    · have hn : f (X ∪ Y) ≤ 0 := by
        by_contra! hp
        have hh : 0 < Erasure.margin W b f X :=
          avg_positive_at hs.snd hs.snd_lt (fun _ hz => hf.nn _ (union_subset hx hz)) hy hp
        exact hh.ne h
      rw [←h,zero_mul]
      exact le_antisymm (hf.nn _ (union_subset hx hy)) hn
    exact mul_div_cancel₀ _ h.ne'
  unfold ex
  rw [←avg_scale]
  refine avg_congr (fun Y hy => ?_) _
  rw [←mul_assoc,he Y hy]

theorem Split.joint (hs : Split p a b) (hf : Density W p f)
    (φ : Finset V → Finset V → ℝ) :
    Erasure.ex W a (Erasure.margin W b f) (fun X =>
      Erasure.ex W b (Erasure.blue W b f X) (φ X)) =
    avg W a (fun X => Erasure.ex W b (fun Y => f (X ∪ Y)) (φ X)) :=
  avg_congr (fun X hx => hs.cond hf hx (φ X)) _

theorem Split.union (hs : Split p a b) (hf : Density W p f) (l : Finset V → ℝ) :
    Erasure.ex W a (Erasure.margin W b f) (fun X =>
      Erasure.ex W b (Erasure.blue W b f X) (fun Y => l (X ∪ Y))) =
      Erasure.ex W p f l := by
  rw [hs.joint hf (fun X Y => l (X ∪ Y))]
  exact pair_union hs.total _ (fun Z => f Z*l Z)

theorem Split.inside (hs : Split p a b) (ht : Trial W P p K f) :
    Inside W K (Erasure.margin W b f) := by
  intro X hx hh
  obtain ⟨Y,hy,hY⟩ := avg_witness hs.snd hs.snd_lt hh
  exact ht.ideal.lower subset_union_left (ht.inside _ (union_subset hx hy) hY)

theorem Split.after (hs : Split p a b) (ht : Trial W P p K f) (hb : Room P b)
    (hx : X ⊆ W) (hh : 0 < Erasure.margin W b f X) :
    Trial W P b (afterSet K X) (Erasure.blue W b f X) := by
  have hg := ht.ideal.after (hs.inside ht _ hx hh)
  refine ⟨hb,hg,hs.blue ht.prob hx hh,?_⟩
  intro Y hy hY
  exact (after_mem ht.ideal).mpr (ht.inside _ (union_subset hx hy) ((normal_pos hh).mp hY))

end
end Flagship.Containers.Routing.Erasure
