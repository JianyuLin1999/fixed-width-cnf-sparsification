import SoftWeighted
import ShallowGap

/-!
# Edge intersections and pair codegrees
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- Distinct edges meet in at most two points. No pair lies on three edges. -/
structure Twin (H : Graph V) : Prop where
  size : ∀ E ∈ H, 9 ≤ E.card
  two : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).card ≤ 2
  unique : ∀ E ∈ H, ∀ F ∈ H, ∀ G ∈ H, E ≠ F → E ≠ G →
    2 ≤ (E ∩ F).card → E ∩ F ⊆ G → F = G

theorem Twin.sub (hh : Twin H) (hs : A ⊆ H) : Twin A :=
  ⟨fun _ h => hh.size _ (hs h),fun _ h _ h' => hh.two _ (hs h) _ (hs h'),
   fun _ h _ h' _ hm => hh.unique _ (hs h) _ (hs h') _ (hs hm)⟩

theorem Twin.small (hh : Twin H) (hp : 2 ≤ P.card) : (above H P).card ≤ 2 := by
  by_cases h : (above H P).card ≤ 1
  · omega
  obtain ⟨E,he,F,hf,hn⟩ := one_lt_card.mp (lt_of_not_ge h)
  obtain ⟨he,hs⟩ := mem_filter.mp he
  obtain ⟨hf,ht⟩ := mem_filter.mp hf
  have heq := eq_of_subset_of_card_le (subset_inter hs ht) ((hh.two _ he _ hf hn).trans hp)
  refine le_trans (card_le_card (t:={E,F}) ?_) (card_pair hn).le
  intro G hg
  obtain ⟨hg,hu⟩ := mem_filter.mp hg
  rcases eq_or_ne E G with he'|he'
  · simp [he']
  have h := hh.unique E he F hf G hg hn he' (by rwa [←heq]) (by rwa [←heq])
  simp [h]

theorem Twin.antichain (hh : Twin H) (he : E ∈ H) (hf : F ∈ H) (hs : E ⊆ F) : E = F := by
  by_contra hn
  have h := hh.two E he F hf hn
  rw [inter_eq_left.mpr hs] at h
  have := hh.size E he
  omega

theorem Twin.trim (hh : Twin H) : trim H = H :=
  Subset.antisymm (trim_subset _) fun _ he =>
    mem_filter.mpr ⟨he,fun _ hf => hh.antichain hf he⟩

theorem Twin.pivot (hh : Twin H) (he : E ∈ H) : core H E = E := by
  refine Subset.antisymm (filter_subset _ _) fun v hv => ?_
  refine mem_filter.mpr ⟨hv,fun h => h _ he Subset.rfl,?_⟩
  intro F hf hs
  rwa [hh.antichain hf he hs]

theorem Twin.pairs (hh : Twin H) : Pairs H 2 := by
  intro P hp
  have h : beyond H 2 ⊆ H := filter_subset ..
  exact (hh.sub h).small hp |>.trans (by decide)

end
end Flagship.Containers.Routing.Soft.Families
