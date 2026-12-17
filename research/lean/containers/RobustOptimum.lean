import RobustTail

/-!
# Price of an integral cover and disjoint unions
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

def Based (H : Graph V) (W : Finset V) : Prop := ∀ E ∈ H, E.Nonempty ∧ E ⊆ W

def ranked (H : Graph V) (W : Finset V) (r : ℕ) : Prop :=
  ∀ E ∈ H, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ r

omit [DecidableEq V] in
theorem ranked.base (hr : ranked H W r) : Based H W :=
  fun E he => ⟨(hr E he).1,(hr E he).2.1⟩

omit [DecidableEq V] in
theorem on_cover (hb : Based H W) (hc : Covers G H) : Based G W := by
  intro F hf
  obtain ⟨hn,E,he,hs⟩ := hc.2 F hf
  exact ⟨hn,hs.trans (hb E he).2⟩

omit [DecidableEq V] in
theorem own_cover (he : ∀ E ∈ H, E.Nonempty) : Covers H H :=
  ⟨fun F hf => ⟨F,hf,Subset.rfl⟩,fun F hf => ⟨he F hf,F,hf,Subset.rfl⟩⟩

omit [DecidableEq V] in
theorem optimum (hb : Based H W) (q : ℝ) :
    ∃ G, Covers G H ∧ Heavy q (bill q G) H := by
  let D := W.powerset.powerset.filter (fun A => Covers A H)
  have ht : ∀ A, Covers A H ↔ A ∈ D := by
    intro A
    exact ⟨fun ha => mem_filter.mpr ⟨mem_powerset.mpr fun F hf =>
      mem_powerset.mpr (on_cover hb ha F hf).2,ha⟩,fun ha => (mem_filter.mp ha).2⟩
  have hn : D.Nonempty := ⟨H,(ht H).mp (own_cover fun E he => (hb E he).1)⟩
  obtain ⟨G,hg,hu⟩ := exists_min_image D (bill q) hn
  exact ⟨G,(ht _).mpr hg,fun A ha => hu A ((ht _).mp ha)⟩

theorem cut_cover (ha : Based H W) (hd : Disjoint W U) (hb : Based A U)
    (hc : Covers G (H ∪ A)) : Covers (induced G W) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := hc.1 E (mem_union_left _ he)
    exact ⟨F,mem_filter.mpr ⟨hf,hs.trans (ha E he).2⟩,hs⟩
  · intro F hf
    obtain ⟨hm,hw⟩ := mem_filter.mp hf
    obtain ⟨hn,E,he,hs⟩ := hc.2 F hm
    refine ⟨hn,E,?_,hs⟩
    obtain ⟨v,hv⟩ := hn
    exact (mem_union.mp he).resolve_right fun hey =>
      disjoint_left.mp hd (hw hv) ((hb E hey).2 (hs hv))

theorem Heavy.add (ha : Based H W) (hd : Disjoint W U) (hb : Based A U)
    (hu : Heavy q x H) (hv : Heavy q y A) (hq : 0 ≤ q) : Heavy q (x+y) (H ∪ A) := by
  intro G hc
  have ha' := cut_cover ha hd hb hc
  rw [union_comm] at hc
  have hb' := cut_cover hb hd.symm ha hc
  have he : Disjoint (induced G W) (induced G U) := by
    refine disjoint_left.mpr fun F hf hh => ?_
    obtain ⟨v,hv⟩ := (ha'.2 F hf).1
    exact disjoint_left.mp hd ((mem_filter.mp hf).2 hv) ((mem_filter.mp hh).2 hv)
  refine (add_le_add (hu _ ha') (hv _ hb')).trans ?_
  rw [bill_sum,bill_sum,bill_sum,←Finset.sum_union he]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (filter_subset _ _) (filter_subset _ _)) fun _ _ _ => by positivity

end
end Flagship.Containers.Routing
