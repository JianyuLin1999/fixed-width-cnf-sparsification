import ConfidenceBudget

/-!
# Singleton tests, residual edges and exclusive links
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def singles (S : Finset V) := S.image (fun v => ({v}:Finset V))

def sites (G : Graph V) (W : Finset V) := W.filter (fun v => {v} ∈ G)

def outside (H : Graph V) (S : Finset V) := H.filter (fun E => Disjoint E S)

def branch (H : Graph V) (S : Finset V) (v : V) :=
  (H.filter (fun E => E ∩ S = {v})).image (fun E => E.erase v)

theorem sites_sub (G : Graph V) (W : Finset V) : singles (sites G W) ⊆ G := by
  intro F hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  exact (mem_filter.mp hv).2

theorem sites_in (G : Graph V) (W : Finset V) : sites G W ⊆ W := filter_subset _ _

theorem sites_price (S : Finset V) (w : V → ℝ) :
    Fragments.price w (singles S) = ∑ v ∈ S, w v := by
  unfold singles Fragments.price
  rw [sum_image (by intro a _ b _;simp)]
  simp

theorem outside_rank (hr : ranked H W k) (S : Finset V) :
    ranked (outside H S) (W \ S) k := by
  intro E he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  exact ⟨(hr E h).1,fun v hv => mem_sdiff.mpr
    ⟨(hr E h).2.1 hv,disjoint_left.mp h' hv⟩,(hr E h).2.2⟩

theorem branch_rank (hr : ranked H W k) (hn : ∅ ∉ branch H S v) :
    ranked (branch H S v) (W \ S) k := by
  intro F hf
  refine ⟨nonempty_iff_ne_empty.mpr (by rintro rfl;contradiction),?_⟩
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨h,h'⟩ := mem_filter.mp he
  refine ⟨?_,card_erase_le.trans (hr E h).2.2⟩
  intro u hu
  obtain ⟨hne,hm⟩ := mem_erase.mp hu
  refine mem_sdiff.mpr ⟨(hr E h).2.1 hm,fun huS => hne ?_⟩
  have hh := mem_inter.mpr ⟨hm,huS⟩
  rw [h'] at hh
  exact mem_singleton.mp hh

theorem recover (ha : Hits A (outside H S)) : Hits (singles S ∪ A) H := by
  constructor
  · intro E he
    by_cases h : Disjoint E S
    · obtain ⟨F,hF,hfe⟩ := ha.1 E (mem_filter.mpr ⟨he,h⟩)
      exact ⟨F,mem_union_right _ hF,hfe⟩
    obtain ⟨v,hv,hs⟩ := not_disjoint_iff.mp h
    exact ⟨{v},mem_union_left _ (mem_image_of_mem _ hs),singleton_subset_iff.mpr hv⟩
  intro F hf
  rcases mem_union.mp hf with h|h
  · obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact singleton_nonempty _
  exact ha.2 F h

end
end Flagship.Containers.Routing.Precision
