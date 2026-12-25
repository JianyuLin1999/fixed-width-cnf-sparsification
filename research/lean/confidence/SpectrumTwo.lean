import SpectrumPrivate

/-!
# The two-cover link inequality in arbitrary rank
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem singles_full (he : E ∈ singles B) : E.Nonempty := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact singleton_nonempty _

theorem two_cover (hw : ∀ v, 0 < w v) (S F : Finset V) :
    ∃ G, Fragments.price w G ≤ mass w (S ∩ F) + mass w (S \ F) * mass w (F \ S) ∧
      (∀ E ∈ G, E.Nonempty) ∧
      ∀ E, (∃ u ∈ E, u ∈ S) → (∃ v ∈ E, v ∈ F) → ∃ D ∈ G, D ⊆ E := by
  let A := singles (S ∩ F)
  let G := rectangle (S \ F) (F \ S)
  refine ⟨A ∪ G,(union_bill hw A G).trans (add_le_add (sites_price _ _).le
    (rectangle_pay hw (sdiff_disjoint.mono_right sdiff_subset))),?_,?_⟩
  · exact fun E he => (mem_union.mp he).elim singles_full rectangle_nonempty
  rintro E ⟨u,hu',hu⟩ ⟨v,hv',hv⟩
  by_cases h : u ∈ F
  · have ha : u ∈ S ∩ F := mem_inter.mpr ⟨hu,h⟩
    exact ⟨{u},mem_union_left _ (mem_image_of_mem _ ha),singleton_subset_iff.mpr hu'⟩
  by_cases h' : v ∈ S
  · have ha : v ∈ S ∩ F := mem_inter.mpr ⟨h',hv⟩
    exact ⟨{v},mem_union_left _ (mem_image_of_mem _ ha),singleton_subset_iff.mpr hv'⟩
  obtain ⟨D,hd,hs⟩ := rectangle_hits (mem_sdiff.mpr ⟨hu,h⟩) (mem_sdiff.mpr ⟨hv,h'⟩) hu' hv'
  exact ⟨D,mem_union_right _ hd,hs⟩

theorem two_pay (hw : ∀ v, 0 < w v) (hc : Costly H w 1)
    (hu : ∀ E ∈ H, ∃ u ∈ E, u ∈ S) (hv : ∀ E ∈ H, ∃ v ∈ E, v ∈ F) :
    1 ≤ mass w (S ∩ F) + mass w (S \ F) * mass w (F \ S) := by
  obtain ⟨G,hg,hn,he⟩ := two_cover hw S F
  exact (hc G ⟨fun E h => he E (hu E h) (hv E h),hn⟩).trans hg

theorem link_pair (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hbd : B ≠ D) (hbf : B ≠ F) (ht : T < 2) :
    1 ≤ mass w ((D \ B) ∩ (F \ B)) +
      mass w ((D \ B) \ (F \ B)) * mass w ((F \ B) \ (D \ B)) := by
  obtain ⟨v,hv,hv',hv''⟩ := two_miss hw hc hb hd hf hbd hbf ht
  exact two_pay hw (hb.link hc hw hv) (fun _ => link_touch hd hv')
    (fun _ => link_touch hf hv'')

end
end Flagship.Containers.Routing.Precision.Spectrum
