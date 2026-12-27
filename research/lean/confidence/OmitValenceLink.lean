import OmitDegree
import SplitWidthOverlap

/-!
# Distinct omission patterns in an actual neighborhood
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W D : Finset V} {w : V → ℝ} {T : ℝ} {m : ℕ}
variable {f : I → Finset V} {P J K : Finset I} {i : I}
variable {H : Graph V} {v₀ u : V}

/-- The complementary restriction charges every point of the bloc.
It retains more than half of the labels, so the bloc costs less than one. -/
theorem Failure.bloc_subunit (a : Failure W w f T J m) (hp : RowAt f J P) :
    mass w (bloc W f J P) < 1 := by
  by_contra! h
  obtain ⟨i,hi,hn⟩ := hp.some_out
  have hs : bloc W f J P ⊆ pool W f J (J \ P) := by
    intro x hx
    obtain ⟨hw,he⟩ := mem_filter.mp hx
    obtain ⟨j,hj⟩ := hp.ne
    refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun k hk => ?_⟩,fun hc => ?_⟩
    · by_contra hh
      obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
      exact hk' (he ▸ mem_omissions.mpr ⟨hk,hh⟩)
    rw [←he] at hj
    exact (mem_omissions.mp hj).2 (core_in (mem_omissions.mp hj).1 hc)
  have he : 1 ≤ extra W w f J (J \ P) := h.trans (a.fam.mono hs)
  have hh := a.prior (by decide : 0 < 1) (sdiff_subset (t:=P))
    ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩ (by
      unfold left
      push_cast
      linarith only [he,extra_add (W:=W) (f:=f) (w:=w) (show J \ P ⊆ J from sdiff_subset)])
  rw [card_sdiff_of_subset hp.sub.1] at hh
  have ht : 2*P.card < J.card := by exact_mod_cast a.row_half hp
  omega

/-- The unit charge at a covered point can be confined to its actual
varying neighbors absent from that cover. -/
theorem omitted_neighbors_unit (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hv : v₀ ∈ living W f J) (hi : i ∈ J) (hvi : v₀ ∈ f i) :
    1 ≤ mass w (adj H (living W f J) v₀ \ f i) := by
  obtain ⟨j,hj⟩ := (mem_filter.mp hv).2.ne
  obtain ⟨hj,hvj⟩ := mem_omissions.mp hj
  have ha : Hits (singles (adj H (living W f J) v₀ \ f i)) (branch H (f i) v₀) := by
    apply touches.mpr
    intro G hg
    obtain ⟨E,he,rfl⟩ := mem_image.mp hg
    obtain ⟨he,he'⟩ := mem_filter.mp he
    have hve : v₀ ∈ E :=
      (mem_inter.mp (show v₀ ∈ E ∩ f i from he'.symm ▸ mem_singleton_self _)).1
    obtain ⟨x,hx,hxj⟩ := touches.mp (ho j).2.2 E he
    have hn : x ≠ v₀ := fun h => hvj (h ▸ hxj)
    have hev : ({v₀,x} : Finset V) ∈ H := by
      have hh : ({v₀,x} : Finset V) = E := by
        apply eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hx))
        rw [card_pair hn.symm]
        exact (hr E he).2.2
      rwa [hh]
    have hxi : x ∉ f i := by
      intro h
      exact hn (mem_singleton.mp (he' ▸ (mem_inter.mpr ⟨hx,h⟩ : x ∈ E ∩ f i)))
    refine ⟨x,mem_erase.mpr ⟨hn,hx⟩,mem_sdiff.mpr ⟨adj_mem.mpr ⟨?_,hev⟩,hxi⟩⟩
    exact mem_filter.mpr ⟨(ho j).1 hxj,⟨filter_subset _ _,
      fun h => (mem_omissions.mp (h hj)).2 hxj⟩,⟨i,mem_omissions.mpr ⟨hi,hxi⟩⟩,x,rfl⟩
  simpa only [sites_price,mass] using (ho i).link hc hw hvi _ ha

/-- A charge of one in the varying set requires two distinct rows. -/
theorem Failure.two_patterns (a : Failure W w f T J m) (hs : D ⊆ living W f J)
    (hd : 1 ≤ mass w D) :
    1 < (D.image (omissions f J)).card := by
  by_contra! h
  obtain ⟨x,hx⟩ : D.Nonempty := by
    by_contra! hh
    rw [hh,mass,sum_empty] at hd
    norm_num at hd
  apply (a.bloc_subunit (mem_filter.mp (hs hx)).2).not_ge
  refine hd.trans (a.fam.mono ?_)
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp (hs hy)).1,
    card_le_one_iff.mp h (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
