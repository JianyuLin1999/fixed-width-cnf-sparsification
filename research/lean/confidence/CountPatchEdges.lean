import CountPatchLink

/-!
# Edge terms of the bipartite block offer
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {H : Graph V} {v₀ u : V}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem RowAt.bloc_internal (p : RowAt f J P)
    (ho : ∀ i, Pure H W w T (f i)) :
    links H w (bloc W f J P) (bloc W f J P) = 0 := by
  rw [links,crossCost]
  refine sum_eq_zero fun v hv => ?_
  have he : adj H (bloc W f J P) v = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨u,hu⟩
    obtain ⟨hu,he⟩ := adj_mem.mp hu
    obtain ⟨hw,hrow⟩ := mem_filter.mp hu
    obtain ⟨i,hi⟩ := p.ne
    have hui : u ∉ f i := (mem_omissions.mp
      (show i ∈ omissions f J u by rw [hrow];exact hi)).2
    exact p.bloc_isolated ho hv
      (mem_sdiff.mpr ⟨hw,fun hc => hui (core_in hi hc)⟩) he
  rw [deg,he,sum_empty,mul_zero]

theorem RowAt.bloc_links (p : RowAt f J P) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i)) :
    vol w (bloc W f J P) ≤ links H w (bloc W f J P) (pool W f J P) := by
  rw [links,crossCost,vol]
  refine sum_le_sum fun v hv => ?_
  exact le_mul_of_one_le_right (hw v).le (p.bloc_degree hw hr hc ho hv)

/-- The weight of missing cross edges per point on the first side
is at most the excess over one in its pool. -/
theorem Match.bloc_gap (p : Match f J P Q) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i)) :
    vol w (bloc W f J P) * vol w (bloc W f J Q) -
      links H w (bloc W f J P) (bloc W f J Q) ≤
        vol w (bloc W f J P) * (extra W w f J P - 1) := by
  have hs : bloc W f J Q ⊆ pool W f J P := p.first.in_pool p.second p.apart
  have he := links_sub_right hs H w (bloc W f J P)
  have ht := links_cap hw H (bloc W f J P) (pool W f J P \ bloc W f J Q)
  rw [show vol w (pool W f J P \ bloc W f J Q) =
      extra W w f J P - vol w (bloc W f J Q) from
    eq_sub_of_add_eq (vol_sub hs w)] at ht
  linarith only [he,ht,p.first.bloc_links hw hr hc ho]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
