import JointFirst

/-!
# An edge shared by all obstructing paths
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem LightPathFree.same (h : LightPathFree H (W.erase v₀) w)
    (ha : A ⊆ W) (hb : B ⊆ W) (he : v₀ ∈ A ↔ v₀ ∈ B) :
    exchangeFree H w A B := by
  have hs : (A \ B) ∪ (B \ A) ⊆ W.erase v₀ := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      exact mem_erase.mpr ⟨by rintro rfl;exact h₂ (he.mp h₁),ha h₁⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨by rintro rfl;exact h₂ (he.mpr h₁),hb h₁⟩
  exact fun a ha b hb c hc d hd e he => h a (hs ha) b (hs hb) c (hs hc) d (hs hd) e (hs he)

private theorem exchange_living (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hj : j ∈ J) (hn : ¬(v₀ ∈ f i ↔ v₀ ∈ f j)) :
    v₀ ∈ living W f J := by
  have aux (i j) (hi : i ∈ J) (hj : j ∈ J) (hx : v₀ ∈ f i) (hy : v₀ ∉ f j) :
      v₀ ∈ living W f J := mem_filter.mpr ⟨(ho i).1 hx,⟨filter_subset _ _,
        fun ht => (mem_omissions.mp (ht hi)).2 hx⟩,⟨j,mem_omissions.mpr ⟨hj,hy⟩⟩,v₀,rfl⟩
  by_cases h : v₀ ∈ f i
  · exact aux i j hi hj h (fun h' => hn (iff_of_true h h'))
  exact aux j i hj hi (by_contra fun h' => hn (iff_of_false h h')) h

theorem Failure.joint_mate (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) :
    ∃ j ∈ J, ¬ exchangeFree H w (f i) (f j) := by
  obtain ⟨P,hp⟩ := (a.joint_obstruction hw hr hc ho hl hi).1
  obtain ⟨hn,hs,_⟩ := traceParts_info (mem_filter.mp hp).1
  obtain ⟨j,hj⟩ := hn
  exact ⟨j,hs hj,unpaid_exchange hw hr hc ho hp hj⟩

theorem joint_edge_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (he : ({u₀,v₀} : Finset V) ∈ H)
    (hu : LightPathFree H (W.erase u₀) w) (hv : LightPathFree H (W.erase v₀) w)
    (J : Finset I) : J.card ≤ 2^⌊T⌋₊ := by
  by_contra! hn
  obtain ⟨m,_,P,_,a,hl⟩ := (of_optima hw hr hc hi ho).joint_first (Nat.lt_floor_add_one _) hn
  obtain ⟨i,hp⟩ := card_pos.mp (lt_trans (by positivity) a.size)
  obtain ⟨j,hj,h⟩ := a.joint_mate hw hr hc ho hl hp
  have hx := exchange_living ho hp hj (fun ht => h (hu.same (ho i).1 (ho j).1 ht))
  have hy := exchange_living ho hp hj (fun ht => h (hv.same (ho i).1 (ho j).1 ht))
  obtain ⟨k,hk,h₁,h₂⟩ := a.joint_common hx hy
  obtain ⟨l,_,hg⟩ := a.joint_mate hw hr hc ho hl hk
  obtain ⟨x,hx',hl'⟩ := touches.mp (ho l).2.2 _ he
  rcases mem_insert.mp hx' with rfl|hx'
  · exact hg (hu.same (ho k).1 (ho l).1 (iff_of_true h₁ hl'))
  exact hg (hv.same (ho k).1 (ho l).1 (iff_of_true h₂ ((mem_singleton.mp hx') ▸ hl')))

theorem joint_edge (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (he : ({u₀,v₀} : Finset V) ∈ H)
    (hu : LightPathFree H (W.erase u₀) w) (hv : LightPathFree H (W.erase v₀) w) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  simpa [J] using joint_edge_count hw hr hc
    (show Injective (fun i : ↥J => i.val) from Subtype.val_injective)
    (fun i => mem_optimumCovers.mp i.property) he hu hv univ

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
