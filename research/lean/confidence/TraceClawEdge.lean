import TraceClawMeet

/-!
# Extending any incident edge at a low-degree point to an induced claw
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i j : I} {m : ℕ}
variable {u₀ v₀ x y z : V}

/-- Three distinct pairwise nonadjacent leaves of a common center.
Only two-element edges enter this definition. -/
def ClawAt (H : Graph V) (W : Finset V) (v x y z : V) : Prop :=
  v ∈ W ∧ x ∈ adj H W v ∧ y ∈ adj H W v ∧ z ∈ adj H W v ∧
  x ≠ v ∧ y ≠ v ∧ z ≠ v ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  ({x,y} : Finset V) ∉ H ∧ ({x,z} : Finset V) ∉ H ∧ ({y,z} : Finset V) ∉ H

/-- The directed edge from v to x lies in a claw at v whose leaves
have total weight strictly less than two. -/
def LightClawAt (H : Graph V) (W : Finset V) (w : V → ℝ) (v x : V) : Prop :=
  ∃ y z, ClawAt H W v x y z ∧ w x + w y + w z < 2

theorem claw_leaf_ne (ho : ∀ i, Pure H W w T (f i))
    (hv : v₀ ∈ living W f J) (hx : x ∈ adj H (living W f J) v₀) :
    x ≠ v₀ := by
  rintro rfl
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.ne
  exact claw_nonedge ho (mem_omissions.mp hi).2 (mem_omissions.mp hi).2 (adj_mem.mp hx).2

/-- Two different omitted neighbors x,y occur together in a cover's
complement. If the two other covers meet them separately, the common
omitted neighbor of these covers completes the claw. -/
theorem Failure.claw_third (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J)
    (hd : deg H (living W f J) w v₀ < 2)
    (hx : x ∈ adj H (living W f J) v₀) (hy : y ∈ adj H (living W f J) v₀)
    (hi : i ∈ J) (hvi : v₀ ∈ f i) (hxi : x ∉ f i) (hyi : y ∉ f i) :
    ∃ z ∈ adj H (living W f J) v₀, x ≠ z ∧ y ≠ z ∧
      ({x,z} : Finset V) ∉ H ∧ ({y,z} : Finset V) ∉ H := by
  obtain ⟨j,hj,hvj,hyj⟩ := a.claw_outside hv (adj_mem.mp hy).1
  obtain ⟨k,hk,hvk,hxk⟩ := a.claw_outside hv (adj_mem.mp hx).1
  by_cases hxj : x ∈ f j
  · obtain ⟨z,hz,hzi,hzj⟩ := claw_meet hw hr hc ho hv hd hi hvi hj hvj
    exact ⟨z,hz,fun h => hzj (h ▸ hxj),fun h => hzj (h ▸ hyj),
      claw_nonedge ho hxi hzi,claw_nonedge ho hyi hzi⟩
  by_cases hyk : y ∈ f k
  · obtain ⟨z,hz,hzi,hzk⟩ := claw_meet hw hr hc ho hv hd hi hvi hk hvk
    exact ⟨z,hz,fun h => hzk (h ▸ hxk),fun h => hzk (h ▸ hyk),
      claw_nonedge ho hxi hzi,claw_nonedge ho hyi hzi⟩
  obtain ⟨z,hz,hzj,hzk⟩ := claw_meet hw hr hc ho hv hd hj hvj hk hvk
  exact ⟨z,hz,fun h => hzk (h ▸ hxk),fun h => hzj (h ▸ hyj),
    claw_nonedge ho hxj hzj,claw_nonedge ho hyk hzk⟩

theorem Failure.claw_edge (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J)
    (hd : deg H (living W f J) w v₀ < 2) (hx : x ∈ adj H (living W f J) v₀) :
    LightClawAt H W w v₀ x := by
  let N := adj H (living W f J) v₀
  obtain ⟨i,hi⟩ := (mem_filter.mp (adj_mem.mp hx).1).2.ne
  obtain ⟨hi,hxi⟩ := mem_omissions.mp hi
  have hvi : v₀ ∈ f i := by_contra fun h => claw_nonedge ho h hxi (adj_mem.mp hx).2
  have h₂ : 1 < (N \ f i).card := lt_of_lt_of_le
    (a.two_patterns (sdiff_subset.trans (adj_sub H _ v₀))
      (omitted_neighbors_unit hw hr hc ho hv hi hvi)) card_image_le
  have hy' : ∃ y ∈ N \ f i, x ≠ y := by
    by_contra! h
    have ht : N \ f i ⊆ {x} := fun y hy => mem_singleton.mpr (h y hy).symm
    exact h₂.not_ge ((card_le_card ht).trans_eq (card_singleton _))
  obtain ⟨y,hy,hxy⟩ := hy'
  obtain ⟨hy,hyi⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz,hxz,hyz,hxz',hyz'⟩ := a.claw_third hw hr hc ho hv hd hx hy hi hvi hxi hyi
  have hu := adj_up (living_ground W f J) H v₀
  refine ⟨y,z,⟨(living_mem hv).1,hu hx,hu hy,hu hz,claw_leaf_ne ho hv hx,
    claw_leaf_ne ho hv hy,claw_leaf_ne ho hv hz,hxy,hxz,hyz,claw_nonedge ho hxi hyi,
    hxz',hyz'⟩,?_⟩
  have hs : ({x,y,z} : Finset V) ⊆ N :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have ht : mass w {x,y,z} < 2 := (a.fam.mono hs).trans_lt hd
  rw [mass,sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),
    sum_singleton,←add_assoc] at ht
  exact ht

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
