import TraceShore

/-!
# Three incomparable traces on one shore

Among labels omitting points from both shores, first take a largest
trace on A. Among traces extending outside it take a smallest one.
A final simultaneous omission separates the latter from a third
trace, also extending outside the first.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W B : Finset V} {w : V → ℝ} {T : ℝ} {m : ℕ}
variable {f : I → Finset V} {J : Finset I} {H : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

private theorem triangle_neighbor_covered {i : I} {x y : V}
    (ho : ∀ i, Pure H W w T (f i)) (hx : x ∉ f i) (hy : y ∈ adj H A x) :
    y ∈ f i := by
  obtain ⟨z,hz,hf⟩ := touches.mp (ho i).2.2 _ (adj_mem.mp hy).2
  rcases mem_insert.mp hz with rfl|hz
  · exact False.elim (hx hf)
  exact (mem_singleton.mp hz) ▸ hf

omit [DecidableEq V] in
private theorem triangle_three {i j k : I} {g : I → Finset V}
    (hij : ¬ g i ⊆ g j) (hji : ¬ g j ⊆ g i)
    (hik : ¬ g i ⊆ g k) (hki : ¬ g k ⊆ g i)
    (hjk : ¬ g j ⊆ g k) (hkj : ¬ g k ⊆ g j) :
    ({i,j,k} : Finset I).card = 3 ∧
    ∀ p ∈ ({i,j,k} : Finset I), ∀ q ∈ ({i,j,k} : Finset I), p ≠ q → ¬ g p ⊆ g q := by
  have d₁ : i ≠ j := by rintro rfl; exact hij Subset.rfl
  have d₂ : i ≠ k := by rintro rfl; exact hik Subset.rfl
  have d₃ : j ≠ k := by rintro rfl; exact hjk Subset.rfl
  refine ⟨by simp [d₁,d₂,d₃],?_⟩
  intro p hp q hq h
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first
    | exact False.elim (h rfl)
    | assumption

theorem Failure.triangle (a : Failure W w f T J m)
    (ho : ∀ i, Pure H W w T (f i))
    (hA : A ⊆ living W f J) (hB : B ⊆ living W f J)
    (ha : 1 ≤ mass w A) (hb : 1 ≤ mass w B)
    (hs : ∀ x ∈ A, 1 ≤ mass w (adj H B x))
    (ht : ∀ y ∈ B, 1 ≤ mass w (adj H A y)) :
    ∃ R ⊆ J, R.card = 3 ∧
      (∀ i ∈ R, (A \ f i).Nonempty ∧ (B \ f i).Nonempty) ∧
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ (A \ f i ⊆ A \ f j) := by
  let g := fun i => A \ f i
  let P := J.filter fun i => (g i).Nonempty ∧ (B \ f i).Nonempty
  have hp : P.Nonempty := by
    obtain ⟨i,hi,x,hx,y,hy,hx',hy'⟩ := a.cross_bundles hA hB ha hb
    exact ⟨i,mem_filter.mpr ⟨hi,⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩,y,mem_sdiff.mpr ⟨hy,hy'⟩⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image P (fun j => (g j).card) hp
  obtain ⟨y,hy⟩ := (mem_filter.mp hi).2.2
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  let Q := P.filter fun j => ¬ g j ⊆ g i
  have extend (k : I) (hk : k ∈ J) (z : V) (hz : z ∈ adj H A y)
      (u : V) (hu : u ∈ B) (hz' : z ∉ f k) (hu' : u ∉ f k) : k ∈ Q := by
    have hzg : z ∈ g k := mem_sdiff.mpr ⟨(adj_mem.mp hz).1,hz'⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,⟨z,hzg⟩,u,mem_sdiff.mpr ⟨hu,hu'⟩⟩,
      fun h => (mem_sdiff.mp (h hzg)).2 (triangle_neighbor_covered ho hy' hz)⟩
  have hY := (adj_sub H A y).trans hA
  have hq : Q.Nonempty := by
    obtain ⟨j,hj,z,hz,u,hu,hz',hu'⟩ := a.cross_bundles hY hB (ht y hy) hb
    exact ⟨j,extend j hj z hz u hu hz' hu'⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image Q (fun k => (g k).card) hq
  obtain ⟨x,hx⟩ := (mem_filter.mp (mem_filter.mp hj).1).2.1
  obtain ⟨k,hk,z,hz,u,hu,hz',hu'⟩ :=
    a.cross_bundles hY ((adj_sub H B x).trans hB) (ht y hy) (hs x (mem_sdiff.mp hx).1)
  have hk' := extend k hk z hz u (adj_mem.mp hu).1 hz' hu'
  have hjk : ¬ g j ⊆ g k := fun h =>
    hu' (triangle_neighbor_covered ho (mem_sdiff.mp (h hx)).2 hu)
  have hkj : ¬ g k ⊆ g j := fun h =>
    hjk (eq_of_subset_of_card_le h (hmin k hk')).symm.subset
  have hm (l : I) (hl : l ∈ Q) : ¬ g i ⊆ g l := fun h =>
    (mem_filter.mp hl).2 (eq_of_subset_of_card_le h (hmax l (mem_filter.mp hl).1)).symm.subset
  have h3 := triangle_three (hm j hj) (mem_filter.mp hj).2 (hm k hk')
    (mem_filter.mp hk').2 hjk hkj
  have hP : ({i,j,k} : Finset I) ⊆ P :=
    insert_subset hi (insert_subset (mem_filter.mp hj).1
      (singleton_subset_iff.mpr (mem_filter.mp hk').1))
  exact ⟨_,hP.trans (filter_subset _ _),h3.1,fun _ hl => (mem_filter.mp (hP hl)).2,h3.2⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
