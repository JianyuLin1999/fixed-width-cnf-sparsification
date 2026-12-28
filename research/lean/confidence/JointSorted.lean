import JointBinary
import JointAtom

/-!
# Summing the dyadic capacities of ordered trace classes
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U : Finset V} {w : V → ℝ} {T : ℝ} {v₀ u₀ : V}
variable {f : I → Finset V} {P Q J : Finset I} {i j k : I}

private theorem sorted_neighbors_in (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∉ f i) :
    adj H U v₀ ⊆ f i := by
  intro y hy
  obtain ⟨x,hx,hf⟩ := touches.mp (ho i).2.2 _ (adj_mem.mp hy).2
  rcases mem_insert.mp hx with rfl|h
  · exact False.elim (hv hf)
  exact (mem_singleton.mp h) ▸ hf

/-- Keep the varying part of a representative cover in reserve. It pays
exactly the residual price of the class, leaving the rest for the tests. -/
theorem joint_sorted (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (he : orderedTests (living W f J \ f i) J f (adj H (living W f J ∩ f i))) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ := by
  let S := traceParts W f J i
  let A := living W f J ∩ f i
  have hrep (P : Finset I) : ∃ j, P ∈ S → j ∈ P := by
    by_cases hp : P ∈ S
    · obtain ⟨j,hj⟩ := (traceParts_info hp).1
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun h => (hp h).elim⟩
  choose rep hrep using hrep
  let F := fun P => f (rep P)
  let g := fun P => living W f P ∩ F P
  have hj (P) (hp : P ∈ S) : rep P ∈ J := (traceParts_info hp).2.1 (hrep P hp)
  have ht : orderedTests (living W f J \ f i) S F (adj H A) := by
    intro v hv u hu hd
    exact (he v hv u hu hd).imp (fun h P hp => h _ (hj P hp)) (fun h P hp => h _ (hj P hp))
  refine joint_binary hw (fun P => ⌊left W w f T P⌋₊) (g:=g) (A:=A) ht ?_ ?_
    (fun _ _ => inter_subset_right) ?_ ?_
  · exact fun P hp Q hq hn => joint_atom_sep hp hq hn (hrep P hp) (hrep Q hq)
  · intro v hv P hp hn
    exact ⟨sorted_neighbors_in (i:=rep P) ho hn,
      (joint_atom_disjoint ho hp hv (hrep P hp) hn).mono_left inter_subset_left⟩
  · intro v hv _ P hp hvp
    rw [inter_eq_right.mpr (adj_sub H A v)]
    exact joint_atom_unit hw hr hc ho hp hv (hrep P hp) hvp
  intro P hp
  have hg : g P ⊆ A := by
    refine inter_subset_left.trans ?_
    exact subset_inter (living_sub (traceParts_info hp).2.1) (traceParts_living hp)
  have hs : mass w (A \ g P) = mass w A - mass w (g P) := by
    unfold mass
    exact sum_sdiff_eq_sub hg
  have h₁ : mass w (g P) = left W w f T P := active_left ho (hrep P hp)
  have h₂ : mass w A = left W w f T J := active_left ho hi
  have hn : 0 ≤ left W w f T P :=
    h₁ ▸ (show 0 ≤ mass w (g P) from sum_nonneg fun v _ => (hw v).le)
  linarith only [hs,h₁,h₂,Nat.floor_le hn,Nat.lt_floor_add_one (left W w f T J)]

/-- For nonadjacent vertices with a common neighbor, at least one of the two
neighborhood differences has weight below one. -/
def sortedNeighbors (H : Graph V) (W : Finset V) (w : V → ℝ) : Prop :=
  ∀ v ∈ W, ∀ u ∈ W, v ≠ u → ({v,u} : Finset V) ∉ H →
    (adj H W v ∩ adj H W u).Nonempty →
    mass w (adj H W v \ adj H W u) < 1 ∨ mass w (adj H W u \ adj H W v) < 1

/-- A cover containing one vertex but omitting a second must omit a unit
of weight from the first neighborhood outside the second. -/
theorem sorted_implication (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J)
    (hd : mass w (adj H W v₀ \ adj H W u₀) < 1) :
    ∀ j ∈ J, v₀ ∈ f j → u₀ ∈ f j := by
  intro j hj hvj
  by_contra huj
  apply hd.not_ge
  refine (omitted_neighbors_unit hw hr hc ho hv hj hvj).trans (vol_mono hw ?_)
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hl,he⟩ := adj_mem.mp hx
  exact mem_sdiff.mpr ⟨adj_mem.mpr ⟨(living_mem hl).1,he⟩,
    fun hu => hn (sorted_neighbors_in ho huj hu)⟩

theorem sortedNeighbors.ordered (h : sortedNeighbors H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) :
    orderedTests (living W f J \ f i) J f (adj H (living W f J ∩ f i)) := by
  intro v hv u hu hd
  by_cases hne : v = u
  · exact Or.inl fun _ _ h => hne ▸ h
  obtain ⟨hv,hvi⟩ := mem_sdiff.mp hv
  obtain ⟨hu,hui⟩ := mem_sdiff.mp hu
  have hv' := (living_mem hv).1
  have hu' := (living_mem hu).1
  have hn : ({v,u} : Finset V) ∉ H :=
    fun he => hui (sorted_neighbors_in ho hvi (adj_mem.mpr ⟨hu',he⟩))
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
  have hx' := (living_mem (mem_inter.mp (adj_mem.mp hx).1).1).1
  have hy' : (adj H W v ∩ adj H W u).Nonempty :=
    ⟨x,mem_inter.mpr ⟨adj_mem.mpr ⟨hx',(adj_mem.mp hx).2⟩,
      adj_mem.mpr ⟨hx',(adj_mem.mp hy).2⟩⟩⟩
  exact (h v hv' u hu' hne hn hy').imp (sorted_implication hw hr hc ho hv)
    (sorted_implication hw hr hc ho hu)

theorem sortedNeighbors.tally (h : sortedNeighbors H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ :=
  joint_sorted hw hr hc ho hi (h.ordered hw hr hc ho)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
