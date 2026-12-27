import OmitVotePair

/-!
# Mixed test cost from complementary ties

We charge an ordered edge from each tied vertex to its opposite
pattern. Summing these charges counts every surviving edge twice.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v d
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {D : Type d} [Fintype D] [DecidableEq D]
variable {W A S : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i : I}
variable {h : ℕ} {b : D → I} {x y : V}

def tieCharge (H : Graph V) (w : V → ℝ) (A : Finset V) (f : I → Finset V)
    (b : D → I) (h : ℕ) :=
  ∑ x ∈ voteLayer A f b h, w x * deg H (voteClass A f b (ballot f b x)ᶜ) w x

theorem vote_links (ho : ∀ i, Pure H W w T (f i)) (hc : Fintype.card D = 2*h)
    (A : Finset V) (b : D → I) :
    links H w (voteSet A f b h) (voteSet A f b h) = tieCharge H w A f b h := by
  have hs : voteLayer A f b h ⊆ voteSet A f b h := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.ge⟩
  unfold links crossCost tieCharge
  rw [← sum_subset hs (f := fun x => w x * deg H (voteSet A f b h) w x) (by
    intro x hx hn
    have he : adj H (voteSet A f b h) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,he⟩ := adj_mem.mp hy
      exact hn (mem_filter.mpr ⟨(mem_filter.mp hx).1,(vote_pair ho hc hx hy he).1⟩)
    simp [deg,he])]
  refine sum_congr rfl fun x hx => ?_
  have ha : adj H (voteSet A f b h) x = adj H (voteClass A f b (ballot f b x)ᶜ) x := by
    ext y
    rw [adj_mem,adj_mem]
    constructor
    · rintro ⟨hy,he⟩
      exact ⟨mem_filter.mpr ⟨(mem_filter.mp hy).1,(vote_pair ho hc (hs hx) hy he).2.2⟩,he⟩
    rintro ⟨hy,he⟩
    refine ⟨mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩,he⟩
    rw [(mem_filter.mp hy).2,card_compl,(mem_filter.mp hx).2]
    omega
  rw [deg,ha,deg]

/-- The voters can be chosen independently of the reference cover.
The set A may discard any tied patterns before taking the vote. -/
theorem vote_bill (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (ha : A ⊆ living W f J)
    (hn : Fintype.card D = 2*h) (b : D → I) :
    2 * (mass w (voteSet A f b h) - mass w (living W f J \ f i)) ≤
      tieCharge H w A f b h := by
  rw [← vote_links ho hn]
  exact mixed_bill hw hr hc ho hi ((filter_subset _ _).trans ha)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
