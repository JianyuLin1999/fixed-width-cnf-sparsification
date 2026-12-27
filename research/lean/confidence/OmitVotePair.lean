import OmitBill

/-!
# Edges surviving a vote among pure covers

Each voter names a cover. Repeated names are allowed. A vertex receives
one vote for each voter whose cover omits it. Among vertices receiving
at least half the votes, only complementary tied patterns can be adjacent.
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

def ballot (f : I → Finset V) (b : D → I) (x : V) : Finset D :=
  univ.filter fun k => x ∉ f (b k)

def voteSet (A : Finset V) (f : I → Finset V) (b : D → I) (h : ℕ) :=
  A.filter fun x => h ≤ (ballot f b x).card

def voteLayer (A : Finset V) (f : I → Finset V) (b : D → I) (j : ℕ) :=
  A.filter fun x => (ballot f b x).card = j

def voteClass (A : Finset V) (f : I → Finset V) (b : D → I) (P : Finset D) :=
  A.filter fun x => ballot f b x = P

omit [DecidableEq D] in
@[simp] theorem mem_ballot {k : D} : k ∈ ballot f b x ↔ x ∉ f (b k) := by
  simp [ballot]

omit [DecidableEq D] in
theorem ballot_disjoint (ho : ∀ i, Pure H W w T (f i)) (b : D → I)
    (he : ({x,y} : Finset V) ∈ H) : Disjoint (ballot f b x) (ballot f b y) := by
  refine disjoint_left.mpr fun k hx hy => ?_
  obtain ⟨z,hz,hf⟩ := touches.mp (ho (b k)).2.2 _ he
  rcases mem_insert.mp hz with rfl|h
  · exact (mem_ballot.mp hx) hf
  exact (mem_ballot.mp hy) ((mem_singleton.mp h) ▸ hf)

/-- Even for an arbitrary subset of the vertices with at least half
the votes, a surviving edge has exactly opposite tied patterns. -/
theorem vote_pair (ho : ∀ i, Pure H W w T (f i))
    (hc : Fintype.card D = 2*h) (hx : x ∈ voteSet A f b h)
    (hy : y ∈ voteSet A f b h) (he : ({x,y} : Finset V) ∈ H) :
    (ballot f b x).card = h ∧ (ballot f b y).card = h ∧
      ballot f b y = (ballot f b x)ᶜ := by
  have hs : ballot f b y ⊆ (ballot f b x)ᶜ := by
    intro k hk
    exact mem_compl.mpr fun hx => disjoint_left.mp (ballot_disjoint ho b he) hx hk
  have ht := card_le_card hs
  have hn : (ballot f b x).card ≤ Fintype.card D := card_le_univ _
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  rw [card_compl] at ht
  refine ⟨by omega,by omega,eq_of_subset_of_card_le hs ?_⟩
  rw [card_compl]
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
