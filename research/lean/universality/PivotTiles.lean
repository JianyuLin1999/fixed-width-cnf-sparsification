import PivotSplit

/-!
# The number of unused vertices of a packing
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {M N R : Host n}


def Tiles (G : Host n) (d : ℕ) (M : Host n) : Prop := Rows M d ∧ packed M ⊆ G

def holes (M : Host n) := (univ : Finset (Fin n)) \ vertices M

def available (G : Host n) (d : ℕ) (U : Finset (Fin n)) : Prop :=
  ∃ M, Tiles G d M ∧ holes M = U

theorem Tiles.sub (h : Tiles G d M) (hs : N ⊆ M) : Tiles G d N :=
  ⟨⟨fun _ he => h.1.1 _ (hs he),
    fun _ he _ hf => h.1.2 _ (hs he) _ (hs hf)⟩,
    (biUnion_subset_biUnion_of_subset_left _ hs).trans h.2⟩

theorem Tiles.join (h : Tiles G d M) (h' : Tiles G d N)
    (hd : Disjoint (vertices M) (vertices N)) : Tiles G d (M ∪ N) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro E he
    rcases mem_union.mp he with he|he
    · exact h.1.1 _ he
    exact h'.1.1 _ he
  · intro E he F hf x hx hy
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact h.1.2 _ he _ hf x hx hy
    · exact (disjoint_left.mp hd (supported he hx) (supported hf hy)).elim
    · exact (disjoint_left.mp hd (supported hf hy) (supported he hx)).elim
    exact h'.1.2 _ he _ hf x hx hy
  rw [packed,union_biUnion]
  exact union_subset h.2 h'.2

theorem volume (hr : Rows M d) : (vertices M).card = M.card * d := by
  have hp : (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro S hs T ht hn
    exact disjoint_left.mpr fun x hx hy => hn (hr.2 _ hs _ ht x hx hy)
  rw [vertices,card_biUnion hp]
  simp only [id_eq]
  rw [sum_congr rfl (g:=fun _ => d) hr.1,sum_const,smul_eq_mul]

theorem holes_size (hr : Rows M d) : (holes M).card + M.card * d = n := by
  simpa [holes,volume hr] using card_sdiff_add_card_eq_card (subset_univ (vertices M))

theorem release (h : Tiles G d M) (ht : t ≤ M.card)
    (hc : m + t * d = n) : ∃ W, available G d W ∧ W.card = m := by
  obtain ⟨N,hn⟩ := powersetCard_nonempty.mpr ht
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hn
  have hr := h.sub hs
  exact ⟨holes N,⟨N,hr,rfl⟩,by have := holes_size hr.1; rw [he] at this;omega⟩

end
end Flagship.Containers.Routing.Universality.Pivot
