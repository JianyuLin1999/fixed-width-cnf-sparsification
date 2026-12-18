import OverlapBlocks

/-!
# One mark per satisfied clause
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}

/-- A positive pair in a block, both entries true at a full word. -/
def Double (z : Word t b) (c : Clause (t*b)) (u : Fin t) :=
  ∃ a d, a ≠ d ∧ z u ≠ a ∧ z u ≠ d ∧ c = edge u a d

theorem double_eq (h₁ : Double z c u) (h₂ : Double z c v) : u = v := by
  obtain ⟨a,d,_,_,_,rfl⟩ := h₁
  obtain ⟨e,l,_,_,_,he⟩ := h₂
  have hm : (pos u a,true) ∈ edge v e l := he ▸ (by simp [edge] : (pos u a,true) ∈ edge u a d)
  simp [edge] at hm
  tauto

def Marks (z : Word t b) (c : Clause (t*b)) (j : Fin (t*b)) :=
  (∀ u, Double z c u → j = pos u (z u)) ∧
    ((∃ u, Double z c u) ∨ (j,read (filled z) j) ∈ c)

theorem pick (hz : ∃ l ∈ c, read (filled z) l.1 = l.2) :
    ∃ j, Marks z c j := by
  by_cases h : ∃ u, Double z c u
  · obtain ⟨u,h⟩ := h
    exact ⟨pos u (z u),fun _ h' => by rw [double_eq h h'],Or.inl ⟨u,h⟩⟩
  obtain ⟨⟨j,l⟩,hj,he⟩ := hz
  change read (filled z) j = l at he
  exact ⟨j,fun _ h' => (h ⟨_,h'⟩).elim,Or.inr (he.symm ▸ hj)⟩

/-- The chosen variables may repeat across clauses. -/
def Tagged (z : Word t b) (G : CNF (t*b)) (P : Finset (Fin (t*b))) :=
  P.card ≤ G.card ∧ ∀ c ∈ G, ∃ j ∈ P, Marks z c j

theorem marked (hz : read (filled z) ∈ sol G) :
    ∃ P, Tagged z G P := by
  choose f hf using fun c : G => pick (hz c.val c.property)
  refine ⟨G.attach.image f,card_image_le.trans (card_attach.trans_le le_rfl),fun c hc => ?_⟩
  exact ⟨f ⟨c,hc⟩,mem_image_of_mem _ (mem_attach _ _),hf ⟨c,hc⟩⟩

theorem pos_pair (ha : z u ≠ a) : read (filled z) (pos u a) = true := by
  simp [ha]

variable {P : Finset (Fin (t*b))}

theorem Tagged.keep (ht : Tagged z G P)
    (hp : ∀ j ∈ P, A j = read (filled z) j)
    (he : ∀ u a d, a ≠ d → z u ≠ a → z u ≠ d →
      A (pos u a) = true ∨ A (pos u d) = true) : A ∈ sol G := by
  intro c hc
  obtain ⟨j,hj,hc⟩ := ht.2 c hc
  rcases hc.2 with ⟨u,a,d,had,ha,hd,rfl⟩|h
  · exact edge_ok.mpr (he u a d had ha hd)
  exact ⟨_,h,hp j hj⟩

end
end Flagship.Binary.Multiplicity
