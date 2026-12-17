import StaticSupply

/-!
# A complete layer with private vertices
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

abbrev Slot (s : ℕ) := Fin (2*s)
abbrev Part (s : ℕ) := Slot s ⊕ Finset (Slot s)
abbrev Board (s n : ℕ) := Part s × Fin n
abbrev Point (s n m : ℕ) := Board s n × Fin m

def row (S : Finset (Slot s)) : Finset (Part s) :=
  insert (Sum.inr S) (S.image Sum.inl)

def block (s : ℕ) : Graph (Part s) := (powersetCard s univ).image row

def stock (s n : ℕ) : Graph (Board s n) := many (block s) univ

def garden (s n m : ℕ) : Graph (Point s n m) := blow (stock s n) m

theorem row_size (S : Finset (Slot s)) : (row S).card = S.card+1 := by
  rw [row,card_insert_of_notMem,card_image_of_injective _ Sum.inl_injective]
  simp

theorem in_block {E : Finset (Part s)} :
    E ∈ block s ↔ ∃ S : Finset (Slot s), S.card = s ∧ row S = E := by
  simp [block,mem_powersetCard]

theorem uniform {E : Finset (Point s n m)} (he : E ∈ garden s n m) :
    E.card = s+1 := by
  obtain ⟨D,hd,a,rfl⟩ := in_blow.mp he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hi
  obtain ⟨S,hs,rfl⟩ := in_block.mp hf
  rw [count_copy,line,count_copy,row_size,hs]

theorem level (s n m : ℕ) : ranked (garden s n m) univ (s+1) := by
  intro E he
  have h := uniform he
  exact ⟨card_pos.mp (by omega),subset_univ _,h.le⟩

def root (hs : 0 < s) : Part s → Slot s
  | .inl i => i
  | .inr T => if h : T.Nonempty then h.choose else ⟨0,by omega⟩

theorem root_mem {S : Finset (Slot s)} {v : Part s} (hs : 0 < s)
    (hc : S.card = s) (hv : v ∈ row S) : root hs v ∈ S := by
  rcases mem_insert.mp hv with rfl|hv
  · have he : S.Nonempty := card_pos.mp (by omega)
    simp only [root,dif_pos he]
    exact he.choose_spec
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hi

theorem root_bound (P : Finset (Slot s))
    (h : ∀ S : Finset (Slot s), S.card = s → ∃ i ∈ P, i ∈ S) :
    s+1 ≤ P.card := by
  by_contra h'
  have hh : s ≤ (univ \ P).card := by
    rw [card_sdiff_of_subset (subset_univ P),card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr hh
  obtain ⟨hl,hc⟩ := mem_powersetCard.mp hS
  obtain ⟨i,hi,hi'⟩ := h S hc
  exact (mem_sdiff.mp (hl hi')).2 hi

theorem block_heavy (hs : 0 < s) : Heavy 1 (↑(s+1 : ℕ)) (block s) := by
  intro G hg
  have hn (F : Finset (Part s)) (hF : F ∈ G) : F.Nonempty := (hg.2 F hF).1
  choose f hf using hn
  let P := G.attach.image (fun F => root hs (f F.val F.property))
  have hh : s+1 ≤ P.card := by
    apply root_bound
    intro S hS
    obtain ⟨F,hF,hFS⟩ := hg.1 (row S) (in_block.mpr ⟨S,hS,rfl⟩)
    exact ⟨_,mem_image_of_mem _ (mem_attach G ⟨F,hF⟩),root_mem hs hS (hFS (hf F hF))⟩
  have h : s+1 ≤ G.card := hh.trans (card_image_le.trans card_attach.le)
  rw [bill_sum]
  simpa using (show (↑(s+1 : ℕ) : ℝ) ≤ G.card by exact_mod_cast h)

end
end Flagship.Containers.Routing.Leaves
