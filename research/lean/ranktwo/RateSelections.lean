import RateWords

/-!
# Legal selections before and after adding the first class
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

def sets (m : ℕ) (S : Finset (Fin n)) : Finset (Finset (Site n m)) :=
  univ.filter fun X => Legal (network n m) X ∧ ∀ x ∈ X, x.1 ∈ S

variable {S : Finset (Fin n)} {i : Fin n} {X Y : Finset (Site n m)} {f g : Word n m}

theorem mem_sets : X ∈ sets m S ↔ Legal (network n m) X ∧ ∀ x ∈ X, x.1 ∈ S :=
  by simp only [sets,mem_filter,mem_univ,true_and]

def addWord (i : Fin n) (X : Finset (Site n m)) :=
  (choices m (X.image Prod.fst)).image fun f => insert (i,f) X

theorem first_new (hi : ∀ j ∈ S, i < j) (hx : X ∈ sets m S) (f : Word n m) :
    (i,f) ∉ X := fun h => (lt_irrefl i) (hi _ ((mem_sets.mp hx).2 _ h))

theorem extend (hi : ∀ j ∈ S, i < j) (hx : X ∈ sets m S)
    (hf : f ∈ choices m (X.image Prod.fst)) :
    insert (i,f) X ∈ sets m (insert i S) := by
  obtain ⟨hl,hs⟩ := mem_sets.mp hx
  refine mem_sets.mpr ⟨?_,?_⟩
  · intro E he he'
    obtain ⟨x,y,hxy,rfl⟩ := edge_cases he
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp he'
    have hy : y ∈ insert (i,f) X := hb (mem_singleton_self _)
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hy with rfl|hy
    · exact lt_irrefl _ hxy.1
    · have hm := Fintype.mem_piFinset.mp hf y.1
      rw [alphabet,if_pos (mem_image_of_mem Prod.fst hy)] at hm
      exact (mem_filter.mp hm).2 hxy.2
    · exact (hi _ (hs x ha)).not_ge hxy.1.le
    exact hl _ he (insert_subset ha (singleton_subset_iff.mpr hy))
  intro x hh
  rcases mem_insert.mp hh with rfl|hh
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (hs _ hh)

theorem words_unique (hi : ∀ j ∈ S, i < j) (hx : X ∈ sets m S) (hy : Y ∈ sets m S)
    (he : insert (i,f) X = insert (i,g) Y) : f = g ∧ X = Y := by
  have ha : (i,f) ∈ insert (i,g) Y := he ▸ mem_insert_self _ _
  have hb := (mem_insert.mp ha).resolve_right (first_new hi hy _)
  have hc : f = g := congrArg Prod.snd hb
  subst g
  rw [←erase_insert (first_new hi hx f),he,erase_insert (first_new hi hy f)]
  exact ⟨rfl,rfl⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
