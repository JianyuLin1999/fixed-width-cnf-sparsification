import Flagship

/-!
# Live coordinates and residual clauses of a binary solution set
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- Coordinates taking both values. -/
def moving (S : Set (Assignment n)) : Finset (Fin n) :=
  univ.filter fun i => ∀ b, ∃ x ∈ S, x i = b

theorem moves : i ∈ moving S ↔ ∀ b, ∃ x ∈ S, x i = b := by simp [moving]

theorem frozen {x y : Assignment n} (hx : x ∈ S) (hy : y ∈ S) (hi : i ∉ moving S) :
    x i = y i := by
  by_contra h
  apply hi
  apply moves.mpr
  intro b
  by_cases he : x i = b
  · exact ⟨x,hx,he⟩
  · exact ⟨y,hy,Bool.eq_not_of_ne (Ne.symm h) |>.trans (Bool.eq_not_of_ne (Ne.symm he)).symm⟩

theorem moving_mono (hu : U ⊆ S) : moving U ⊆ moving S := by
  intro i hi
  apply moves.mpr
  intro b
  obtain ⟨x,hx,hb⟩ := moves.mp hi b
  exact ⟨x, hu hx, hb⟩

structure Region (F : CNF n) (S : Set (Assignment n)) : Prop where
  present : S.Nonempty
  sound : S ⊆ sol F
  full : ∀ {x y}, x ∈ S → y ∈ sol F → (∀ i, i ∉ moving S → y i = x i) → y ∈ S

def splitAt (S : Set (Assignment n)) (i : Fin n) (b : Bool) : Set (Assignment n) :=
  {x | x ∈ S ∧ x i = b}

theorem split_subset (S : Set (Assignment n)) (i : Fin n) (b : Bool) :
    splitAt S i b ⊆ S := fun _ h => h.1

theorem split_fixed (S : Set (Assignment n)) (i : Fin n) (b : Bool) :
    i ∉ moving (splitAt S i b) := by
  intro h
  obtain ⟨x,hx,he⟩ := moves.mp h (!b)
  exact Bool.not_eq_self b |>.mp (he.symm.trans hx.2)

theorem shorter (hi : i ∈ moving S) (b : Bool) :
    (moving (splitAt S i b)).card < (moving S).card := by
  exact card_lt_card ⟨moving_mono (split_subset _ _ _),fun h => split_fixed S i b (h hi)⟩

theorem Region.branch (hs : Region F S) (hi : i ∈ moving S) (b : Bool) :
    Region F (splitAt S i b) := by
  obtain ⟨x,hx,he⟩ := moves.mp hi b
  refine ⟨⟨x,hx,he⟩, (split_subset S i b).trans hs.sound, ?_⟩
  intro z y hz hy h
  exact ⟨hs.full hz.1 hy (fun j hj => h j (mt (fun hm => moving_mono
    (split_subset S i b) hm) hj)),(h i (split_fixed S i b)).trans hz.2⟩

/-- Binary clauses on two distinct moving coordinates. -/
def pairs (F : CNF n) (S : Set (Assignment n)) : CNF n :=
  F.filter fun c => ∃ a ∈ moving S, ∃ b ∈ moving S, a ≠ b ∧
    ∃ u v : Bool, c = {(a,u),(b,v)}

theorem pairs_mono (F : CNF n) (hu : U ⊆ S) : pairs F U ⊆ pairs F S := by
  intro c hc
  obtain ⟨hf,a,ha,b,hb,hn,hc⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hf,a,moving_mono hu ha,b,moving_mono hu hb,hn,hc⟩

theorem pair_size (hc : c ∈ pairs F S) : c.card = 2 := by
  obtain ⟨_,a,_,b,_,hn,u,v,rfl⟩ := mem_filter.mp hc
  exact card_eq_two.mpr ⟨_,_,fun h => hn (congrArg Prod.fst h),rfl⟩

theorem pair_live (hc : c ∈ pairs F S) {l : Fin n × Bool} (hl : l ∈ c) :
    l.1 ∈ moving S := by
  obtain ⟨_,a,ha,b,hb,_,u,v,rfl⟩ := mem_filter.mp hc
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact ha
  · exact hb

end
end Flagship.Binary
