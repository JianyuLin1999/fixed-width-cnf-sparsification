import Recovery

/-!
# Finite selection rules with explicit gate counts for comparisons
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}


def names (x : Ω → X) := Set.range fun b : X => truth (fun ω => x ω = b)

theorem Named.readable {f : Ω → X} (h : Named S f 0) [Fintype X] :
    Computes S (names f) 0 := by
  simpa [names] using (parallel (q:=0) (f:=fun b => truth (fun ω => f ω = b))
    (fun b => h b))

theorem Named.compute {f : Ω → X} (h : Named S f c) [Fintype X] :
    Computes S (names f) (Fintype.card X*c) := parallel (fun b => h b)

theorem named_zero {x : Ω → X} (h : names x ⊆ S) : Named S x 0 :=
  fun i => in_hand (h ⟨i,rfl⟩)

theorem Named.product {f : Ω → X} {g : Ω → Y}
    (hf : Named S f b) (hg : Named S g c) :
    Named S (fun ω => (f ω,g ω)) (b+c+1) := by
  rintro ⟨x,y⟩
  exact ((hf x).conj (hg y)).rel (by simp)

theorem Named.map [Fintype X] {f : Ω → X} (hf : Named S f b) (hs : Known S)
    (g : X → Y) : Named S (fun ω => g (f ω)) (Fintype.card X*(b+1)) :=
  fun i => from_table hs hf (fun x => g x = i)

theorem pick_first [Fintype X] [LinearOrder X] (hs : Known S)
    (ok : Ω → X → Prop) (ho : ∀ i, TestsIn S (fun ω => ok ω i) c)
    (hex : ∀ ω, ∃ i, ok ω i) :
    ∃ f : Ω → X, (∀ ω, ok ω (f ω)) ∧
      Named S f (c + Fintype.card X*(c+3)+1) := by
  have hm (ω : Ω) : ∃ x, ok ω x ∧ ∀ y, ok ω y → x ≤ y := by
    have ht : (univ.filter (ok ω)).Nonempty := by
      obtain ⟨i,hi⟩ := hex ω
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨x,hx,h⟩ := exists_min_image _ id ht
    exact ⟨x,(mem_filter.mp hx).2,fun y hy => h y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  choose f hf hmin using hm
  refine ⟨f,hf,fun x => ?_⟩
  have h (i : X) : TestsIn S (fun ω => ¬ok ω i ∨ x ≤ i) (c+2) :=
    (ho i).neg.disj (constant hs _)
  refine ((ho x).conj (all_of hs h)).rel ?_
  intro ω
  constructor
  · rintro ⟨hx,ha⟩
    exact le_antisymm (hmin ω x hx) ((ha (f ω)).resolve_left (not_not.mpr (hf _)))
  rintro rfl
  exact ⟨hf ω,fun i => or_iff_not_imp_left.mpr fun h' => hmin ω i (not_not.mp h')⟩

theorem choose_slot [Fintype J]
    {fires : J → Ω → Prop} (hs : Known S)
    (ho : ∀ i, TestsIn S (fires i) b)
    (sep : ∀ i j ω, fires i ω → fires j ω → i = j)
    {A : J → Ω → X} (ha : ∀ i, Named S (A i) c) (dflt : X) :
    ∃ f : Ω → X, (∀ ω i, fires i ω → f ω = A i ω) ∧
      Named S f (Fintype.card J*(b+c+2)+Fintype.card J*(b+1)+3) := by
  let f (ω : Ω) := if h : ∃ i, fires i ω then A h.choose ω else dflt
  have he (ω : Ω) (i : J) (hi : fires i ω) : f ω = A i ω := by
    have h : ∃ i, fires i ω := ⟨i,hi⟩
    rw [show f ω = A h.choose ω by simp [f,h],sep h.choose i ω h.choose_spec hi]
  refine ⟨f,he,fun x => ?_⟩
  have hit := any_of hs (fun i => (ho i).conj (ha i x))
  have miss := (any_of hs ho).neg.conj (constant hs (dflt = x))
  refine ((hit.disj miss).rel ?_).weaken (by apply le_of_eq;ring)
  intro ω
  constructor
  · rintro (⟨i,hi,hx⟩|⟨hn,hx⟩)
    · exact (he ω i hi).trans hx
    · simpa [f,hn] using hx
  intro hx
  by_cases h : ∃ i, fires i ω
  · obtain ⟨i,hi⟩ := h
    exact Or.inl ⟨i,hi,(he ω i hi).symm.trans hx⟩
  exact Or.inr ⟨h,by simpa [f,h] using hx⟩

end
end Typical.Circuit
