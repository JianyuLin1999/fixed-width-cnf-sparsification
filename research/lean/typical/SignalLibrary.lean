import BinaryCircuits

/-!
# Composition and finite parallel execution on a shared set of signals
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}


abbrev Made (S : Set (Bit Ω)) (f : Bit Ω) (q : ℕ) := Computes S {f} q

def Known (S : Set (Bit Ω)) := ∀ b : Bool, (fun _ => b) ∈ S

theorem known_base (x : I → Bit Ω) : Known (base x) := fun b => ⟨.inl b,rfl⟩
theorem Known.add (h : Known S) (R : Set (Bit Ω)) : Known (S ∪ R) := fun b => Or.inl (h b)
theorem input (x : I → Bit Ω) (i : I) : x i ∈ base x := ⟨.inr i,rfl⟩

theorem ready (hx : x ∈ S) : Made S x 0 := given (Set.singleton_subset_iff.mpr hx)

theorem Computes.limit (hs : Computes S T q) (he : U ⊆ S ∪ T) : Computes S U q := by
  obtain ⟨F,hc,hd,t,hr⟩ := hs
  exact ⟨F,hc,he.trans (Set.union_subset Set.subset_union_left hd),t,hr⟩

theorem Computes.drop (hs : Computes S T q) (he : U ⊆ T) : Computes S U q :=
  hs.mono Set.Subset.rfl he le_rfl

theorem Computes.more (hs : Computes S T q) (he : S ⊆ R) : Computes R T q :=
  hs.mono he Set.Subset.rfl le_rfl

theorem Computes.seq (hs : Computes S T q) (hu : Computes (S ∪ T) U m) :
    Computes S U (q+m) := (hs.after hu).drop Set.subset_union_right

theorem Computes.thenDo (hs : Computes S T q) (hu : Computes T U m) :
    Computes S U (q+m) := hs.seq (hu.more Set.subset_union_right)

theorem Computes.both (hs : Computes S T q) (hu : Computes S U m) :
    Computes S (T ∪ U) (q+m) := hs.after (hu.more Set.subset_union_left)

theorem Computes.obtain (hs : Computes S T q) (he : x ∈ T) : Made S x q :=
  hs.drop (Set.singleton_subset_iff.mpr he)

theorem oper (h : Gate) (hx : Made S x q) (hy : Made S y m) :
    Made S (act h x y) (q+m+1) :=
  (hx.both hy).thenDo (pair h (Or.inl rfl) (Or.inr rfl))

theorem unary (h : Bool → Bool) (hx : Made S x q) :
    Made S (fun ω => h (x ω)) (q+1) :=
  hx.thenDo (pair (fun a _ => h a) rfl rfl)

theorem parallel_on (J : Finset I) {f : I → Bit Ω}
    (hf : ∀ i ∈ J, Made S (f i) q) :
    Computes S (f '' (J : Set I)) (J.card*q) := by
  induction J using Finset.induction_on with
  | empty => simpa using (given (S:=S) (Set.empty_subset _))
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm]
    apply ((hf i (mem_insert_self _ _)).both (ih (fun j hj => hf j (mem_insert_of_mem hj)))).drop
    rintro z ⟨u,hu,rfl⟩
    rcases mem_insert.mp hu with rfl|h
    · exact Or.inl rfl
    exact Or.inr ⟨u,h,rfl⟩

theorem parallel [Fintype I] {f : I → Bit Ω}
    (hf : ∀ i, Made S (f i) q) :
    Computes S (Set.range f) (Fintype.card I*q) := by
  simpa using (parallel_on univ (f:=f) (q:=q) (fun i _ => hf i))

/-- Several families can each expose any number of outputs. -/
theorem blocks_on (J : Finset I) {f : I → Set (Bit Ω)}
    (hf : ∀ i ∈ J, Computes S (f i) q) :
    Computes S (⋃ i ∈ J, f i) (J.card*q) := by
  induction J using Finset.induction_on with
  | empty => simpa using (given (S:=S) (Set.empty_subset _))
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm]
    simpa using ((hf i (mem_insert_self _ _)).both (ih (fun j hj => hf j (mem_insert_of_mem hj))))

theorem blocks [Fintype I] {f : I → Set (Bit Ω)}
    (hf : ∀ i, Computes S (f i) q) :
    Computes S (⋃ i, f i) (Fintype.card I*q) := by
  simpa using (blocks_on univ (f:=f) (q:=q) (fun i _ => hf i))

end
end Typical.Circuit
