import ProjectedDictionary

/-!
# Straight-line computation on Boolean signals, with shared intermediate values
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}


abbrev Bit (Ω : Type*) := Ω → Bool
abbrev Gate := Bool → Bool → Bool
abbrev Port (I G : Type*) := (Bool ⊕ I) ⊕ G
abbrev Rule (I G : Type*) := Gate × Port I G × Port I G
abbrev Net (I G : Type*) := (G → Rule I G) × Port I G

def act (h : Gate) (x y : Bit Ω) : Bit Ω := fun ω => h (x ω) (y ω)

def base (x : I → Bit Ω) : Set (Bit Ω) :=
  Set.range (Sum.elim (fun b : Bool => fun _ => b) x : Bool ⊕ I → Bit Ω)

/-- A finite set of shared signals, with a time at which each can be produced
from two previously available signals. Each gate can use any Boolean table. -/
def Ready (S : Set (Bit Ω)) (F : Finset (Bit Ω)) (t : Bit Ω → ℕ) : Prop :=
  ∀ z ∈ F, ∃ (h : Gate) (x y : Bit Ω),
    (x ∈ S ∨ (x ∈ F ∧ t x < t z)) ∧
    (y ∈ S ∨ (y ∈ F ∧ t y < t z)) ∧ act h x y = z

def Computes (S T : Set (Bit Ω)) (q : ℕ) : Prop :=
  ∃ F : Finset (Bit Ω), F.card ≤ q ∧ T ⊆ S ∪ (F : Set (Bit Ω)) ∧ ∃ t, Ready S F t

def variableBit (i : I) : Bit (Assignment I) := fun x => x i

def size (f : Bit (Assignment I)) (q : ℕ) : Prop :=
  Computes (base variableBit) {f} q

variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω}

theorem given (h : T ⊆ S) : Computes S T 0 :=
  ⟨∅,by simp,fun _ hx => Or.inl (h hx),fun _ => 0,by simp [Ready]⟩

theorem pair (h : Gate) (hx : x ∈ S) (hy : y ∈ S) : Computes S {act h x y} 1 := by
  refine ⟨{act h x y},by simp,fun _ hz => Or.inr ?_,fun _ => 0,?_⟩
  · simpa using hz
  intro z hz
  exact ⟨h,x,y,Or.inl hx,Or.inl hy,(mem_singleton.mp hz).symm⟩

theorem Computes.mono (hw : Computes S T q) (hS : S ⊆ R) (hT : U ⊆ T) (hq : q ≤ m) :
    Computes R U m := by
  obtain ⟨F,hc,hd,t,hr⟩ := hw
  refine ⟨F,hc.trans hq,hT.trans (hd.trans (Set.union_subset_union_left _ hS)),t,?_⟩
  intro z hz
  obtain ⟨h,x,y,hx,hy,he⟩ := hr z hz
  exact ⟨h,x,y,hx.imp (fun hh => hS hh) id,hy.imp (fun hh => hS hh) id,he⟩

theorem Computes.weaken (hw : Computes S T q) (hq : q ≤ m) : Computes S T m :=
  hw.mono Set.Subset.rfl Set.Subset.rfl hq

theorem Computes.after (hw : Computes S T q) (hu : Computes (S ∪ T) U m) :
    Computes S (T ∪ U) (q+m) := by
  obtain ⟨F,hc,hd,t,hr⟩ := hw
  obtain ⟨P,hc',hd',t',hr'⟩ := hu
  let b := F.sup t + 1
  let a : Bit Ω → ℕ := fun x => if x ∈ F then t x else b + t' x
  have hF (z) (hz : z ∈ F) : a z < b := by
    rw [show a z = t z by simp [a,hz]]
    exact Nat.lt_succ_of_le (le_sup hz)
  refine ⟨F ∪ P,(card_union_le _ _).trans (Nat.add_le_add hc hc'),?_,a,?_⟩
  · intro z hz
    simp only [coe_union]
    rcases hz with ht | hu
    · exact (hd ht).imp id Or.inl
    rcases hd' hu with (hs | ht) | hp
    · exact Or.inl hs
    · exact (hd ht).imp id Or.inl
    exact Or.inr (Or.inr hp)
  intro z hz
  by_cases hz' : z ∈ F
  · have lift (x : Bit Ω) (h : x ∈ S ∨ (x ∈ F ∧ t x < t z)) :
        x ∈ S ∨ (x ∈ F ∪ P ∧ a x < a z) := by
      rcases h with hx|⟨hx,ht⟩
      · exact Or.inl hx
      exact Or.inr ⟨mem_union_left _ hx,by simpa [a,hx,hz'] using ht⟩
    obtain ⟨h,x,y,hx,hy,he⟩ := hr z hz'
    exact ⟨h,x,y,lift x hx,lift y hy,he⟩
  have lift (x : Bit Ω) (h : x ∈ S ∪ T ∨ (x ∈ P ∧ t' x < t' z)) :
      x ∈ S ∨ (x ∈ F ∪ P ∧ a x < a z) := by
    by_cases hx : x ∈ F
    · exact Or.inr ⟨mem_union_left _ hx,(hF x hx).trans_le (by simp [a,hz'])⟩
    rcases h with hs|⟨hp,ht⟩
    · exact Or.inl (hs.elim id fun hh => (hd hh).resolve_right hx)
    exact Or.inr ⟨mem_union_right _ hp,by simpa [a,hx,hz'] using ht⟩
  obtain ⟨h,x,y,hx,hy,he⟩ := hr' z ((mem_union.mp hz).resolve_left hz')
  exact ⟨h,x,y,lift x hx,lift y hy,he⟩

end
end Typical.Circuit
