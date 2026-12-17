import AdviceTests

/-!
# One clause per row by splitting the address among the literals
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {W : Type*}

def slice (a : Ω → W → D) (j : Ω → W) (z : Ω → Z) (y : Bit Ω)
    (i : W) (v : D) (g : Z → Bool) :=
  truth fun ω => a ω i ≠ v ∨ (j ω = i ∧ g (z ω) = y ω)

def clausePrice (w d h c : ℕ) : ℕ := w*d*2^h * (2*c+h*(c+1)+4)

theorem slice_count [Fintype Z] (hs : Known S)
    {a : Ω → W → D} {j : Ω → W} {z : Ω → Z} (y : Bit Ω) (hy : y ∈ S)
    (ha : ∀ i, Named S (fun ω => a ω i) c) (hj : Named S j c) (hz : Named S z c)
    (i : W) (v : D) (g : Z → Bool) :
    Made S (slice a j z y i v g) (2*c+Fintype.card Z*(c+1)+4) := by
  have h := (from_table hs hz fun t => g t = true).same (recorded hy)
  have h' := (ha i v).neg.disj ((hj i).conj h)
  have e : ∀ b d : Bool, (b = true ↔ d = true) ↔ b = d :=
    fun _ _ => Bool.eq_iff_iff.symm
  exact ((h'.rel (Q:=fun ω => a ω i ≠ v ∨ (j ω = i ∧ g (z ω) = y ω))
    (by intro ω;simp only [e,ne_eq])).weaken (by omega))

theorem clause_lookup [Fintype E] [Fintype D] [Fintype W] [Fintype Z]
    (hs : Known S) (ρ : E → W → D) (hin : Injective ρ)
    {a : Ω → E} {j : Ω → W} {z : Ω → Z} {y : Bit Ω} (hy : y ∈ S)
    (ha : ∀ i, Named S (fun ω => ρ (a ω) i) c)
    (hj : Named S j c) (hz : Named S z c) (f : E → W → Z → Bool) :
    Audit S (fun ω => f (a ω) (j ω) (z ω) = y ω) (Fintype.card W) (Fintype.card E)
      (clausePrice (Fintype.card W) (Fintype.card D) (Fintype.card Z) c) := by
  let s := slice (fun ω => ρ (a ω)) j z y
  let T (b : (W × D) × (Z → Bool)) := s b.1.1 b.1.2 b.2
  let L (e : E) (i : W) : Lit (Bit Ω) := (s i (ρ e i) (f e i),true)
  let C (e : E) := univ.image (L e)
  refine ⟨univ.image C,Set.range T,card_image_le.trans (le_of_eq card_univ),?_,?_,?_,?_⟩
  · intro A ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact card_image_le.trans (le_of_eq card_univ)
  · have h (v : (W × D) × (Z → Bool)) : Made S (T v) (2*c+Fintype.card Z*(c+1)+4) :=
      slice_count hs _ hy ha hj hz v.1.1 v.1.2 v.2
    simpa [clausePrice,Fintype.card_prod,Fintype.card_fun] using parallel h
  · intro A ha l hl
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨((i,ρ e i),f e i),rfl⟩
  intro ω
  have valid (e : E) (i : W) : ((L e i).1 ω = (L e i).2) ↔
      ρ (a ω) i ≠ ρ e i ∨ (j ω = i ∧ f e i (z ω) = y ω) := by
    simp only [L,s,slice,truth_iff]
  constructor
  · intro h
    obtain ⟨l,hl,he⟩ := h _ (mem_image_of_mem C (mem_univ (a ω)))
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    have hx : ρ (a ω) i ≠ ρ (a ω) i ∨ (j ω = i ∧ f (a ω) i (z ω) = y ω) :=
      (valid _ _).mp he
    obtain ⟨rfl,hf⟩ := hx.resolve_left (not_not.mpr rfl)
    exact hf
  intro h A hA
  obtain ⟨e,_,rfl⟩ := mem_image.mp hA
  by_cases he : a ω = e
  · subst e
    exact ⟨L _ (j ω),mem_image_of_mem _ (mem_univ _),
      (valid _ _).mpr (Or.inr ⟨rfl,h⟩)⟩
  have hex : ∃ i, ρ (a ω) i ≠ ρ e i := by
    by_contra! h'
    exact he (hin (funext h'))
  obtain ⟨i,hi⟩ := hex
  exact ⟨L e i,mem_image_of_mem _ (mem_univ _),(valid e i).mpr (Or.inl hi)⟩

end
end Typical.Circuit
