import SoftSum

/-!
# A universal budget for rank-bounded families
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

/-- Fractional combinations covering all edges with total cost at most b. -/
def Funded (H : Graph V) (W : Finset V) (q b : ℝ) : Prop :=
  ∃ (J : Type) (I : Finset J) (o : J → Offer V),
    (∀ j ∈ I, (o j).valid H W q) ∧ (∀ E ∈ H, 1 ≤ paid I o E) ∧ budget I o ≤ b

/-- Universal budget at pair codegree at most two. -/
def Enough (r : ℕ) (q b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ {V : Type} [DecidableEq V] (H : Graph V) (W : Finset V),
    Based H W → PairCap H → (∀ E ∈ H, E.card ≤ r) → Funded H W q b

def worst (r : ℕ) (q : ℝ) := sInf {b | Enough r q b}

def mainTerm (r : ℕ) := (height r:ℝ) - height (height r)

theorem upper (r : ℕ) (hq : 0 < q) (hu : 96*q ≤ 1) :
    Enough r q (mainTerm r+39) := by
  have hm : (height (height r):ℝ) ≤ height r := Nat.cast_le.mpr (height_le_self _)
  refine ⟨by unfold mainTerm;linarith,?_⟩
  intro V d H W hb hp hr
  obtain ⟨f,hf,h⟩ := pointwise hp hr hb hq
  refine ⟨ℕ,range (colors r),partOffer H f,?_,fun E he => (full_payment hf he).ge,
    cost_bound H f r⟩
  intro j _
  have h₁ := positive_error j
  exact ⟨filter_subset ..,show 0 ≤ 1+overhead j by positivity,
    show 0 < 1/(1+overhead j) by positivity,
    q,1,1/(1+overhead j),le_rfl,by linarith,by norm_num,le_rfl,le_rfl,h j 1 hu le_rfl⟩

theorem Enough.test (h : Enough r q b) (hq : 0 < q)
    (hw : W.Nonempty) (hb : Based H W) (hp : PairCap H)
    (hr : ∀ E ∈ H, E.card ≤ r) (hh : Hard H W q n) :
    (n:ℝ) ≤ b+2 := by
  obtain ⟨J,I,o,h₁,h₂,h₃⟩ := h.2 H W hb hp hr
  exact (hh.cost hq hw h₁ h₂).trans (by linarith)

end
end Flagship.Containers.Routing.Soft.Families
