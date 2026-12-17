import PivotPull

/-!
# Integral cover cost when the unused vertices must support a clique factor
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def admitted (G : Host n) (d : ℕ) (J : Host m) :=
  (pairs n).powerset.filter fun F =>
    ∃ W, available G d W ∧ W.card = m ∧ ∃ f : Fin n → Fin m, Set.InjOn f W ∧ F = pull W J f

theorem mem_admitted (hw : available G d W) (hc : W.card = m) (hi : Set.InjOn f W) (J : Host m) :
    pull W J f ∈ admitted G d J := by
  exact mem_filter.mpr ⟨mem_powerset.mpr (pull_props (show
    pull W J f ⊆ pull W J f from Subset.rfl)).1,W,hw,hc,f,hi,rfl⟩

theorem valid_tests {L : Finset (Host n)}
    (hl : Fragments.Covers L (admitted G d J)) (ho : One J ρ) :
    Valid L ∧ ∀ C ∈ L, One C ρ := by
  constructor
  · intro C hc
    obtain ⟨hn,F,hf,hs⟩ := hl.2 C hc
    exact ⟨hn,hs.trans (mem_powerset.mp (mem_filter.mp hf).1)⟩
  intro C hc
  obtain ⟨_,F,hf,hs⟩ := hl.2 C hc
  obtain ⟨W,_,_,f,hi,rfl⟩ := (mem_filter.mp hf).2
  exact pull_one hi hs ho

/-- The deterministic price lemma. No random-graph assumptions occur here.
The two abundance hypotheses are proportions of sets of specified cardinality. -/
theorem integral_price (hp : Parameters n d Δ D b ρ α η)
    (hx : 0 < m) (hm : m + t*d = n) (hm' : 2*m ≤ n)
    (ha : abundant G d (n%d)) (hs : fits d b m s) (hu : abundant G d s)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (ho : One J ρ) :
    Heavy (rate n (α+2*η)) m (admitted G d J) := by
  intro L hl
  obtain ⟨hv,hl'⟩ := valid_tests hl ho
  by_contra! he
  obtain ⟨W,hW,hc,f,hi,hf⟩ := escape hp hx hm hm' ha hs hu hj hd hv hl' he.le
  obtain ⟨C,hC,h⟩ := hl.1 _ (mem_admitted hW hc hi J)
  obtain ⟨_,hs',hr⟩ := pull_props h
  exact hf C hC hs' hr

end
end Flagship.Containers.Routing.Universality.Pivot
