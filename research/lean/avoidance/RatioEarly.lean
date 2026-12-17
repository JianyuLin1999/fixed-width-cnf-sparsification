import RatioLocal

/-!
# Passing all sufficiently suppressed constraints to the next rank
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def score (H : Graph V) (W : Finset V) (t p : ℝ) (X : Finset V) :=
  value H W t (p/4) X

def debt (H : Graph V) (W : Finset V) (t p : ℝ) (X : Finset V) :=
  lossAt H W t (p/4) X

def low (H : Graph V) (W X : Finset V) (t p : ℝ) (s : ℕ) : Graph V :=
  W.powerset.filter fun E =>
    E.Nonempty ∧ E.card ≤ s ∧ (∃ F ∈ H, E ⊆ F) ∧
    score H W t p (X ∪ E) < (1/4:ℝ)^E.card * score H W t p X

theorem low_rank (H : Graph V) (W X : Finset V) (t p : ℝ) (s : ℕ) :
    ranked (low H W X t p s) W s := by
  intro E he
  obtain ⟨hw,hn,hs,_⟩ := mem_filter.mp he
  exact ⟨hn,mem_powerset.mp hw,hs⟩

theorem inherit_score (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hx : Legal H X) (W : Finset V) (s : ℕ) :
    score H W t p X ≤ score (low H W X t p s) W t p ∅ := by
  obtain ⟨K,ha,he⟩ := attained H W X t (p/4)
  have h : Allows (low H W X t p s) W ∅ K := by
    intro Y hy hl E he' hs
    obtain ⟨hw,_,_,_,hc⟩ := mem_filter.mp he'
    rw [empty_union] at hs
    exact hc.not_ge (local_ratio hp ht ht' hu hx ha he (mem_powerset.mp hw) (hl.mono hs))
  exact he.symm.le.trans (lower h _ _)

theorem inherit_debt (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hx : Legal H X) (W : Finset V) (s : ℕ) :
    debt (low H W X t p s) W t p ∅ ≤ debt H W t p X :=
  neg_le_neg (Real.log_le_log (val_pos (by linarith) (by positivity) hx W)
    (inherit_score hp ht ht' hu hx W s))

theorem cover (hx : Legal H X) (hg : Covers A (low H W X t p s)) :
    Covers (remain H (low H W X t p s) X ∪ A) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hu⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨_,he,rfl⟩,sdiff_nonempty.mpr (hx _ he)⟩)
    by_cases hy : Legal (low H W X t p s) F
    · exact ⟨F,mem_union_left _ (mem_filter.mpr ⟨hf,hy⟩),hu.trans sdiff_subset⟩
    obtain ⟨U,hU,hs⟩ : ∃ U ∈ low H W X t p s, U ⊆ F := by simpa [Legal] using hy
    obtain ⟨T,ht,hh⟩ := hg.1 _ hU
    exact ⟨T,mem_union_right _ ht,hh.trans (hs.trans (hu.trans sdiff_subset))⟩
  · intro T hT
    rcases mem_union.mp hT with h|h
    · obtain ⟨⟨E,he,rfl⟩,hn⟩ := lives (mem_filter.mp h).1
      exact ⟨hn,_,he,sdiff_subset⟩
    obtain ⟨hn,S,hs,ht⟩ := hg.2 T h
    obtain ⟨E,he,hh⟩ := (mem_filter.mp hs).2.2.2.1
    exact ⟨hn,_,he,ht.trans hh⟩

end
end Flagship.Containers.Routing.RatioBound
