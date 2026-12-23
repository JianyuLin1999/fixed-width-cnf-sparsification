import SoftPaint

/-!
# Partitioning every family of pair codegree at most two
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem colorable (hp : PairCap H) (hr : ∀ E ∈ H, E.card ≤ r) :
    ∃ f, Colored H f r := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hs : ∃ E ∈ H, E.card ≤ tower (startAt r)
    · obtain ⟨E,he,hs⟩ := hs
      obtain ⟨f,hf⟩ := ih (H.erase E) (erase_ssubset he) (hp.sub (erase_subset ..))
        (fun _ h => hr _ (mem_erase.mp h).2)
      have := extend_color hf (hp.sub (erase_subset ..)) (notMem_erase _ _) hs
      rwa [insert_erase he] at this
    push Not at hs
    refine ⟨fun E => height E.card - startAt r - 1,?_⟩
    intro E he
    exact ⟨long_color (hr _ he) (hs _ he),index_bound _ _,
      fun F hf h _ => long_size (hs _ he) (hs _ hf) h⟩

def color (H : Graph V) (f : Finset V → ℕ) (j : ℕ) := H.filter fun E => f E = j

theorem Colored.band {f : Finset V → ℕ} (hf : Colored H f r) (j : ℕ) :
    Band (color H f j) j := by
  intro E he F hF hm
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hF
  exact ⟨(hf E h₁).2.2 F h₃ (h₂.trans h₄.symm) hm,h₄ ▸ (hf F h₃).2.1⟩

theorem pointwise (hp : PairCap H) (hr : ∀ E ∈ H, E.card ≤ r) (hb : Based H W)
    (hq : 0 < q) :
    ∃ f, Colored H f r ∧ ∀ j : ℕ, ∀ a : ℝ, 96*q ≤ a → a ≤ 1 →
      Pass (color H f j) W q a (1/(1+overhead j)) := by
  obtain ⟨f,hf⟩ := colorable hp hr
  exact ⟨f,hf,fun j _ ha hu => (hf.band j).pass (fun _ he => hb _ (mem_filter.mp he).1)
    (hp.sub (filter_subset ..)) hq ha hu⟩

end
end Flagship.Containers.Routing.Soft.Families
