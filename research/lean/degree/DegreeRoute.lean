import DegreeLedger

/-!
# Adaptive processing of dense restrictions and the remaining short edges
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}
variable {cost : Finset V → ℝ} {U Y : Finset V}

theorem Accounts.step (h : Accounts H W m q δ cost) (hc : C ⊆ W) (hs : S ⊆ C)
    (hm : 0 < m) (hd : 0 < δ) (hd' : δ < 4) (hq : 0 < q) (hu : q ≤ 1)
    (hp : ∀ I, P I → Legal H I) (hn : ¬ Ready H q δ S C) :
    Partition P cost (fun _ Y => Y ⊂ C) S C := by
  by_cases h₁ : Ready (smallAt H S m) q (3*δ/4) S C
  · have h₂ := mt (done_of_few hq hu h₁) hn
    push Not at h₂
    obtain ⟨B,hB,hb⟩ := h₂
    exact h.long_step hc hs hd hq hp hB hb
  have h₂ : ∀ I, P I → Legal (smallAt H S m) I :=
    fun I hi E he => hp I hi E (mem_filter.mp he).1
  exact refine_cell h₂ hs (by positivity) (by positivity) h₁ (local_short hm hq hd' H S C)
    (h.short_step hc hs hm hd hq)

theorem Accounts.partition (h : Accounts H W m q δ cost)
    (hm : 0 < m) (hd : 0 < δ) (hd' : δ < 4) (hq : 0 < q) (hu : q ≤ 1)
    (he : Legal H ∅) :
    Partition (Legal H) cost (Ready H q δ) ∅ W :=
  iterate (fun _ _ hi hs => hi.mono hs) he (empty_subset _)
    (fun _ _ _ hs hc hn => h.step hc hs hm hd hd' hq hu (fun _ hi => hi) hn)

variable {ι : Type*} {J : ι → Graph V} {k : ι → ℕ} {x y : ι → ℝ}

/-- The same potential may pay for several constraints, including shared edges. -/
theorem common (h : ∀ i, Accounts (J i) W (k i) (x i) (y i) cost)
    (hm : ∀ i, 0 < k i) (hd : ∀ i, 0 < y i) (hd' : ∀ i, y i < 4)
    (hq : ∀ i, 0 < x i) (hu : ∀ i, x i ≤ 1) (he : ∀ i, Legal (J i) ∅) :
    Partition (fun I => ∀ i, Legal (J i) I) cost
      (fun T C => ∀ i, Ready (J i) (x i) (y i) T C) ∅ W := by
  refine iterate (fun _ _ hi hs i => (hi i).mono hs) he (empty_subset _) ?_
  intro S C _ hs hc hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact (h i).step hc hs (hm i) (hd i) (hd' i) (hq i) (hu i) (fun _ hg => hg i) hi

end
end Flagship.Containers.Routing.Degree
