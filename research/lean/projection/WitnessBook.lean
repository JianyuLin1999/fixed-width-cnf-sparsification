import WitnessSlices

/-!
# Counting arbitrary projected unions by total witness assignments
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


open Flagship.Projected Typical
variable [Fintype V] {Y : Type} {A : Y → Type} [∀ i, Fintype (A i)]
  {p τ π δ : ℝ} {S : Finset (Finset V)}

def witnesses (J : Finset Y) (A : Y → Type) [∀ i, Fintype (A i)] :=
  ∑ i ∈ J, 2^Fintype.card (A i)

def book (J : Finset Y) (F : (i : Y) → CNF (V ⊕ A i)) :=
  J.biUnion fun i => univ.image fun b => fiber (split V (A i)).symm b (models (F i))

theorem book_size (J : Finset Y) (F : (i : Y) → CNF (V ⊕ A i)) :
    (book J F).card ≤ witnesses J A := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (by simp)

theorem book_evaluation [DecidableEq (Finset V)] (J : Finset Y) (F : (i : Y) → CNF (V ⊕ A i)) :
    (book J F).biUnion id = J.biUnion fun i => project (F i) := by
  ext Z
  simp [book,project_split]

theorem book_cheap (J : Finset Y) (F : (i : Y) → CNF (V ⊕ A i))
    (h : ∀ i ∈ J, ((exposed (F i)).card:ℝ) ≤ p) : ∀ W ∈ book J F, cheap W p := by
  intro W hw
  obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
  obtain ⟨b,_,rfl⟩ := mem_image.mp hw
  exact ⟨_,project_rules (F i) b,h i hi⟩

variable [DecidableEq (Finset V)]

theorem projected_cost (ht : 0 ≤ τ) (hp : 0 ≤ π) (hs : S.Nonempty)
    (h : ∀ W, cheap W p → Inaccurate τ π S W)
    (J : Finset Y) (F : (i : Y) → CNF (V ⊕ A i))
    (h₁ : 2*witnesses J A*τ < 1-δ) (h₂ : 2*witnesses J A*π ≤ 1)
    (he : (distance (J.biUnion fun i => project (F i)) S:ℝ) ≤ δ*S.card) :
    ∃ i ∈ J, p < ((exposed (F i)).card:ℝ) := by
  by_contra! hn
  exact impossible ht hp hs (fun W hw => h W (book_cheap J F hn W hw)) h₁ h₂
    ⟨book J F,Subset.rfl,book_size J F,by rwa [book_evaluation]⟩

theorem signed_cost (ht : 0 ≤ τ) (hp : 0 ≤ π) (hs : S.Nonempty)
    (h : ∀ W, cheap W p → Inaccurate τ π S W)
    (J : Finset Y) (F : Y → CNF V)
    (h₁ : 2*J.card*τ < 1-δ) (h₂ : 2*J.card*π ≤ 1)
    (he : (distance (J.biUnion fun i => models (F i)) S:ℝ) ≤ δ*S.card) :
    ∃ i ∈ J, p < ((supports (F i)).card:ℝ) := by
  by_contra! hn
  let B := J.image fun i => models (F i)
  have hb : ∀ W ∈ B, Inaccurate τ π S W := by
    intro W hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact h _ ⟨_,controlled (F i),hn i hi⟩
  apply impossible ht hp hs hb h₁ h₂
  have hi : B.biUnion id = J.biUnion fun i => models (F i) := by ext; simp [B]
  exact ⟨B,Subset.rfl,card_image_le,by rwa [hi]⟩

end
end Robust.Explicit
