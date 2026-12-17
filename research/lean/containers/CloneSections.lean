import RoutingTail

/-!
# Cloning vertices without decreasing the price of integral covers
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

def copy (E : Finset V) (a : V → Fin m) := E.image fun v => (v,a v)

def downstairs (D : Finset (V × Fin m)) := D.image Prod.fst

theorem in_copy {a : V → Fin m} {z : V × Fin m} :
    z ∈ copy E a ↔ z.1 ∈ E ∧ a z.1 = z.2 := by
  cases z
  simp [copy]

@[simp] theorem downstairs_copy (a : V → Fin m) (E : Finset V) :
    downstairs (copy E a) = E := by
  simp [downstairs,copy,image_image,Function.comp_def]

theorem from_copy {a : V → Fin m} (h : D ⊆ copy E a) : copy (downstairs D) a = D := by
  ext z
  constructor
  · intro hz
    obtain ⟨h₁,h₂⟩ := in_copy.mp hz
    obtain ⟨w,hw,he⟩ := mem_image.mp h₁
    have : w = z := Prod.ext he (by rw [←(in_copy.mp (h hw)).2, he,h₂])
    rwa [←this]
  · intro h'
    exact in_copy.mpr ⟨mem_image_of_mem Prod.fst h',(in_copy.mp (h h')).2⟩

@[simp] theorem count_copy (a : V → Fin m) (E : Finset V) :
    (copy E a).card = E.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

variable [Fintype V]

def blow (H : Graph V) (m : ℕ) : Graph (V × Fin m) :=
  H.biUnion fun E => (univ : Finset (V → Fin m)).image (copy E)

theorem in_blow : D ∈ blow H m ↔ ∃ E ∈ H, ∃ a : V → Fin m, copy E a = D := by
  simp [blow]

theorem within (h : D ∈ blow H m) (hs : ∀ E ∈ H, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ r) :
    D.Nonempty ∧ D ⊆ W ×ˢ univ ∧ D.card ≤ r := by
  obtain ⟨E,hm,a,rfl⟩ := in_blow.mp h
  obtain ⟨he,hu,hr⟩ := hs E hm
  exact ⟨he.image _, fun z hz => mem_product.mpr ⟨hu (in_copy.mp hz).1,mem_univ _⟩,
    by rwa [count_copy]⟩

theorem blow_legal (D : Finset (V × Fin m)) (hm : 0 < m) :
    Legal (blow H m) D ↔ Legal H (downstairs D) := by
  constructor
  · intro h E he hs
    have hex : ∀ v : V, ∃ i : Fin m, v ∈ E → (v,i) ∈ D := by
      intro v
      by_cases hv : v ∈ E
      · obtain ⟨⟨w,i⟩,hi,rfl⟩ := mem_image.mp (hs hv)
        exact ⟨i, fun _ => hi⟩
      · exact ⟨⟨0,hm⟩,fun h => (hv h).elim⟩
    choose a ha using hex
    exact h _ (in_blow.mpr ⟨E,he,a,rfl⟩) (image_subset_iff.mpr ha)
  · intro h F hf hs
    obtain ⟨E,he,a,rfl⟩ := in_blow.mp hf
    exact h E he (by simpa using (show downstairs (copy E a) ⊆ downstairs D from
      image_subset_image hs))

def project (J : Graph (V × Fin m)) (a : V → Fin m) : Graph V :=
  (J.filter fun D => D ⊆ copy univ a).image downstairs

theorem project_cover (h : Covers J (blow H m)) (a : V → Fin m) :
    Covers (project J a) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := h.1 _ (in_blow.mpr ⟨E,he,a,rfl⟩)
    refine ⟨downstairs F,mem_image_of_mem _ (mem_filter.mpr
      ⟨hf,hs.trans (image_subset_image (subset_univ _))⟩),?_⟩
    simpa using (show downstairs F ⊆ downstairs (copy E a) from image_subset_image hs)
  · intro F hf
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
    obtain ⟨hne,Z,hz,hsub⟩ := h.2 D (mem_filter.mp hd).1
    obtain ⟨E,he,b,rfl⟩ := in_blow.mp hz
    refine ⟨hne.image _,E,he,?_⟩
    simpa using (show downstairs D ⊆ downstairs (copy E b) from image_subset_image hsub)

end
end Flagship.Containers.Routing
