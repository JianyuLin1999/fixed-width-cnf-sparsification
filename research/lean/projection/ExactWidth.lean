import DeviceBounds
import BlockObstruction

/-!
# A semantic calculus for exactly uniform positive inputs
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

def Uniform (k : ℕ) (P : Finset V → Prop) :=
  ∀ Z, P Z ↔ ∀ U ⊆ Z, U.card = k → P U

def Appears (k : ℕ) (P : Finset V → Prop) :=
  ∀ v, ∃ U, v ∈ U ∧ U.card = k ∧ ¬ P U

variable {P Q : Finset V → Prop}

theorem Uniform.mono (h : Uniform k P) {U Z : Finset V} (hs : U ⊆ Z) (hz : P Z) : P U :=
  (h U).mpr fun _ he => (h Z).mp hz _ (he.trans hs)

theorem Uniform.and (h : Uniform k P) (g : Uniform k Q) :
    Uniform k (fun Z => P Z ∧ Q Z) := by
  intro Z
  exact ⟨fun h₁ _ hs _ => ⟨h.mono hs h₁.1,g.mono hs h₁.2⟩,
    fun h₁ => ⟨(h _).mpr fun U hu he => (h₁ U hu he).1,(g _).mpr fun U hu he => (h₁ U hu he).2⟩⟩

theorem Uniform.all {T : I → Finset V → Prop} (h : ∀ i, Uniform k (T i)) :
    Uniform k (fun Z => ∀ i, T i Z) := by
  intro Z
  exact ⟨fun h₁ _ hs _ i => (h i).mono hs (h₁ i),
    fun h₁ i => (h i _).mpr fun U hu he => h₁ U hu he i⟩

theorem uniform_clause {S : Finset V} (hs : S.card = k) :
    Uniform k (fun Z => ¬ S ⊆ Z) := by
  intro Z
  exact ⟨fun h _ h' _ he => h (he.trans h'),fun h he => h S he hs Subset.rfl⟩

theorem uniform_size (V : Type) (k : ℕ) :
    Uniform k (fun Z : Finset V => Z.card < k) := by
  intro Z
  refine ⟨fun h _ h' _ => (card_le_card h').trans_lt h,fun h => ?_⟩
  by_contra! he
  obtain ⟨U,_,hu,hc⟩ := exists_subsuperset_card_eq (empty_subset Z) (by simp : (∅ : Finset V).card ≤ k) he
  exact (h U hu hc).ne hc

def restrict [Fintype V] (f : V → W) (Z : Finset W) :=
  univ.filter (fun i => f i ∈ Z)

@[simp] theorem restrict_iff [Fintype V] {f : V → W} {Z : Finset W} {i : V} :
    i ∈ restrict f Z ↔ f i ∈ Z := by simp [restrict]

theorem restrict_subset [Fintype V] {f : V → W} {Z : Finset W} {U : Finset V} :
    U ⊆ restrict f Z ↔ U.image f ⊆ Z := by
  simp [subset_iff]

theorem restrict_image [Fintype V] {f : V → W} (hf : Function.Injective f) (U : Finset V) :
    restrict f (U.image f) = U := by ext; simp [hf.eq_iff]

theorem Uniform.restrict [Fintype V] (h : Uniform k P) {f : V → W} (hf : Function.Injective f) :
    Uniform k (fun Z => P (Cube.restrict f Z)) := by
  intro Z
  constructor
  · intro hz U hu _
    exact h.mono (fun _ hi => restrict_iff.mpr (hu (restrict_iff.mp hi))) hz
  intro hh
  apply (h _).mpr
  intro U hu he
  have ht := hh _ (restrict_subset.mp hu) ((card_image_of_injective U hf).trans he)
  simpa only [restrict_image hf] using ht

theorem Appears.push [Fintype V] (h : Appears k P) {f : V → W} (hf : Function.Injective f)
    {Q : Finset W → Prop} (hq : ∀ Z, Q Z → P (restrict f Z)) (v : V) :
    ∃ U, f v ∈ U ∧ U.card = k ∧ ¬ Q U := by
  obtain ⟨U,hu,he,h'⟩ := h v
  exact ⟨U.image f,mem_image_of_mem _ hu,(card_image_of_injective _ hf).trans he,fun hh =>
    h' (by simpa only [restrict_image hf] using hq _ hh)⟩

end
end Robust.Cube
