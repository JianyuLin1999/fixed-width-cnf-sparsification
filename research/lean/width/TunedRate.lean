import Rate
import TunedScale

/-!
# Block dimensions and the charged clauses at independent width and dimension
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}


def height (k d : ℕ) : ℕ := k * 2 ^ (5*d)
def size (k d m : ℕ) : ℕ := m * height k d
def capacity (k d : ℕ) : ℝ := (min k d : ℕ) * (d:ℝ)
def epsilon (a : ℝ) (k d : ℕ) : ℝ := a * capacity k d / (2 * height k d)
def threshold (k d m : ℕ) : ℝ :=
  (m:ℝ) * ((2:ℝ)^(100*k))⁻¹ * ((height k d : ℝ) / k)^k
def pieceMass (a : ℝ) (k d m : ℕ) : ℝ := (2:ℝ)^(-(a * m * capacity k d))

theorem height_pos (hk : 0 < k) (d : ℕ) : 0 < height k d := by unfold height; positivity

def internal (k d m : ℕ) (c : Clause (size k d m)) : Prop :=
  ∃ i : Fin m, ∀ l ∈ c,
    ((finProdFinEquiv (m := m) (n := height k d)).symm l.1).1 = i

def charged (k d m : ℕ) (G : CNF (size k d m)) : CNF (size k d m) :=
  G.filter fun c => c.card = k ∧ (∀ l ∈ c, l.2 = true) ∧ internal k d m c

def OnePiece (a : ℝ) (k d m : ℕ) (F : CNF (size k d m)) (μ : Law (size k d m)) : Prop :=
  μ.mass (sol F) = 1 ∧
  ∀ G : CNF (size k d m), width k G → sol G ⊆ sol F →
    ((charged k d m G).card : ℝ) ≤ threshold k d m →
    μ.mass (sol G) ≤ pieceMass a k d m

def liftLit (k d : ℕ) (i : Fin m) :
    Fin (height k d) × Bool ↪ Fin (size k d m) × Bool where
  toFun l := (finProdFinEquiv (i, l.1), l.2)
  inj' := by
    rintro ⟨v, b⟩ ⟨u, b'⟩ h
    have hv : (i, v) = (i, u) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hb : b = b' := congrArg (fun q : Fin (size k d m) × Bool => q.2) h
    exact Prod.ext (congrArg Prod.snd hv) hb

def copies (k d m : ℕ) (H : CNF (height k d)) : CNF (size k d m) :=
  univ.biUnion fun i : Fin m => H.image fun c => c.map (liftLit k d i)

theorem sol_copies (H : CNF (height k d)) (x : Assignment (size k d m)) :
    x ∈ sol (copies k d m H) ↔
      ∀ i : Fin m, (fun v => x (finProdFinEquiv (i, v))) ∈ sol H := by
  constructor
  · intro hx i c hc
    have hm : c.map (liftLit k d i) ∈ copies k d m H :=
      mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hc⟩
    obtain ⟨l, hl, he⟩ := hx _ hm
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hl
    exact ⟨p, hp, he⟩
  · intro h c hc
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    obtain ⟨c', hd, rfl⟩ := mem_image.mp hi
    obtain ⟨p, hp, he⟩ := h i c' hd
    exact ⟨liftLit k d i p, mem_map.mpr ⟨p, hp, rfl⟩, he⟩

theorem positive_copies {H : CNF (height k d)} (hh : positiveInput k H) (m : ℕ) :
    positiveInput k (copies k d m H) := by
  constructor
  · intro c hc
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    obtain ⟨c', hd, rfl⟩ := mem_image.mp hi
    refine ⟨(card_map _).trans (hh.1 c' hd).1, ?_⟩
    intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hl
    exact (hh.1 c' hd).2 p hp
  · intro v
    obtain ⟨⟨i, u⟩, rfl⟩ :=
      (finProdFinEquiv (m := m) (n := height k d)).surjective v
    obtain ⟨c, hc, hu⟩ := hh.2 u
    refine ⟨c.map (liftLit k d i), mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hc⟩, ?_⟩
    exact mem_map.mpr ⟨(u, true), hu, rfl⟩

/-- Tautologies can be discarded before checking the one-piece hypothesis.
Repetitions are absent by the finite-set representation. -/
theorem onePiece_of_proper {a : ℝ} {F : CNF (size k d m)} {μ : Law (size k d m)}
    (full : μ.mass (sol F) = 1)
    (h : ∀ G : CNF (size k d m), proper G → width k G → sol G ⊆ sol F →
      ((charged k d m G).card : ℝ) ≤ threshold k d m → μ.mass (sol G) ≤ pieceMass a k d m) :
    OnePiece a k d m F μ := by
  refine ⟨full, ?_⟩
  intro G hw hs hc
  have hsub : charged k d m (normalize G) ⊆ charged k d m G := by
    intro c hmem
    obtain ⟨hg, ht⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1, ht⟩
  rw [← sol_normalize G] at hs ⊢
  exact h _ (fun _ hmem => (mem_filter.mp hmem).2)
    (fun _ hmem => hw _ (mem_filter.mp hmem).1) hs
    ((Nat.cast_le.mpr (card_le_card hsub)).trans hc)

variable {Ω : Type*} {V : Finset Ω}

theorem onePiece_of_samples {a : ℝ} {F : CNF (size k d m)}
    (hne : V.Nonempty) (read : Ω → Assignment (size k d m))
    (legal : ∀ w ∈ V, read w ∈ sol F)
    (bound : ∀ G : CNF (size k d m), proper G → width k G → sol G ⊆ sol F →
      ((charged k d m G).card : ℝ) ≤ threshold k d m →
      ((V.filter fun w => read w ∈ sol G).card : ℝ) / V.card ≤ pieceMass a k d m) :
    OnePiece a k d m F (sampleLaw hne read) := by
  apply onePiece_of_proper
  · rw [sampleLaw_mass, filter_eq_self.mpr legal]
    exact div_self (by exact_mod_cast (card_pos.mpr hne).ne')
  · intro G hp hw hs hc
    rw [sampleLaw_mass]
    exact bound G hp hw hs hc


end
end Flagship.Tuned
