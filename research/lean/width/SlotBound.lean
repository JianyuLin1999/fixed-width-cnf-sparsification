import LocalScale
import Challenge
import Rescue

/-!
# Good template bound

The only geometric assumptions are local to one slot. In particular no
mixing, entropy loss, independence or size assumption on the accepted set
is part of the interface.
-/

open Finset
open scoped Classical
noncomputable section

namespace Flagship
open Challenge Restore

variable {I A P X U Ω : Type*}
  [DecidableEq I] [DecidableEq A] [DecidableEq P]
  [Fintype I] [Fintype A] [Fintype P] [Fintype U] [Fintype Ω]
  [Nonempty A] [Nonempty U] [Nonempty Ω]

def hitRate (sample : A → Ω → Finset P) (T : Finset P → Prop) (a : A) : ℝ :=
  (∑ o, ind (T (sample a o))) / Fintype.card Ω

def internalRate (Z : A → Set P) (sample : A → Ω → Finset P)
    (M : Finset P → Finset P) (a : A) : ℝ :=
  (∑ o, localHit Z (M (sample a o)) a) / Fintype.card Ω

def price (k : ℕ) : ℝ := 2 / (2:ℝ)^(2*k)

/-- The three local estimates of the polynomial sampler. The domain U
contains full challenges and Ω the independent on-graph choices. -/
structure Sampler (k : ℕ) (Z : A → Set P)
    (draw : U → Finset P) (sample : A → Ω → Finset P) : Prop where
  full : ∀ u, (draw u).card = k
  onGraph : ∀ a o, ↑(sample a o) ⊆ Z a
  pointwise : ∀ p, ∑ a, point Z p a ≤ price k * Fintype.card A
  internal : ∀ M : Finset P → Finset P, (∀ Y, (M Y).card ≤ k) →
    (∀ Y, Disjoint (M Y) Y) →
    ∑ a, internalRate Z sample M a ≤ price k * k * Fintype.card A
  variance : ∀ T : Finset P → Prop,
    let ρ := deletedDensity draw k T
    ∑ a, (hitRate sample T a - ρ)^2 ≤ (2 * (k:ℝ) * ρ / (2:ℝ)^k) * Fintype.card A

def Sat (G : Formula X) (b : X → Bool) : Prop :=
  ∀ c ∈ G, ∃ l ∈ c, b l.1 = l.2

def Words (E : I × P ↪ X) (Z : A → Set P) (G : Formula X) : Finset (I → A) :=
  univ.filter fun w => Sat G (truth (zeros E Z w))

def Free (E : I × P ↪ X) (draw : U → Finset P) (G : Formula X) (i : I) : Prop :=
  ∑ u, ind (positives (slot E i) (draw u) ∈ G) ≤ Fintype.card U / (4:ℝ)

def Illegal (E : I × P ↪ X) (draw : U → Finset P) (F : Formula X) (i : I) : Prop :=
  Fintype.card U / (2:ℝ) ≤ ∑ u, ind (positives (slot E i) (draw u) ∈ F)

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P] [Nonempty U] in
theorem violates (E : I × P ↪ X) (draw : U → Finset P) (F G : Formula X)
    (i : I) (illegal : Illegal E draw F i)
    (sound : ∀ b, Sat G b → Sat F b) (B : Set X) :
    Fintype.card U / (2:ℝ) ≤
      ∑ u, ind (Test G (patch B (slot E i) (draw u))) := by
  apply le_trans illegal
  apply sum_le_sum
  intro u _
  by_cases h : positives (slot E i) (draw u) ∈ F
  · have ht : Test G (patch B (slot E i) (draw u)) := by
      apply (test_iff _ _).mpr
      intro hs
      obtain ⟨l,hl,he⟩ := sound _ hs _ h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      exact (false_iff _ _ _).mpr
        ⟨fun _ => rfl,fun _ => Or.inr ⟨p,hp,rfl⟩⟩ he
    simp [ind,h,ht]
  · rw [show ind (positives (slot E i) (draw u) ∈ F) = 0 by simp [ind,h]]
    exact nonneg _

/-- Equation (6). The fixed slots are sets of zeros in the original
assignment, so the width hypothesis never has to be transferred across
a change of formula. -/
theorem slot_bound {k : ℕ} (hk : 2000 ≤ k) (Z : A → Set P)
    (draw : U → Finset P) (sample : A → Ω → Finset P)
    (geom : Sampler k Z draw sample)
    (E : I × P ↪ X) (F G : Formula X)
    (width : ∀ c ∈ G, c.card ≤ k) (sound : ∀ b, Sat G b → Sat F b)
    (good : Finset I) (many : Fintype.card I ≤ 8 * good.card)
    (illegal : ∀ i ∈ good, Illegal E draw F i) (free : ∀ i ∈ good, Free E draw G i) :
    density (Words E Z G) ≤ cutoff k (Fintype.card I) := by
  by_contra! heavy
  obtain ⟨_,S,x,rst⟩ := restore _ good k many heavy
  obtain ⟨i,hg,hi⟩ := rst.survives
  let T := fun Y => Test G (patch (fixed E Z S x) (slot E i) Y)
  let ρ := deletedDensity draw k T
  have hk' : 0 < k := by omega
  have hmin : 1/(4*(k:ℝ)) ≤ ρ := density_lower G _ _ draw hk' geom.full width
    (violates E draw F G i (illegal i hg) sound _) (free i hg)
  have hρ : 0 ≤ ρ := le_trans (by positivity) hmin
  choose M L hM hdis hL other rescue using lists E Z G k width S x i
  let W := fiber (Words E Z G) S x
  have hw : W.Nonempty := ⟨x,rst.representative⟩
  let queries := fun o a => L (sample a o)
  have main : ∀ w ∈ W, hitRate sample T (w i) ≤ internalRate Z sample M (w i) +
      (∑ o, ∑ z ∈ queries o (w i), point Z z.2 (w z.1)) / Fintype.card Ω := by
    intro w hw'
    obtain ⟨hmem,agree⟩ := mem_fiber.mp hw'
    have acc : ¬ Test G (zeros E Z w) := by
      rw [test_iff]
      exact not_not.mpr (mem_filter.mp hmem).2
    unfold hitRate internalRate
    rw [← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun o _ => rescue (sample (w i) o) w agree acc (geom.onGraph _ _)
  have h := Rescue.necessary hw rst.flat (factor_pos _).le hi queries k
    (fun o a => hL (sample a o)) (fun o a => other (sample a o))
    (point Z) (fun _ _ => nonneg _) (price k) (by unfold price; positivity)
    geom.pointwise (hitRate sample T) (internalRate Z sample M)
    (fun _ => div_nonneg (sum_nonneg fun _ _ => nonneg _) (by positivity))
    (geom.internal M hM hdis) main ρ hρ _ (geom.variance T)
  exact (local_scale hρ hmin hk).not_ge h

end Flagship
