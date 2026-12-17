import PivotForest
import RootFar

/-!
# A component touching prescribed sites has no free initial choice
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {e : Fin n → Fin m}

def far (C : Host n) (P Z : Finset (Fin n)) (D : ℕ) :=
  ∀ x ∈ P, ∀ y ∈ Z, y ∉ reach C x (D+D)

theorem far.sub (ht : far C P Z D) (ha : A ⊆ C) :
    far A (P ∩ vertices A) Z D :=
  fun x hx y hy he => ht x (mem_inter.mp hx).1 y hy (sub_reach ha x _ he)

theorem near_root (hc : Whole C) (hs : separated C P D) (hp : P ⊆ vertices C)
    (hf : far C P Z D) (ht : ¬Disjoint (vertices C) Z) :
    D * P.card ≤ (vertices C).card := by
  obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp ht
  have hd : ∀ x ∈ P, D ≤ (reach C x D).card := by
    intro x hx
    rcases grow hc (hp hx) D with he|hi
    · have h₀ : y ∈ reach C x D := he ▸ hy
      exact (hf _ hx y hz (reach_extend h₀ (self_reach C y D))).elim
    omega
  have hu : P.biUnion (fun x => reach C x D) ⊆ vertices C :=
    biUnion_subset.mpr fun _ hx => reach_in (hp hx) _
  have hh := card_le_card hu
  rw [card_biUnion (apart_balls hs)] at hh
  have hl := (sum_le_sum hd).trans hh
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at hl
  exact hl

def locked (C : Host n) (Z : Finset (Fin n)) (a : ℝ) :=
  ∀ B ⊆ C, B.Nonempty → a * B.card +
    (if Disjoint (vertices B) Z then (1:ℝ) else 0) ≤ (vertices B \ Z).card

structure Budget (C : Host n) (Z : Finset (Fin n)) (c : ℕ) : Prop where
  bound : c ≤ (vertices C \ Z).card
  density : ∀ a : ℝ, locked C Z a → a*C.card + c ≤ (vertices C \ Z).card
  maps : ∀ {m Δ : ℕ} {J : Host m} {R : Finset (Fin n → Fin m)}
    (z : Fin m) (e : Fin n → Fin m), J ⊆ pairs m → Deg J Δ →
    (∀ f ∈ R, respects C J f) → (∀ f ∈ R, ∀ x ∈ Z, f x = e x) →
    (traces z (vertices C) R).card ≤ countCap m Δ c (vertices C).card
  gap : ∀ {D : ℕ} {P : Finset (Fin n)}, separated C P D → P ⊆ vertices C →
    far C P Z D → D * P.card ≤ D*c + (vertices C).card

theorem initial (hc : Whole C)
    (ht : ¬Disjoint (vertices C) Z) : Budget C Z 0 := by
  refine ⟨Nat.zero_le _,fun a h => ?_,?_,fun hs hp hf => ?_⟩
  · simpa [ht] using h C Subset.rfl hc.1
  · intro m Δ J R z e hj hd hr he
    obtain ⟨v,hv,hz⟩ := not_disjoint_iff.mp ht
    have h := (hc.grow z hj hd hr
      (singleton_subset_iff.mpr hv) (singleton_nonempty _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))
    simp only [countCap,pow_zero]
    exact h.trans (Nat.mul_le_mul_right _ (traces_pinned z (fun f hF => he _ hF _ hz)))
  simpa using near_root hc hs hp hf ht

theorem outside (hc : Whole C) (hg : C ⊆ pairs n)
    (ht : Disjoint (vertices C) Z) : Budget C Z 1 := by
  refine ⟨?_,fun a h => ?_,?_,fun hs hp _ => ?_⟩
  · rw [sdiff_eq_self_of_disjoint ht]
    exact le_trans (by decide) (vertex_two hc.1 hg)
  · simpa [ht] using h C Subset.rfl hc.1
  · intro m Δ J R z _ hj hd hr _
    exact ((Parts.one hc).count z hg hj hd hr).1
  simpa using whole_sep hc hs hp

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
