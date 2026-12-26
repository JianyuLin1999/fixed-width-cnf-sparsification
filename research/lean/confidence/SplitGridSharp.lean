import SplitGridIndependent

/-!
# Complete bipartite components attain the complement-budget bounds
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

/-- Disjoint copies of K_{k,k}, one for each index in Fin m. -/
def oppositeSide (x y : Fin m × Bool × Fin k) : Prop :=
  x.1 = y.1 ∧ x.2.1 ≠ y.2.1

def chosenSide (k : ℕ) (b : Fin m → Bool) : Finset (Fin m × Bool × Fin k) :=
  univ.filter fun x => x.2.1 = b x.1

@[simp] theorem chosenSide_mem {x : Fin m × Bool × Fin k} {b : Fin m → Bool} :
    x ∈ chosenSide k b ↔ x.2.1 = b x.1 := by simp [chosenSide]

theorem chosenSide_inj (hk : 0 < k) :
    Injective (chosenSide (m:=m) k) := by
  intro b c he
  funext i
  have hx : (i,b i,⟨0,hk⟩) ∈ chosenSide k b := chosenSide_mem.mpr rfl
  exact chosenSide_mem.mp (he ▸ hx)

theorem chosenSide_card (k : ℕ) (b : Fin m → Bool) :
    (univ \ chosenSide k b).card = m*k := by
  let g : Fin m × Fin k → Fin m × Bool × Fin k :=
    fun p => (p.1,!(b p.1),p.2)
  have hj : Injective g := by
    intro p q hp
    exact Prod.ext (congrArg (fun y : Fin m × Bool × Fin k => y.1) hp) (congrArg (fun y => y.2.2) hp)
  have he : univ \ chosenSide k b = univ.image g := by
    ext ⟨i,a,j⟩
    simp only [mem_sdiff, mem_univ, chosenSide_mem, true_and, mem_image]
    constructor
    · intro ha
      refine ⟨(i,j),?_⟩
      simp [g]
      cases h : b i <;> cases a <;> simp_all
    · rintro ⟨⟨i',j'⟩,hh⟩
      simp only [g, Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      simp
  rw [he,card_image_of_injective _ hj,card_univ]
  simp

theorem chosenSide_dom (b : Fin m → Bool) (x : Fin m × Bool × Fin k)
    (hx : x ∉ chosenSide k b) :
    k ≤ ((chosenSide k b).filter (oppositeSide x)).card := by
  let g : Fin k → Fin m × Bool × Fin k := fun i => (x.1,b x.1,i)
  have hj : Injective g := fun _ _ he => congrArg (fun z => z.2.2) he
  have hs : univ.image g ⊆ (chosenSide k b).filter (oppositeSide x) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨chosenSide_mem.mpr rfl,rfl,fun hh => hx (chosenSide_mem.mpr hh)⟩
  have he := card_le_card hs
  rwa [card_image_of_injective _ hj,card_univ,Fintype.card_fin] at he

theorem dominating_sharp (hk : 0 < k) (d : ℕ) :
    ∃ D : Finset (Finset (Fin (d/k) × Bool × Fin k)),
    DominatingIndependent univ oppositeSide k d D ∧ D.card = 2^(d/k) := by
  refine ⟨univ.image (chosenSide k),⟨fun _ _ => subset_univ _,?_,?_,?_⟩,?_⟩
  · intro X hx v hv u hu he
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact he.2 ((chosenSide_mem.mp hv).trans
      ((congrArg b he.1).trans (chosenSide_mem.mp hu).symm))
  · intro X hx v hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact chosenSide_dom b v (mem_sdiff.mp hv).2
  · intro X hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    rw [chosenSide_card]
    exact Nat.div_mul_le_self _ _
  rw [card_image_of_injective _ (chosenSide_inj hk),card_univ,Fintype.card_fun]
  simp

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
