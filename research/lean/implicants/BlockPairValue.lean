import BlockClassify

/-!
# The full weight for two clauses
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability
variable {L : Graph (Lit V)} {E₁ E₂ R₀ : Finset (Lit V)} {l₁ l₂ : Lit V}

theorem pair_terms (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W) (k : ℕ) :
    primeWeight k {E₁,E₂} W = (E₁ ∩ E₂).card * scalar k +
      (terms₂ E₁ E₂).card * scalar k ^ 2 := by
  have h (R : Finset (Lit V)) (hr : R ∈ terms₁ E₁ E₂) : R.card = 1 := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hr
    exact card_singleton _
  have hd : Disjoint (terms₁ E₁ E₂) (terms₂ E₁ E₂) :=
    disjoint_left.mpr fun R h₁ h₂ => by have := h R h₁;have := two_size h₂; omega
  rw [primeWeight,pair_union he hf hw hw',sum_union hd]
  congr 1
  · have hcard : (terms₁ E₁ E₂).card = (E₁ ∩ E₂).card :=
      card_image_of_injective _ singleton_injective
    rw [←hcard,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun R hr => by rw [h _ hr,pow_one]
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun R hr => by rw [two_size hr]

theorem tally_pair (h₁ : E₁.card = k) (h₂ : E₂.card = k) :
    (terms₂ E₁ E₂).card + pairLoss k E₁ E₂ + k * (E₁ ∩ E₂).card = k^2 := by
  have h := cardinality₂ E₁ E₂
  have ha : (E₁ \ E₂).card + (E₁ ∩ E₂).card = k := (card_sdiff_add_card_inter ..).trans h₁
  have hb : (E₂ \ E₁).card + (E₁ ∩ E₂).card = k := by
    rw [inter_comm,card_sdiff_add_card_inter,h₂]
  have ht : k - (E₁ ∩ E₂).card = (E₁ \ E₂).card := by omega
  have hu : (E₂ \ E₁).card = (E₁ \ E₂).card := by omega
  rw [both_full h₁ h₂,ht,←ha]
  rw [hu] at h
  nlinarith only [h]

theorem exact_price (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W)
    (h₁ : E₁.card = k) (h₂ : E₂.card = k) :
    primeWeight k {E₁,E₂} W + pairLoss k E₁ E₂ * scalar k^2 =
      (1-(1/2:ℝ)^k)^2 + (E₁ ∩ E₂).card * scalar k * (1/2:ℝ)^k := by
  have h : ((terms₂ E₁ E₂).card : ℝ) + pairLoss k E₁ E₂ +
      (k:ℝ) * (E₁ ∩ E₂).card = (k:ℝ)^2 := by exact_mod_cast tally_pair h₁ h₂
  have hh : (1/2:ℝ)^k = 1 - k * scalar k := by linarith only [by_size k]
  rw [pair_terms he hf hw hw',hh]
  linarith only [congrArg (· * scalar k ^ 2) h]

end Stability

end
end Flagship.Containers.Routing.Transversal
