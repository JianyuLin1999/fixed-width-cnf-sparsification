import AnchorMaps

/-!
# Counting compatible restrictions on one connected component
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

def capAt (Δ : ℕ) (W : Finset (Fin n)) (C : Host n) (ω p : ℝ) : ℝ :=
  (2*(Δ:ℝ)+1)^(vertices C).card * shapeMass (vertices C \ W) C (p/ω^7)

def remote (W : Finset (Fin n)) (e : Fin n → Fin n) (C H : Host n) (o : Fin n) : Prop :=
  ∀ v ∈ vertices C ∩ W, e v ∉ reach H o (2*C.card)

theorem remote.sub (h : remote W e C H o) (hf : F ⊆ C) : remote W e F H o := by
  intro v hv h'
  exact h v (mem_inter.mpr ⟨(biUnion_subset_biUnion_of_subset_left id hf)
    (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩)
    (deeper (Nat.mul_le_mul_left _ (card_le_card hf)) _ _ h')

theorem capAt_nn (hu : 1 ≤ ω) (hp : 0 < p) (Δ : ℕ) (W : Finset (Fin n)) (C : Host n) :
    0 ≤ capAt Δ W C ω p := by
  have : 0 < ω := by linarith
  unfold capAt shapeMass
  positivity

theorem Anchors.one_count (ha : Anchors H G X W e ω p) (hr : R ⊆ permits W e C H)
    (hn : 0 < n) (hp : 0 < p) (hu : 1 ≤ ω)
    (hh : H ⊆ pairs n) (hd : Deg H Δ) (hs : Sufficient H ω p)
    (hg : Disjoint C G) (hc : C ⊆ pairs n) (hw : Whole C) (z : Fin n) :
    ((traces z (vertices C) R).card:ℝ) ≤ capAt Δ W C ω p ∧
    ∀ v ∈ vertices C, ∀ t, remote W e C H t → (∀ f ∈ R, f v = t) →
      (n:ℝ) * (traces z (vertices C) R).card ≤ capAt Δ W C ω p := by
  have h₀ := capAt_nn hu hp Δ W C
  by_cases h : R.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [traces,h₀]
  obtain ⟨f,hf⟩ := h
  obtain ⟨hi,he⟩ := (mem_filter.mp (hr hf)).2
  have h₁ := (Parts.one hw).count z hc hh hd (R:=R)
    (fun _ h => (mem_filter.mp (hr h)).2.2)
  have hw' : 0 < ω := by linarith
  have hn' : 0 < (n:ℝ) := by positivity
  by_cases h' : (vertices C ∩ W).Nonempty
  · obtain ⟨x,hx⟩ := h'
    have hx' := mem_inter.mp hx
    constructor
    · have h₂ := h₁.2 x hx'.1 (e x) fun _ h => (mem_filter.mp (hr h)).2.1.2 _ hx'.2
      rw [countCap,pow_one] at h₂
      have h₃ := ha.density hg (hr hf)
      have h₄ : 1 ≤ shapeMass (vertices C \ W) C (p/ω^7) := by
        rw [shapeMass,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
        exact h₃
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h₄)
      exact_mod_cast Nat.le_of_mul_le_mul_left h₂ hn
    intro v hv t hrem hy
    have h₂ := he.ball (hw.within hc hv hx'.1)
    rw [hi.2 _ hx'.2,hy _ hf] at h₂
    exact (hrem _ hx h₂).elim
  have h₂ : vertices C \ W = vertices C :=
    sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h'))
  have h₃ : pushGraph C f ⊆ H := image_subset_iff.mpr he
  have h₄ := hs _ h₃ (hw.1.image _)
  rw [push_card hi.1.injOn (subset_univ _),push_vertices,card_image_of_injective _ hi.1] at h₄
  have h₅ : (n:ℝ) ≤ shapeMass (vertices C \ W) C (p/ω^7) := by
    rw [h₂,shapeMass,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hu (by decide : 7 ≤ 8)) _) hn'.le).trans h₄
  have h₆ : (countCap n Δ 1 (vertices C).card:ℝ) ≤ capAt Δ W C ω p := by
    unfold countCap capAt
    push_cast
    rw [pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left h₅ (by positivity)
  refine ⟨(Nat.cast_le.mpr h₁.1).trans h₆,?_⟩
  intro v hv t _ hf'
  rw [←Nat.cast_mul]
  exact (Nat.cast_le.mpr (h₁.2 v hv t hf')).trans h₆

end
end Flagship.Containers.Routing.Universality.Pivot
