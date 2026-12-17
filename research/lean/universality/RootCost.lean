import RootNet

/-!
# A minimizing extension of a prescribed set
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

def innerEdges (H : Host n) (S : Finset (Fin n)) : Host n := H.filter (· ⊆ S)

theorem inner_sub (H : Host n) (S : Finset (Fin n)) : innerEdges H S ⊆ H :=
  filter_subset ..

theorem inner_on (H : Host n) (S : Finset (Fin n)) : vertices (innerEdges H S) ⊆ S := by
  intro v hv
  obtain ⟨E,he,h⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp he).2 h

theorem inner_grows (H : Host n) (h : S ⊆ T) : innerEdges H S ⊆ innerEdges H T :=
  fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1, (mem_filter.mp h').2.trans h⟩

def potential (H : Host n) (ω p : ℝ) (S : Finset (Fin n)) :=
  shapeMass S (innerEdges H S) (p / ω^7)

def tightZone (H : Host n) (ω p : ℝ) (S W : Finset (Fin n)) :=
  S ⊆ W ∧ ∀ X, S ⊆ X → potential H ω p W ≤ potential H ω p X

theorem minimize (H : Host n) (ω p : ℝ) (S : Finset (Fin n)) :
    ∃ W, tightZone H ω p S W := by
  let Y := (univ : Finset (Finset (Fin n))).filter (S ⊆ ·)
  have hs : S ∈ Y := mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
  obtain ⟨Z,hz,h⟩ := exists_min_image Y (potential H ω p) ⟨S,hs⟩
  exact ⟨Z,(mem_filter.mp hz).2,fun X hx => h _ (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

theorem potential_mul (hs : S ⊆ T) (H : Host n) (ω p : ℝ) :
    potential H ω p T = potential H ω p S *
      shapeMass (T \ S) (innerEdges H T \ innerEdges H S) (p/ω^7) := by
  unfold potential shapeMass
  conv_lhs => rw [←card_sdiff_add_card_eq_card hs,
    ←card_sdiff_add_card_eq_card (inner_grows H hs),pow_add,pow_add]
  ring

def externalTo (F : Host n) (W : Finset (Fin n)) : Prop := ∀ E ∈ F, ¬ E ⊆ W

def closedZone (H : Host n) (ω p : ℝ) (W : Finset (Fin n)) : Prop :=
  ∀ F ⊆ H, externalTo F W → (ω^7)^F.card ≤ shapeMass (vertices F \ W) F p

theorem tightZone.closed (ht : tightZone H ω p S W)
    (hn : 0 < n) (hu : 1 ≤ ω) (hp : 0 < p) (hp' : p ≤ 1) : closedZone H ω p W := by
  intro F hf he
  have hm := ht.2 (vertices F ∪ W) (ht.1.trans subset_union_right)
  rw [potential_mul (show W ⊆ vertices F ∪ W from subset_union_right),
    union_sdiff_right] at hm
  have hw : 0 < ω := by linarith
  have h₀ : 0 < p / ω^7 := by positivity
  have h₁ : p / ω^7 ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul];exact hp'.trans (one_le_pow₀ hu)
  have h₂ : 0 < potential H ω p W := shapeMass_pos hn h₀ W _
  have h₃ : F ⊆ innerEdges H (vertices F ∪ W) \ innerEdges H W := fun E h =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf h,(supported h).trans subset_union_left⟩,
      fun h' => he E h (mem_filter.mp h').2⟩
  have h₄ := le_of_mul_le_mul_left ((mul_one (potential H ω p W)).le.trans hm) h₂
  unfold shapeMass at *
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h₀.le h₁ (card_le_card h₃)) (by positivity))
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h₅
  exact h₅

end
end Flagship.Containers.Routing.Universality.Pivot
