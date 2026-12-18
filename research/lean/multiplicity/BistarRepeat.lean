import BistarJoin

/-!
# Multiplicativity of the allowed overlap and additivity of the saving
-/
namespace Flagship.Binary.Stars.Repetition
open Finset Function Rate Multiplicity
open scoped Classical
noncomputable section
variable {n m k b t u s r i j : ℕ} {G : CNF n} {A : Assignment n}
variable {F : Fin i → CNF (t*b)} {H : Fin j → CNF (u*b)}
local notation "place" => Multiplicity.pos

theorem merge_ok (hf : Scheme F s) (hg : Scheme H r) {A : Assignment ((t+u)*b)}
    {x : Fin i × Fin j} (ha : A ∈ sol (merge F H x)) : A ∈ sol (blocks (t+u) b) := by
  obtain ⟨h₁,h₂⟩ := merge_test.mp ha
  apply at_most.mpr
  intro v
  refine Fin.addCases ?_ ?_ v
  · intro w
    simpa using at_most.mp (hf.sound _ h₁) w
  intro w
  simpa using at_most.mp (hg.sound _ h₂) w

theorem merge_all (hf : Scheme F s) (hg : Scheme H r) {A : Assignment ((t+u)*b)}
    (ha : A ∈ sol (blocks (t+u) b)) : ∃ x, A ∈ sol (merge F H x) := by
  have h₁ : A ∘ extend (Fin.castAdd u) ∈ covered F := hf.exact_cover.symm ▸ inside _ ha
  have h₂ : A ∘ extend (Fin.natAdd t) ∈ covered H := hg.exact_cover.symm ▸ inside _ ha
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  exact ⟨(i,j),merge_test.mpr ⟨hi,hj⟩⟩

theorem combine {x y : ℝ} (hx : 0 ≤ x)
    (h : x ∈ prices t b s) (h' : y ∈ prices u b r) : x*y ∈ prices (t+u) b (s+r) := by
  obtain ⟨i,F,hf,hF⟩ := h
  obtain ⟨j,H,hg,hG⟩ := h'
  let e := (Fintype.equivFin (Fin i × Fin j)).symm
  let C := merge F H ∘ e
  refine ⟨_,C,⟨?_,?_,?_⟩,fun A => ?_⟩
  · ext A
    constructor
    · rintro ⟨v,hv⟩
      exact merge_ok hf hg hv
    intro ha
    obtain ⟨q,hq⟩ := merge_all hf hg ha
    obtain ⟨v,rfl⟩ := e.surjective q
    exact ⟨v,hq⟩
  · intro v c hc
    rcases mem_union.mp hc with h₁|h₂
    · exact onBits_width _ (hf.narrow _) _ h₁
    exact onBits_width _ (hg.narrow _) _ h₂
  · intro v
    refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
    have hh (m n : ℕ) (z : Fin n → Fin m) (B : CNF n) : (onBits z B).card ≤ B.card :=
      card_image_le
    have h₁ := hh _ _ (extend (b:=b) (Fin.castAdd u)) (F (e v).1)
    have h₂ := hh _ _ (extend (b:=b) (Fin.natAdd t)) (H (e v).2)
    have h₃ := hf.budget (e v).1
    have h₄ := hg.budget (e v).2
    have := add_mul t u b
    omega
  let P := A ∘ extend (b:=b) (Fin.castAdd (n:=t) u)
  let Q := A ∘ extend (b:=b) (Fin.natAdd (m:=u) t)
  have hh : Multiplicity.load C A ≤ Multiplicity.load F P * Multiplicity.load H Q := by
    rw [Multiplicity.load,Multiplicity.load,Multiplicity.load,←card_product]
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro v hv
    obtain ⟨h₁,h₂⟩ := merge_test.mp (mem_filter.mp hv).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
  exact (Nat.cast_le.mpr hh).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul (hF P) (hG Q) (by positivity) hx)

theorem join (h : 1 ∈ prices t b s) (h' : 1 ∈ prices u b r) : 1 ∈ prices (t+u) b (s+r) := by
  simpa using combine (by norm_num) h h'

theorem repeated (h : 1 ∈ prices t b 1) (k : ℕ) : 1 ∈ prices (t*k) b k := by
  induction k with
  | zero => simpa using (Boxes.points 0 b).partition
  | succ k ih =>
    rw [Nat.mul_succ]
    exact join ih h

theorem repeat_bound (h : 1 ∈ prices t b 1) (u : ℕ) : 1 ∈ prices u b (u/t) := by
  have hh := join (repeated h (u/t)) (Boxes.points (u%t) b).partition
  rwa [Nat.div_add_mod,add_zero] at hh

end
end Flagship.Binary.Stars.Repetition
