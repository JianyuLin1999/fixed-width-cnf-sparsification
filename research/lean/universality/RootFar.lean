import RootOverlap
import PivotImages

/-!
# Two separated pinned vertices cost two powers of the order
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

theorem sub_reach (ha : A ⊆ C) (v : Fin n) (i : ℕ) : reach A v i ⊆ reach C v i := by
  have h : respects A C id := fun E he => by simpa using ha he
  exact fun _ hx => h.ball hx

theorem deeper (hi : i ≤ j) (C : Host n) (v : Fin n) : reach C v i ⊆ reach C v j := by
  induction hi with
  | refl => rfl
  | step _ ih => exact ih.trans (step_up ..)

theorem Whole.within (ht : Whole C) (hc : C ⊆ pairs n)
    (ho : o ∈ vertices C) (hv : v ∈ vertices C) :
    v ∈ reach C o (2*C.card) := by
  rcases Pivot.grow ht ho (2*C.card) with he | hh
  · rwa [he]
  have := (card_le_card (reach_in ho (2*C.card))).trans (vertex_bound hc)
  omega

theorem Parts.component_mass (ha : Parts A k) (hp : 0 < p) (hw : 1 ≤ ω)
    (hh : A ⊆ pairs n) (hs : Sufficient A ω p) :
    (n:ℝ)^k ≤ shapeMass (vertices A) A p := by
  induction ha with
  | @one A h =>
    rw [pow_one]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ))
      (one_le_pow₀ (one_le_pow₀ hw))).trans (hs A Subset.rfl h.1)
  | @join A B i j _ _ hd ih ij =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hh
    have h₁ := ih ha (fun _ hf => hs _ (hf.trans subset_union_left))
    have h₂ := ij hb (fun _ hf => hs _ (hf.trans subset_union_right))
    unfold shapeMass at *
    rw [union_vertices,card_union_of_disjoint hd,card_union_of_disjoint (no_common hd ha),
      pow_add,pow_add,pow_add,mul_mul_mul_comm ((n:ℝ)^_)]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem far_mass (hp : 0 < p) (hw : 1 ≤ ω)
    (hc : C ⊆ pairs n) (hs : Sufficient C ω p) (ha : A ⊆ C)
    (hl : (n:ℝ) ≤ (ω^8)^L) (hv : v ∉ reach C o (L+L)) :
    (n:ℝ)^2 ≤ shapeMass (vertices A ∪ {o,v}) A p := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt o.isLt
  have h₀ : o ≠ v := fun h => hv (h ▸ self_reach C o _)
  by_cases h : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,shapeMass]
    simp [vertices,card_pair h₀]
  have h₁ := hs _ ha h
  have h₂ : shapeMass (vertices A) A p ≤ shapeMass (vertices A ∪ {o,v}) A p :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (card_le_card subset_union_left))
      (pow_nonneg hp.le _)
  by_cases h' : L ≤ A.card
  · rw [sq]
    exact (mul_le_mul_of_nonneg_left (hl.trans (pow_le_pow_right₀ (one_le_pow₀ hw) h'))
      (by positivity : 0 ≤ (n:ℝ))).trans (h₁.trans h₂)
  by_cases hh : ({o,v} : Finset (Fin n)) ⊆ vertices A
  · have hx : 2 ≤ parts A := by
      have ht : ¬ Whole A := by
        intro ht
        have h₃ := ht.within (ha.trans hc) (hh (mem_insert_self ..))
          (hh (mem_insert_of_mem (mem_singleton_self v)))
        exact hv (sub_reach ha _ _ (deeper (by omega) A o h₃))
      have hi : ∀ {H : Host n} {t : ℕ}, Parts H t → H ⊆ pairs n → ¬Whole H → 2 ≤ t := by
        intro H t hH
        cases hH with
        | one h => exact fun _ hn => (hn h).elim
        | join ha hb _ =>
          intro hs _
          obtain ⟨hs,ht⟩ := union_subset_iff.mp hs
          exact Nat.add_le_add (ha.size hs).1 (hb.size ht).1
      exact hi (has_parts h) (ha.trans hc) ht
    exact (pow_le_pow_right₀ hn hx).trans (((has_parts h).component_mass hp hw (ha.trans hc)
      (fun _ hu => hs _ (hu.trans ha))).trans h₂)
  have hlt : vertices A ⊂ vertices A ∪ {o,v} :=
    ⟨subset_union_left,fun h => hh (subset_union_right.trans h)⟩
  have ht := (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ))
    (one_le_pow₀ (one_le_pow₀ hw))).trans h₁
  unfold shapeMass
  rw [sq]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ))).trans ?_
  rw [←mul_assoc,←pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (card_lt_card hlt)) (by positivity)

end
end Flagship.Containers.Routing.Universality.Pivot
