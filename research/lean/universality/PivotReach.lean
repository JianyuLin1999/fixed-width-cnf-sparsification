import PivotCount

/-!
# Graph neighbourhoods and their sizes
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

def stepSet (C : Host n) (x : Fin n) :=
  insert x (vertices (C.filter fun E => x ∈ E))

theorem mem_step : w' ∈ stepSet C v ↔ w' = v ∨ ∃ E ∈ C, v ∈ E ∧ w' ∈ E := by
  simp [stepSet,vertices,and_assoc]

theorem step_rev (h : w' ∈ stepSet C v) : v ∈ stepSet C w' := by
  rcases mem_step.mp h with rfl | ⟨E,he,hv,hw⟩
  · exact mem_step.mpr (.inl rfl)
  exact mem_step.mpr (.inr ⟨E,he,hw,hv⟩)

theorem step_size (hc : C ⊆ pairs n) (hd : Deg C Δ) (v : Fin n) :
    (stepSet C v).card ≤ 2 * Δ + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right ((vertex_bound
    ((filter_subset _ _).trans hc)).trans (Nat.mul_le_mul_left _ (hd v))) _)

def reach (C : Host n) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | i+1 => (reach C v i).biUnion (stepSet C)

theorem step_up (C : Host n) (v : Fin n) (i : ℕ) :
    reach C v i ⊆ reach C v (i+1) := by
  intro w hw
  rw [reach]
  exact mem_biUnion.mpr ⟨w,hw,mem_step.mpr (.inl rfl)⟩

theorem self_reach (C : Host n) (v : Fin n) (i : ℕ) : v ∈ reach C v i := by
  induction i with
  | zero => simp [reach]
  | succ i ih => exact step_up C v i ih

theorem reach_card (hc : C ⊆ pairs n) (hd : Deg C Δ) (v : Fin n) (i : ℕ) :
    (reach C v i).card ≤ (2*Δ+1)^i := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    rw [reach,pow_succ]
    exact (card_biUnion_le_card_mul _ _ _ (fun x _ => step_size hc hd x)).trans
      (Nat.mul_le_mul_right _ ih)

theorem reach_extend (hy : w' ∈ reach C v i) {x : Fin n} (hx : x ∈ reach C w' j) :
    x ∈ reach C v (i+j) := by
  induction j generalizing x with
  | zero =>
    simp only [reach,mem_singleton] at hx
    exact hx ▸ hy
  | succ j ih =>
    rw [reach] at hx
    obtain ⟨y,ha,hb⟩ := mem_biUnion.mp hx
    rw [Nat.add_succ,reach]
    exact mem_biUnion.mpr ⟨y,ih ha,hb⟩

theorem reach_rev (hw : w' ∈ reach C v i) : v ∈ reach C w' i := by
  induction i generalizing w' with
  | zero =>
    simp only [reach,mem_singleton] at *
    exact hw.symm
  | succ i ih =>
    rw [reach] at hw
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hw
    rw [Nat.add_comm]
    exact reach_extend (show x ∈ reach C w' 1 by simpa [reach] using step_rev h) (ih hx)

end
end Flagship.Containers.Routing.Universality.Pivot
