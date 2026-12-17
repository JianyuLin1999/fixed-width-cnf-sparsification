import PivotBlock

/-!
# Local and global budgets for the original cover
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


def price (m Δ : ℕ) (C : Host n) : ℝ :=
  ((vertices C).card + 1:ℝ) * load m Δ C

def total (m Δ : ℕ) (L : Finset (Host n)) := ∑ C ∈ L, price m Δ C

def incident (m Δ : ℕ) (L : Finset (Host n)) (x : Fin n) :=
  ∑ C ∈ L, if x ∈ vertices C then load m Δ C else 0

def heavy (m Δ : ℕ) (L : Finset (Host n)) :=
  (univ : Finset (Fin n)).filter (fun x => 1/32 < incident m Δ L x)

theorem price_nn (m Δ : ℕ) (C : Host n) : 0 ≤ price m Δ C :=
  mul_nonneg (by positivity) (load_nn ..)

theorem incident_nn (m Δ : ℕ) (L : Finset (Host n)) (v : Fin n) :
    0 ≤ incident m Δ L v := by
  rw [incident,←sum_filter]
  exact sum_nonneg (fun _ _ => load_nn ..)

theorem heavy_le (m Δ : ℕ) (L : Finset (Host n)) :
    ((heavy m Δ L).card:ℝ) ≤ 32 * total m Δ L := by
  have ha : ∑ _ ∈ heavy m Δ L, (1/32:ℝ) ≤ total m Δ L := by
    refine le_trans (b:=∑ v ∈ heavy m Δ L, incident m Δ L v)
      (sum_le_sum fun v hv => (mem_filter.mp hv).2.le) ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => incident_nn ..).trans ?_
    unfold incident total
    rw [sum_comm]
    refine sum_le_sum fun C _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul,
      show univ.filter (fun v => v ∈ vertices C) = vertices C by ext; simp]
    exact mul_le_mul_of_nonneg_right (by linarith) (load_nn ..)
  rw [sum_const,nsmul_eq_mul] at ha
  linarith

def onSet (W : Finset (Fin n)) (L : Finset (Host n)) :=
  L.filter (fun C => vertices C ⊆ W)

def pile (z : Fin m) (J : Host m) (W : Finset (Fin n)) (L : Finset (Host n)) :=
  (onSet W L).biUnion (block z J)

def Valid (L : Finset (Host n)) := ∀ C ∈ L, C.Nonempty ∧ C ⊆ pairs n

theorem pile_support (hl : Valid L) {i : Ticket n m} (hi : i ∈ pile z₀ J W L) :
    i.1.Nonempty ∧ i.1 ⊆ W := by
  obtain ⟨C,hc,hi⟩ := mem_biUnion.mp hi
  obtain ⟨h,hv⟩ := mem_filter.mp hc
  obtain ⟨g,_,rfl⟩ := mem_image.mp hi
  exact ⟨card_pos.mp (lt_of_lt_of_le (by decide) (vertex_two (hl C h).1 (hl C h).2)),hv⟩

end
end Flagship.Containers.Routing.Universality.Pivot
