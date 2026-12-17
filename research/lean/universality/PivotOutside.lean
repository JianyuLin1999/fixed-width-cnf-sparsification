import PivotDecay

/-!
# Indicators for vertices lying in no clique
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


open Sprinkle
def outside (Δ : ℕ) (v : Fin n) := shield complete (star Δ v)
def missed (Δ : ℕ) (H : Host n) := ∑ v, outside Δ v H

theorem outside_iff (Δ : ℕ) (H : Host n) (v : Fin n) :
    outside Δ v H = mark (v ∉ vertices (cliques H (Δ+1))) := by
  unfold outside shield
  congr 1
  simp [vertices,cliques,star,above,layer,complete,not_and]
  aesop

theorem outside_nn (Δ : ℕ) (v : Fin n) (H : Host n) : 0 ≤ outside Δ v H := mark_nonneg _

theorem outside_sq (Δ : ℕ) (v : Fin n) (H : Host n) :
    outside Δ v H * outside Δ v H = outside Δ v H := by
  rw [outside_iff,mark]
  split <;> simp

theorem outside_pair (Δ : ℕ) (v w : Fin n) (H : Host n) :
    outside Δ v H * outside Δ w H = shield complete (star Δ v ∪ star Δ w) H := by
  have he : (∀ i ∈ star Δ v ∪ star Δ w, ¬complete i ⊆ H) ↔
      (∀ i ∈ star Δ v, ¬complete i ⊆ H) ∧ (∀ i ∈ star Δ w, ¬complete i ⊆ H) := by
    simp [or_imp,forall_and]
  simp only [shield,outside,he,mark]
  split_ifs <;> norm_num <;> tauto

theorem missed_val (Δ : ℕ) (H : Host n) :
    missed Δ H = ((holes (cliques H (Δ+1))).card:ℝ) := by
  rw [missed,sum_congr rfl (g:=fun v => mark (v ∉ vertices (cliques H (Δ+1))))
    (fun v _ => outside_iff Δ H v),sum_mark]
  congr 2
  ext v
  simp [holes]

end
end Flagship.Containers.Routing.Universality.Pivot
