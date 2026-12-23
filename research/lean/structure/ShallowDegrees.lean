import ShallowShadow

/-!
# A low-degree point inside an arbitrary restriction
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


def incident (H : Graph V) (v : V) := H.filter fun F => v ∈ F

def neighbors (H : Graph V) (v : V) := (incident H v).biUnion fun F => F.erase v

theorem double_count (H : Graph V) (C : Finset V) (k : ℕ) :
    ∑ v ∈ C, (incident (pairs H C k) v).card = 2*(pairs H C k).card := by
  have ha (v : V) : (incident (pairs H C k) v).card =
      ∑ F ∈ pairs H C k, if v ∈ F then (1:ℕ) else 0 := by
    exact (sum_boole (R:=ℕ) (fun F => v ∈ F) (pairs H C k)).symm
  simp_rw [ha]
  rw [sum_comm]
  have hf (F : Finset V) (h : F ∈ pairs H C k) :
      ∑ v ∈ C, (if v ∈ F then (1:ℕ) else 0) = 2 := by
    have hs := (mem_powersetCard.mp (mem_filter.mp h).1).1
    have he : C.filter (fun v => v ∈ F) = F := by
      ext v
      rw [mem_filter]
      exact and_iff_right_of_imp fun hm => hs hm
    rw [sum_boole,he]
    exact (mem_pairs.mp h).1
  rw [sum_congr rfl hf,sum_const,smul_eq_mul,mul_comm]

theorem neighbor_count (H : Graph V) (C : Finset V) (k : ℕ) (v : V) :
    (neighbors (pairs H C k) v).card ≤ (incident (pairs H C k) v).card := by
  refine card_biUnion_le.trans ?_
  have h (F : Finset V) (hf : F ∈ incident (pairs H C k) v) :
      (F.erase v).card = 1 := by
    obtain ⟨hm,hv⟩ := mem_filter.mp hf
    rw [card_erase_of_mem hv,(mem_pairs.mp hm).1]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_one]

theorem low (hg : LinearPairs H d) (he : E ∈ H) (hs : C ⊆ E)
    (hk : 0 < k) (hn : C.Nonempty) :
    ∃ v ∈ C, (neighbors (pairs H C k) v).card ≤ 8*d*k := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hn (fun v hv =>
    (h v hv).trans_le (neighbor_count H C k v))
  rw [sum_const,smul_eq_mul,double_count] at hh
  linarith [all_pairs hg he hs hk]

end
end Flagship.Containers.Routing.Traces
