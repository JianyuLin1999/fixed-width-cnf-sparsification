import CrossBias

/-!
# Counting the marks seen when deleting a uniformly chosen vertex
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def residualAt (G : Finset (Point n)) (v : Fin n) :=
  univ.filter fun Y => v ∈ row G Y

def inside (G : Finset (Point n)) (X : Point n) : ℝ := (G.filter (· ⊆ X)).card

def traces (A F G : Finset (Point n)) (i : ℕ) :=
  law A i (fun X => val F X * inside G X)

variable {v : Fin n}

theorem residual_mem : Y ∈ residualAt G v ↔ v ∈ row G Y := by simp [residualAt]

theorem residual_rank (hg : Uniform G (s+1)) (v : Fin n) : Uniform (residualAt G v) s := by
  intro E he
  obtain ⟨h,h'⟩ := mem_row.mp (residual_mem.mp he)
  have hx := hg _ h'
  rw [card_insert_of_notMem h] at hx
  omega

theorem link_hits (hg : Uniform G (s+1)) (hs : s < h) (X : Point n) (v : Fin n) :
    hits G h X v = inside (residualAt G v) X := by
  rw [hits,inside,flag_sum]
  congr 2
  ext Y
  simp only [mem_filter,residual_mem,mem_short]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h =>
    ⟨⟨h.2,(residual_rank hg v Y (residual_mem.mpr h.1)).trans_lt hs⟩,h.1⟩⟩

theorem membership_flag (v : Fin n) (E : Point n) : flag (v ∈ E) = if v ∈ E then 1 else 0 := by
  by_cases h : v ∈ E <;> simp [flag,h]

theorem link_erase (hv : v ∈ X) :
    inside (residualAt G v) (X.erase v) = ∑ E ∈ G.filter (· ⊆ X), flag (v ∈ E) := by
  simp_rw [membership_flag]
  rw [inside,sum_boole]
  norm_cast
  refine card_bij' (fun Y _ => insert v Y) (fun E _ => E.erase v) ?_ ?_ ?_ ?_
  · intro Y hy
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_row.mp (residual_mem.mp h)).2,
      insert_subset hv (h'.trans (erase_subset _ _))⟩,mem_insert_self _ _⟩
  · intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨he',hs⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨residual_mem.mpr (mem_row.mpr
      ⟨notMem_erase _ _,by rwa [insert_erase h']⟩),erase_subset_erase _ hs⟩
  · intro Y hy
    exact erase_insert (mem_row.mp (residual_mem.mp (mem_filter.mp hy).1)).1
  · intro E he
    exact insert_erase (mem_filter.mp he).2

theorem erase_total (hg : Uniform G s) (X : Point n) :
    ∑ v ∈ X, inside (residualAt G v) (X.erase v) = s*inside G X := by
  rw [sum_congr rfl (fun v hv => link_erase (G:=G) hv),sum_comm]
  have he (E) (hE : E ∈ G.filter (· ⊆ X)) :
      ∑ v ∈ X, flag (v ∈ E) = (s:ℝ) := by
    obtain ⟨he,hs⟩ := mem_filter.mp hE
    simp_rw [membership_flag]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs,hg _ he]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_comm,inside]

theorem residual_total (hg : Uniform G s) :
    ∑ v, ((residualAt G v).card:ℝ) = s*(G.card:ℝ) := by
  have h (v : Fin n) : (residualAt G v).filter (· ⊆ univ.erase v) = residualAt G v := by
    apply filter_true_of_mem
    exact fun _ he => subset_erase.mpr ⟨subset_univ _,(mem_row.mp (residual_mem.mp he)).1⟩
  simpa only [inside,h,subset_univ,filter_true] using erase_total hg univ

end
end Typical.Survival
