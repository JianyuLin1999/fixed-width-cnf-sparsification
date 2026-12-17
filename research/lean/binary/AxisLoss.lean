import AxisPacket

/-!
# A transfer from local implications to missed parallel lines
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {v w z x y : Point p K} {i j : ZMod p} {D : Finset (ZMod p)}

variable {ι : Type*} {e g : ι → Point p K} {A : Finset ι} {B : Finset (Point p K)}
variable {I I' : Finset (ZMod p)}

def Closed (D : Finset (ZMod p)) (e g : ι → Point p K) (A : Finset ι)
    (B : Finset (Point p K)) :=
    ∀ z ∈ B, ∀ v ∈ A, e v ∈ packet D z → g v ∈ packet D z

theorem Closed.restrict {A' : Finset ι} (h : Closed D e g A B) (ha : A' ⊆ A) :
    Closed D e g A' B := fun z hz v hv => h z hz v (ha hv)

theorem Closed.congestion (hc : Closed D e g A B) (hk : 0 < K) (hi : i ∈ D)
    (hg : ∀ v ∈ A, label i (e v) ≠ label i (g v)) :
    (B ∩ parallelSet e A i).card ≤ D.card * p^K := by
  apply line_congestion i
  intro v
  by_cases hv : v ∈ parallelSet e A i
  · obtain ⟨a,ha,he⟩ := parallel_mem.mp hv
    refine le_trans (card_le_card ?_) (through hk (hg a ha) D)
    intro z hz
    obtain ⟨hz,hl⟩ := mem_filter.mp hz
    have hval := hl.symm.trans he
    exact mem_inter.mpr ⟨line_mem.mpr hval,packet_comm.mp
      (hc z (mem_inter.mp hz).1 a ha (packet_mem.mpr ⟨i,hi,hval.symm⟩))⟩
  apply le_trans (b := 0) _ (Nat.zero_le _)
  apply Nat.le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz,hl⟩ := mem_filter.mp hz
  obtain ⟨a,ha,he⟩ := parallel_mem.mp (mem_inter.mp hz).2
  exact hv (parallel_mem.mpr ⟨a,ha,hl.trans he⟩)

theorem Closed.estimate (hc : Closed D e g A B) (hk : 0 < K) (he : Injective e) (hi : I ⊆ D)
    (hg : ∀ v ∈ A, ∀ j ∈ I, label j (e v) ≠ label j (g v)) :
    ∃ s : ℕ, B.card ≤ s + I.card*(D.card*p^K) ∧
      s*(I.card*A.card) ≤ K*(p^(K+1))^2 := by
  let U := I.biUnion (parallelSet e A)
  refine ⟨(B \ U).card,?_,?_⟩
  · rw [←card_sdiff_add_card_inter B U]
    apply Nat.add_le_add_left
    rw [show U = I.biUnion (parallelSet e A) from rfl,inter_biUnion]
    exact card_biUnion_le_card_mul _ _ _ (fun j hj =>
      hc.congestion hk (hi hj) (fun v hv => hg v hv j hj))
  have hr : ∀ z ∈ B \ U, ∀ j ∈ I, z ∉ parallelSet e A j :=
    fun _ hz j hj h => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨j,hj,h⟩)
  refine le_trans (Nat.mul_le_mul_left _ ?_) (missed_axes I (parallelSet e A)
    (fun j _ => parallel_invariant e A j) _ hr)
  simpa using sum_le_sum (s := I) (fun j _ => parallel_size A he j)

end
end Flagship.Folded
