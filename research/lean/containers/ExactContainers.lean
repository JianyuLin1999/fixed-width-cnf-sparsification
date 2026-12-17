import ContainerCells
import Fingerprint

/-! Exact container partitions in all parameter regimes. -/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Containers
variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Graph V} {r : ℕ} {q β : ℝ}

theorem large_q (hr : 2 ≤ r) (hq : 1/256 ≤ q)
    (hb : 0 < β) (hb' : β ≤ 1/(8*(r:ℝ))) : ExactContainers H r q β := by
  have hqr : 0 < q := by linarith
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hb1 : β ≤ 1 := hb'.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  let R : Plan V := ⟨id,fun _ => ∅⟩
  have he (S I : Finset V) : Cell R S I ↔ S = I := by
    simp only [Cell,R,id_eq,Legal,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact le_antisymm_iff.symm
  refine ⟨R,univ.filter (Legal H),?_,?_⟩
  · intro I
    simp_rw [he]
    simp
    exact fun S _ T _ hs ht => hs.trans ht.symm
  intro S hs
  have hy := (mem_filter.mp hs).2
  change Leaf H r q β S S ∅
  have hcost : (S.card:ℝ) ≤ 256*q*Fintype.card V/β := by
    rw [le_div_iff₀ hb]
    have hC : (S.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    calc
      _ ≤ (S.card:ℝ) * 1 := mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ ≤ 1 * Fintype.card V := by simpa using hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨Subset.rfl,hcost,fun h => (h.not_ge hq).elim,fun h => (h.not_ge hq).elim,by simp,by simp,
    fun E he' hs' => (hy E he' hs').elim,?_,?_,?_⟩
  · intro A d _ _
    simp only [link,filter_empty,card_empty,Nat.cast_zero]
    positivity
  · intro A _
    simp only [filter_empty,sum_empty]
    positivity
  · simp

/-- The restricted probability law at a leaf pays for exactly the
removed coordinates and the non-isolated coordinates in the container. -/
theorem small_q (hr : 2 ≤ r) (hq : 0 < q) (hq' : q < 1/256)
    (hb : 0 < β) (hb' : β ≤ 1/(8*(r:ℝ)))
    (hw : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) :
    ExactContainers H r q β := by
  obtain ⟨a⟩ := build_subtree hq hq' hb hr hb' (trim H) ∅ (trim_antichain _)
    (trim_size hw) (by simp) (root_budget (by positivity) (by linarith))
  let b := a.untrim
  refine ⟨reduce b.plan,b.keys,reduced_partition b,?_⟩
  intro S hs
  let B := b.plan.remainder S
  obtain ⟨hsz,hwidth,cert⟩ := b.data S hs
  have sound : ∀ I, S ⊆ I → Legal B I → Legal H I := by
    intro I hi hl
    have hi' : I ⊆ b.plan.container S := by rw [b.full S hs]; exact subset_univ _
    exact ((b.tree.partition I).1.mpr ⟨S,hs,hi,hi',hl⟩).2
  have links := cert_links hq cert
  have hsupp := residual_support cert
  change Leaf H r q β S (domain B) (residual B)
  refine ⟨cert_domain cert,hsz,?_,?_,?_,?_,cover_cell cert sound,links,?_,?_⟩
  · intro _
    exact fingerprint_bound hq hq' hb cert
  · intro _
    exact fingerprint_128 (by positivity) (by linarith) hb cert
  · intro F hf
    exact ⟨(hsupp F hf).1,hwidth F (residual_sub _ hf),(hsupp F hf).2⟩
  · exact fun E he F hf hs' => cert.antichain E (residual_sub _ he) F (residual_sub _ hf) hs'
  · exact fun _ ha => strict_link_weight hq hb links ha
  · exact graph_weight_le hq hb hsupp links

/-- Exact hypergraph containers, with a rank-sensitive local bound. -/
theorem exact_containers (H : Graph V) (hr : 2 ≤ r)
    (hq : 0 < q) (_hq2 : q < 1/2) (hb : 0 < β) (hb' : β ≤ 1/(8*(r:ℝ)))
    (hw : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) : ExactContainers H r q β := by
  rcases lt_or_ge q (1/256) with h | h
  · exact small_q hr hq h hb hb' hw
  · exact large_q hr h hb hb'

end Flagship.Containers
