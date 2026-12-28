import QuadJoint
import QuadPair
import QuadWitness

/-!
# Every row costs at least three halves
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K : Finset I} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

variable {b c L : ℝ}

theorem Failure.pool_lower (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hR : RowAt f J R) : 3/2 ≤ extra W w f J R := by
  by_contra! ht
  obtain ⟨P,Q,hp,hq,hd,he,hf,hx,hy⟩ := a.cheap_pair hw hr hc ho hn hz hR ht
  let K := J \ (P ∪ Q)
  have hK : K.card = 33 - (P.card + Q.card) := by
    rw [←card_union_of_disjoint hd,←hn,card_sdiff_of_subset (union_subset hp.sub.1 hq.sub.1)]
  have hl : 3 ≤ K.card := by omega
  have hu : K.card ≤ 4 := by omega
  have hs (S) (h : RowAt f J S) := a.fifteen_bound hw hr hc ho hn hz h
  have hk : K = J \ (Q ∪ P) := by rw [union_comm]
  rcases hf with hf|hf
  · have hm : K.card = 4 := by omega
    by_cases h : left W w f T K < 3
    · exact a.joint_impossible ho hn hz hs hp hq hd hx hy rfl hl hu
        (b:=8/17) (c:=3/7) (L:=9) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
        (a.witness_mass ho hn hq hy hp hd.symm (by omega) (hs _ hp) rfl hl hu
          (Or.inr (Or.inl ⟨he,hm,h,rfl⟩)))
        (a.witness_mass ho hn hp hx hq hd (by omega) (hs _ hq) hk hl hu
          (Or.inr (Or.inr (Or.inl ⟨hf,hm,h,rfl⟩))))
    exact a.joint_impossible ho hn hz hs hp hq hd hx hy rfl hl hu
      (b:=8/19) (c:=2/7) (L:=13) (Or.inr (Or.inr ⟨rfl,rfl,rfl,le_of_not_gt h⟩))
      (a.witness_mass ho hn hq hy hp hd.symm (by omega) (hs _ hp) rfl hl hu
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨he,hm,rfl⟩)))))
      (a.witness_mass ho hn hp hx hq hd (by omega) (hs _ hq) hk hl hu
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf,hm,rfl⟩)))))
  have hm : K.card = 3 := by omega
  exact a.joint_impossible ho hn hz hs hp hq hd hx hy rfl hl hu
    (b:=4/9) (c:=4/9) (L:=9) (Or.inl ⟨rfl,rfl,rfl⟩)
    (a.witness_mass ho hn hq hy hp hd.symm (by omega) (hs _ hp) rfl hl hu
      (Or.inl ⟨he,hm,rfl⟩))
    (a.witness_mass ho hn hp hx hq hd (by omega) (hs _ hq) hk hl hu
      (Or.inl ⟨hf,hm,rfl⟩))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
