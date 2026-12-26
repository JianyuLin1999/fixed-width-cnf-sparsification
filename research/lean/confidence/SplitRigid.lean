import SplitPeel

/-!
# A graph with the full integer coefficient is a union of unit blocks
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact

theorem Many.zero (hw : ∀ v, 0 < w v) (h : Many H W w 0) : H = ∅ := by
  obtain ⟨f,_,ho⟩ := h
  let i : Fin (2^0) := ⟨0,by decide⟩
  refine eq_empty_iff_forall_notMem.mpr fun E he => ?_
  obtain ⟨v,_,hv⟩ := touches.mp (ho i).2.2 E he
  have hh := single_le_sum (f:=w) (fun v _ => (hw v).le) hv
  rw [(ho i).2.1,Nat.cast_zero] at hh
  exact (hw v).not_ge hh

theorem Many.blocks (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w m)
    (h : Many H W w m) : Blocks w W H m := by
  induction m generalizing H W with
  | zero =>
    rw [h.zero hw]
    exact .empty W
  | succ m ih =>
    obtain ⟨f,hi,ho⟩ := h
    push_cast at hc ho
    have hf := of_optima hw hr hc hi ho
    obtain ⟨P,Q,S,D,hp,hq,_,_⟩ := hf.parts hw (J:=univ) (by simp)
    have h₁ := ih (outside_rank hr (S ∪ D)) (hp.priced hw hr hc ho) (hp.restrict hi ho)
    have h₂ := Blocks.add h₁ hp.apart disjoint_sdiff_self_right hp.mass_one hq.mass_one
    rwa [union_sdiff_of_subset (union_subset hp.sub hq.sub),←hp.peel hq hw hr hc ho] at h₂

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
