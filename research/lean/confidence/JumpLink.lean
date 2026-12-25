import JumpPrivate

/-!
# An exclusive link must use a shared vertex
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {C : I → Finset V} {o : I}

theorem at_start (ho : o ∈ L) (hv : v₀ ∈ own L C o)
    (hp : ∀ i ∈ L, Pure H W w T (C i)) (hE : E ∈ branch H (C o) v₀)
    (he : E.card < (L.erase o).card) :
    pending (L.erase o) (own L C) (jointly L C o) ∅ E := by
  have h (i : ↥(L.erase o)) : ∃ u ∈ E, u ∈ C i \ C o :=
    link_touch (hp _ (mem_of_mem_erase i.2))
      (own_only hv (mem_of_mem_erase i.2) (mem_erase.mp i.2).1) hE
  refine ⟨?_,?_,?_⟩
  · choose z hz hg using h
    have hn : Fintype.card ↥E < Fintype.card ↥(L.erase o) := by simpa using he
    obtain ⟨i,j,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => (⟨z i,hz i⟩ : E)) hn
    have heq : z i = z j := congrArg Subtype.val hij
    have hj : z i ∈ C j := heq.symm ▸ (mem_sdiff.mp (hg j)).1
    exact ⟨z i,hz i,mem_biUnion.mpr ⟨_,i.2,
      mem_sdiff.mpr ⟨hg i,fun h' => own_only h' (mem_of_mem_erase j.2)
        (fun eq => hne (Subtype.ext eq.symm)) hj⟩⟩⟩
  · simp [Strike]
  intro i hi _
  rw [part ho hi]
  exact h ⟨i,hi⟩

theorem high_bill (ho : o ∈ L) (hv : v₀ ∈ own L C o)
    (hw : ∀ v, 0 < w v) (hr' : 1 ≤ r) (hk : L.card = r+1)
    (hr : ranked H W r) (hc : Costly H w T) (hp : ∀ i ∈ L, Pure H W w T (C i)) :
    1 ≤ bill (L.erase o) w (own L C) (jointly L C o) ∅ := by
  refine bill_first ((hp _ ho).link hc hw (mem_sdiff.mp hv).1)
    fun E h => at_start ho hv hp h ?_
  rw [card_erase_of_mem ho,hk,Nat.add_sub_cancel]
  cases r with
  | zero => omega
  | succ n => exact Nat.lt_succ_of_le (link_rank hr h)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
