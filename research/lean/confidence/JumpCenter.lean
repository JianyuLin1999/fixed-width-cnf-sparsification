import JumpCost
import JumpLink

/-!
# The center at the first possible extra column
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

theorem center (hw : ∀ v, 0 < w v) (hr' : 1 ≤ r) (hk : L.card = r+1)
    (hr : ranked H W r) (hc : Costly H w T) (hi : Injective C)
    (hp : ∀ i ∈ L, Pure H W w T (C i)) (ht : (r:ℝ)*(T-1) ≤ T) :
    ∃ o ∈ L, C o ⊆ (L.erase o).biUnion C := by
  obtain ⟨o,ho,hu⟩ := exists_min_image L (fun i => mass w (own L C i))
    (card_pos.mp (by omega))
  refine ⟨o,ho,?_⟩
  by_contra h
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  have hm : v ∈ own L C o := mem_sdiff.mpr ⟨hv,hv'⟩
  have ha : 0 < mass w (own L C o) := by
    have h₁ := mass_mono hw (singleton_subset_iff.mpr hm)
    rw [show mass w {v} = w v by simp [mass]] at h₁
    exact (hw _).trans_le h₁
  have hg (i) (hi' : i ∈ L.erase o) :=
    common_bound hw hc (hp _ (mem_of_mem_erase hi')) (hp o ho) (hi.ne (mem_erase.mp hi').1)
  exact (low_bill ho hw hk (fun i h => (hp i h).2.1) hg ha hu ht).not_ge
    (high_bill ho hm hw hr' hk hr hc hp)

theorem exhausted (ho : o ∈ L) (hw : ∀ v, 0 < w v) (hk : L.card = r+1)
    (hc : Costly H w T) (hi : Injective C) (hp : ∀ i ∈ L, Pure H W w T (C i))
    (he : C o ⊆ (L.erase o).biUnion C) :
    T ≤ (∑ i ∈ L.erase o, mass w (C i ∩ C o)) ∧
      (∑ i ∈ L.erase o, mass w (C i ∩ C o)) ≤ (r:ℝ)*(T-1) := by
  have h₁ := shared_bound hw (L.erase o) C (C o)
  rw [inter_eq_left.mpr he,show mass w (C o) = T from (hp o ho).2.1] at h₁
  refine ⟨h₁,?_⟩
  have hh (i) (hi' : i ∈ L.erase o) :=
    common_bound hw hc (hp _ (mem_of_mem_erase hi')) (hp o ho) (hi.ne (mem_erase.mp hi').1)
  have h₂ := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem ho,hk,Nat.add_sub_cancel] at h₂
  exact h₂

theorem lower (hr' : 1 ≤ r) (hn : Feasible r T (r+1)) :
    T ≤ (r:ℝ)*(T-1) := by
  obtain ⟨W,H,w,C,hw,hr,hc,hi,hp⟩ := one_system hn
  have hk : (univ : Finset (Fin (r+1))).card = r+1 := by simp
  by_contra! h
  obtain ⟨o,ho,he⟩ := center hw hr' hk hr hc hi (fun i _ => hp i) h.le
  obtain ⟨hl,hu⟩ := exhausted ho hw hk hc hi (fun i _ => hp i) he
  exact h.not_ge (hl.trans hu)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
